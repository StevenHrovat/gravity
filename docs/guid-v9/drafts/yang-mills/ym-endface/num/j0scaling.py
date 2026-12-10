# J=0 (product) limit, exact: rows of the normalised n-step kernel are product measures, site agreement prob p=(1+t^n)/2, t=tanh(2*gamma).
# c_even(m,n)=max over k=|S| of TV between lumped rows; c_full(m,n)=TV(row x,row Fx).  Also n_half(m)=min n with c_even<=1/2.
import numpy as np, sys
from math import lgamma, log, exp, tanh
def lbin(n,k): return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)
def tv_even(m,k,p):
    q=1-p; lp,lq=log(p),log(q)
    # P_x(a,b): a agreements on S^c (size m-k), b agreements on S (size k)
    A=m-k
    tot=0.0
    for a in range(A+1):
        for b in range(k+1):
            a2,b2=A-a,k-b
            def lw(a,b,flip):
                # under P_y agreement on S means disagree with x
                bb=(k-b) if flip else b
                ag=a+bb
                return lbin(A,a)+lbin(k,b)+ag*lp+(m-ag)*lq
            px=exp(lw(a,b,False))+exp(lw(a2,b2,False))
            py=exp(lw(a,b,True))+exp(lw(a2,b2,True))
            tot+=abs(px-py)
    return 0.25*tot          # each orbit visited twice, 1/2 from TV
def tv_full(m,p):
    # x vs Fx: z has j agreements with x ~ Bin(m,p); under Fx agreements are m-j
    from math import comb
    q=1-p
    return 0.5*sum(abs(exp(lbin(m,j)+j*log(p)+(m-j)*log(q))-exp(lbin(m,j)+(m-j)*log(p)+j*log(q))) for j in range(m+1))
def c_even(m,n,gam=0.25):
    t=tanh(2*gam); p=(1+t**n)/2
    ks=range(1,m+1) if m<=24 else sorted(set(list(range(1,m+1,max(1,m//12)))+[m//2,m]))
    return max(tv_even(m,k,p) for k in ks), tv_full(m,p)
if __name__=="__main__":
    print("# J=0 exact: gamma=0.25 t=tanh(0.5)=%.4f"%tanh(0.5))
    for m in (4,6,8,16,32,64):
        print(f"m={m}: "+"  ".join(f"n={n}: c_even={c_even(m,n)[0]:.4f} c_full={c_even(m,n)[1]:.4f}" for n in (1,2,3,4)))
    print("n_half(m): smallest n with c_even<=1/2")
    for m in (4,8,16,32,64,96):
        n=1
        while c_even(m,n)[0]>0.5: n+=1
        print(f"  m={m}: n_half={n}")
