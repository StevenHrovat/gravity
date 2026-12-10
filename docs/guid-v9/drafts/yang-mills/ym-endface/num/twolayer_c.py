import numpy as np, sys, time
from flux import build
from neutral import coeffs
from gaps import sector_gaps
mx=3; gx,Jx=0.25,0.1
K1,idx1,N1=build(mx,gx,Jx)
s1=1-2*((idx1[:,None]>>np.arange(mx))&1); e1=np.sum(s1*np.roll(s1,-1,axis=1),axis=1)/mx
def run(ms,gs,Js,eps,nl=(1,2,4,8,16,32)):
    K2,idx2,N2=build(ms,gs,Js)
    s2=1-2*((idx2[:,None]>>np.arange(ms))&1); e2=np.sum(s2*np.roll(s2,-1,axis=1),axis=1)/ms
    c=np.exp(eps*(e1[:,None]*e2[None,:]).reshape(-1))
    K=np.kron(K1,K2)*np.sqrt(c)[:,None]*np.sqrt(c)[None,:]
    N=N1*N2; a=np.arange(N)//N2; b=np.arange(N)%N2
    Fp=((a^(N1-1))*N2+b)
    cms={'x_even_w2':((s1[a,0]*s1[a,1])>0).astype(int),
         's_s0':(s2[b,0]>0).astype(int),
         's_s0s1':((s2[b,0]*s2[b,1])>0).astype(int)}
    go,ge,ge2=sector_gaps(K,Fp)
    res=coeffs(K,Fp,list(nl),cms)
    return go,ge,res
if __name__=="__main__":
    label,gs,Js=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]); eps=float(sys.argv[4])
    print(f"# two-layer mx={mx} (g={gx},J={Jx}) layer2 {label} g={gs} J={Js} eps={eps}")
    for ms in [int(x) for x in sys.argv[5].split(',')]:
        go,ge,res=run(ms,gs,Js,eps)
        print(f"ms={ms} (N={8*2**ms}): g_odd(flux)={go:.4f} g_even(singlet)={ge:.5f}")
        for n,r in res.items():
            print(f"   n={n}: global c_even={r['even']:.4f} c_odd={r['odd']:.4f} | local c: x_even_w2={r['loc:x_even_w2']:.4f} s_s0={r['loc:s_s0']:.4f} s_s0s1={r['loc:s_s0s1']:.4f}")
        sys.stdout.flush()
