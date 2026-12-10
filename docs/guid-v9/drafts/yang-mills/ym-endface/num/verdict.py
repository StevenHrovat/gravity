import numpy as np, math
from math import lgamma, log, tanh, atanh, sqrt
u0=sqrt(2)-1
vl=np.vectorize(lgamma)
def prep(m):
    a=np.arange(m+1)
    lg=lgamma(m+1)-vl(a+1.0)-vl(m-a+1.0)
    val=np.abs(2*a-m); o=np.argsort(val,kind='stable')
    return a,lg,val[o],o
def q_eps(m,pre,p,eps):
    a,lg,vs,o=pre
    lw=lg+a*np.log(p)+(m-a)*np.log1p(-p)
    w=np.exp(lw-lw.max()); w/=w.sum()
    cw=np.cumsum(w[o]); j=np.searchsorted(cw,1-eps); return vs[min(j,m)]
def nmin(m,pre,t,eps):
    nall=nrun=None
    for n in range(1,400):
        tn=t**n
        if tn<1e-300: break
        A=atanh(tn)
        if nall is None and tanh(A*m)<=u0: nall=n
        if nrun is None:
            q=q_eps(m,pre,(1+tn)/2,eps)
            if tanh(A*q)<=u0: nrun=n
        if nall and nrun: break
    return nall,nrun
print("E=0 decoupled Z2, u0=sqrt2-1. n_all: all-pairs; n_run: running set holding 1-eps of y|x~K^n(x,.)")
for N in [4,8,16,32,64,128]:
    m=3*N**3; pre=prep(m)
    for gam in [0.2,0.4]:
        t=tanh(2*gam)
        for eps in [0.02,1e-6]:
            na,nr=nmin(m,pre,t,eps); L=log(m)/log(1/t)
            print(f"N={N:4d} m={m:8d} gam={gam} t={t:.3f} eps={eps:g}: n_all={na:3d} n_run={nr:3d}  ratio to ln m/ln(1/t): {na/L:.2f} {nr/L:.2f}",flush=True)
