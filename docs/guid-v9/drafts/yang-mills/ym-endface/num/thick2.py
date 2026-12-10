import numpy as np, math
rng=np.random.default_rng(2)
def torus_plaq(L):
    idx=lambda x,y,d: ((x%L)*L+(y%L))*2+d
    return [(idx(x,y,0),idx(x+1,y,1),idx(x,y+1,0),idx(x,y,1)) for x in range(L) for y in range(L)],2*L*L
def spins(m):
    return ((np.arange(2**m)[:,None]>>np.arange(m))&1).astype(np.int8)*2-1
def make(L,gam,c):
    P,m=torus_plaq(L); S=spins(m)
    E=np.zeros(2**m)
    for p in P: E+=np.prod(S[:,list(p)],axis=1)
    return m,c*2*E
def applyW(v,m,gam):
    W=np.array([[math.exp(2*gam),math.exp(-2*gam)],[math.exp(-2*gam),math.exp(2*gam)]])
    t=v.reshape((2,)*m)
    for ax in range(m):
        t=np.moveaxis(np.tensordot(W,t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)
def rows(m,E,gam,x0,nmax):
    eE=np.exp(E); v=np.zeros(2**m); v[x0]=1.0; out=[]
    for n in range(1,nmax+1):
        v=eE*applyW(eE*v,m,gam)   # K v, K symmetric  (K = diag(eE) W diag(eE))
        # note: this applies E on both sides each step -> K^n row = e_x0^T K^n ; correct
        v=v/v.max()
        out.append(v.copy())
    return out
def u_row(v,m):
    fl=(2**m-1)-np.arange(2**m); a=v; b=v[fl]
    return np.max(np.abs(a-b)/(a+b))
import sys
nmax=14
for L in [2,3]:
  for gam,c in [(0.05,0.2),(0.10,0.2),(0.10,0.5),(0.20,0.2)]:
    m,E=make(L,gam,c)
    x0s=[ (2**m-1) ]  # all +1 (bits set -> +1)
    for _ in range(4): x0s.append(int(rng.integers(0,2**m)))
    res=[]
    for x0 in x0s:
        R=rows(m,E,gam,x0,nmax); res.append([u_row(v,m) for v in R])
    res=np.array(res)
    print(f"L={L} m={m} gam={gam} c={c} tanh(2gm)={math.tanh(2*gam*m):.4f}")
    print("   all+  :"," ".join(f"{v:.3f}" for v in res[0]))
    print("   max5x0:"," ".join(f"{v:.3f}" for v in res.max(axis=0)))
    sys.stdout.flush()
