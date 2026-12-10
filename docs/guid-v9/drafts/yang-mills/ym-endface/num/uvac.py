# Round 11 (1): unique-vacuum rescue test in the two-layer toy.  Structured matvec + Lanczos (full reorth).
import numpy as np, sys, time
try: open('/proc/self/oom_score_adj','w').write('1000')
except Exception: pass
from flux import build
def spins(m):
    idx=np.arange(1<<m); return 1-2*((idx[:,None]>>np.arange(m))&1)
class TwoLayer:
    def __init__(s,mx,gx,Jx,ms,gs,Js,eps,delta):
        s.K1,_,s.N1=build(mx,gx,Jx); s.mx,s.ms=mx,ms
        s1=spins(mx); e1=np.sum(s1*np.roll(s1,-1,axis=1),axis=1)/mx
        s2=spins(ms); s.s2=s2
        E2=Js*np.sum(s2*np.roll(s2,-1,axis=1),axis=1)+0.5*delta*np.sum(s2,axis=1)  # field delta per slice (E appears twice)
        s.w2=np.exp(E2); e2=np.sum(s2*np.roll(s2,-1,axis=1),axis=1)/ms
        s.dh=np.exp(0.5*eps*e1[:,None]*e2[None,:])      # D^{1/2}
        s.a,s.b=np.exp(2*gs),np.exp(-2*gs)
        s.N2=1<<ms
    def K2(s,V):   # V shape (N1,N2): apply K2 along axis1
        V=V*s.w2[None,:]
        for l in range(s.ms):
            W=V.reshape(s.N1, s.N2>>(l+1), 2, 1<<l)
            A=W[:,:,0,:].copy(); B=W[:,:,1,:]
            W[:,:,0,:]=s.a*A+s.b*B; W[:,:,1,:]=s.b*A+s.a*B
            V=W.reshape(s.N1,s.N2)
        return V*s.w2[None,:]
    def mv(s,V):
        V=V*s.dh; V=s.K1@s.K2(V); return V*s.dh
def proj(V,sec,z2=None):
    N1=V.shape[0]; F=np.arange(N1)^(N1-1)
    V=0.5*(V+sec*V[F,:])
    if z2 is not None:
        N2=V.shape[1]; G=np.arange(N2)^(N2-1); V=0.5*(V+z2*V[:,G])
    return V
def lanczos_top(op,shape,sec,z2=None,k=3,it=120,seed=0):
    rng=np.random.default_rng(seed); v=proj(rng.standard_normal(shape),sec,z2); v/=np.linalg.norm(v)
    Q=[v]; al=[]; be=[]
    w=proj(op(v),sec,z2)
    for j in range(it):
        a=np.vdot(Q[-1],w); al.append(a); w=w-a*Q[-1]-(be[-1]*Q[-2] if be else 0)
        for q in Q: w-=np.vdot(q,w)*q
        b=np.linalg.norm(w)
        if b<1e-12: break
        be.append(b); Q.append(w/b); w=proj(op(Q[-1]),sec,z2)
    T=np.diag(al)+np.diag(be[:len(al)-1],1)+np.diag(be[:len(al)-1],-1)
    ev=np.sort(np.linalg.eigvalsh(T))[::-1]; return ev[:k]
def gaps(t):
    sh=(t.N1,t.N2)
    le=lanczos_top(t.mv,sh,+1); lo=lanczos_top(t.mv,sh,-1,k=1)
    g_odd=-np.log(lo[0]/le[0]); g_even=-np.log(le[1]/le[0])
    return g_odd,g_even
