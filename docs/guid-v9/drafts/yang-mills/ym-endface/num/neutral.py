# NeutralDobrushin numerics (round 10).  All exact dense linear algebra, float64.
import numpy as np, sys, time
try:
    open('/proc/self/oom_score_adj','w').write('1000')
except Exception: pass
from flux import build

def perron(K, iters=600):
    v=np.ones(K.shape[0]); 
    for _ in range(iters):
        w=K@v; lam=np.linalg.norm(w); v=w/lam
    lam=v@(K@v); return lam, v

def maxpair_L1(R, chunk=64):
    """max_{i,j} 0.5*||R_i-R_j||_1"""
    best=0.0
    for a in range(0,R.shape[0],chunk):
        B=R[a:a+chunk]
        d=np.abs(B[:,None,:]-R[None,:,:]).sum(2)
        best=max(best,d.max())
    return 0.5*best

def markov_powers(K, ns):
    lam,phi=perron(K)
    P=(K*phi[None,:])/(lam*phi[:,None])
    out={}; Pn=np.eye(K.shape[0]); nmax=max(ns)
    for n in range(1,nmax+1):
        Pn=Pn@P
        if n in ns: out[n]=Pn.copy()
    return out,lam,phi

def coeffs(K, Fp, nlist, classmaps):
    N=K.shape[0]; h=N//2
    Ps,lam,phi=markov_powers(K,set(nlist))
    res={}
    # F-orbit reps: states with F-image index larger. Fp is the permutation index->F(index)
    reps=np.array([i for i in range(N) if i<Fp[i]])
    Fr=Fp[reps]
    for n in nlist:
        Pn=Ps[n]
        Pe=Pn[np.ix_(reps,reps)]+Pn[np.ix_(reps,Fr)]      # lumped (neutral) kernel on orbit space
        Po=Pn[np.ix_(reps,reps)]-Pn[np.ix_(reps,Fr)]      # odd-sector (signed) kernel
        c_full=maxpair_L1(Pn)
        c_even=maxpair_L1(Pe)
        c_odd=np.abs(Po).sum(1).max()                     # sup-norm of P_n on odd functions
        r={'full':c_full,'even':c_even,'odd':c_odd}
        for name,cm in classmaps.items():
            ncl=cm.max()+1
            A=np.zeros((N,ncl)); A[np.arange(N),cm]=1
            Q=Pn@A
            r['loc:'+name]=maxpair_L1(Q)
        res[n]=r
    return res

def F_perm(m):
    return np.arange(1<<m)^((1<<m)-1)

def single_classmaps(m):
    N=1<<m; idx=np.arange(N); s=1-2*((idx[:,None]>>np.arange(m))&1)
    cms={}
    # even window obs on sites {0,1}: agree/disagree
    cms['even_w2']=((s[:,0]*s[:,1])>0).astype(int)
    # even window on sites {0,1,2}: classes of (s0s1,s1s2)
    cms['even_w3']=(((s[:,0]*s[:,1])>0).astype(int)*2+((s[:,1]*s[:,2])>0).astype(int))
    # odd-capable window: spin s0 itself (not F-even): uses full window state
    cms['full_s0']=(s[:,0]>0).astype(int)
    return cms

if __name__=="__main__":
    gam=float(sys.argv[1]); J=float(sys.argv[2]); ms=[int(x) for x in sys.argv[3].split(',')]
    nl=[1,2,3,4,6,8]
    print(f"# single layer gamma={gam} J={J}: Kt=2g={2*gam} Ks=2J={2*J}")
    for m in ms:
        t=time.time()
        K,idx,N=build(m,gam,J)
        res=coeffs(K,F_perm(m),nl,single_classmaps(m))
        print(f"m={m} (N={N})")
        for n in nl:
            r=res[n]
            print(f"  n={n}: global c_full={r['full']:.4f} c_even(neutral)={r['even']:.4f} c_odd(flux, sup-norm)={r['odd']:.4f} | local: even_w2={r['loc:even_w2']:.4f} even_w3={r['loc:even_w3']:.4f} full_s0={r['loc:full_s0']:.4f}")
        sys.stdout.flush()
