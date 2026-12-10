import numpy as np, sys
from flux import build
def analyze(m,gam,J,nmax=10):
    K,idx,N=build(m,gam,J)
    lam,V=np.linalg.eigh(K)
    Fall=idx^(N-1)
    par=np.einsum('ik,ik->k',V,V[Fall,:])       # <v|F|v> = +-1 (nondegenerate sectors; handle degeneracy by projecting)
    # project onto parity sectors robustly: diagonalise within each sector
    Pe=(np.eye(N)+np.eye(N)[:,Fall])/2
    out={}
    secs={}
    for name,sgn in (("even",1),("odd",-1)):
        # basis of sector: columns (v + sgn*Fv)/..., use projector on K
        P=(np.eye(N)+sgn*np.eye(N)[:,Fall].T)/2
        Ks=P@K@P
        ev,evec=np.linalg.eigh(Ks)
        keep=ev>1e-12*ev.max()
        # remove numerical-zero (other-sector) eigenvalues
        w=ev[keep]; U=evec[:,keep]
        # sector eigenvalues sorted desc
        o=np.argsort(w)[::-1]; secs[name]=(w[o],U[:,o])
    le,Ue=secs["even"]; lo,Uo=secs["odd"]
    lam0=le[0]
    g_odd=-np.log(lo[0]/lam0); g_even=-np.log(le[1]/lam0)
    # observables
    s=1-2*((idx[:,None]>>np.arange(m))&1)
    Oe=np.sum(s*np.roll(s,-1,axis=1),axis=1).astype(float)/m   # even (energy-like)
    Oo=s[:,0].astype(float)                                    # odd (spin)
    v0=Ue[:,0]
    # connected correlators C(n)=sum_{k!=0} |<0|O|k>|^2 (lam_k/lam0)^n
    Ce=[]; Co=[]
    for n in range(1,nmax+1):
        ce=sum((v0@(Oe*Ue[:,k]))**2*(le[k]/lam0)**n for k in range(1,len(le)))
        co=sum((v0@(Oo*Uo[:,k]))**2*(lo[k]/lam0)**n for k in range(len(lo)))
        Ce.append(ce);Co.append(co)
    return g_even,g_odd,np.array(Ce),np.array(Co),lo[:3]/lam0,le[:4]/lam0
if __name__=="__main__":
    for gam,J in ((0.25,0.05),(0.25,0.1),(0.25,0.15),(0.15,0.1)):
        print(f"gamma={gam} J={J}  (Kt=2g={2*gam}, Ks=2J={2*J})")
        for m in (6,8,10):
            ge,go,Ce,Co,lo3,le4=analyze(m,gam,J)
            # effective decay rates from last steps
            re=-np.log(Ce[-1]/Ce[-2]); ro=-np.log(Co[-1]/Co[-2])
            print(f"  m={m:2d}: g_odd(flux)={go:.4f}  g_even(singlet)={ge:.4f}  ratio g_even/g_odd={ge/go:.3f} | corr decay: odd obs {ro:.4f} even obs {re:.4f} | 2*g_odd={2*go:.4f}")
