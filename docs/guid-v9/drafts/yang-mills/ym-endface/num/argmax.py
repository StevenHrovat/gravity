import numpy as np, sys
from flux import build
gam=0.25
def bits(x,m): return ''.join('+' if not (x>>l)&1 else '-' for l in range(m))
def analyze(m,J,ns=(1,2,4,8)):
    K,idx,N=build(m,gam,J)
    lam,V=np.linalg.eigh(K)
    psi=np.abs(V[:,-1]); lam0=lam[-1]
    pi=psi**2
    Fall=idx^(N-1)
    pc=np.array([bin(i).count('1') for i in range(N)])      # popcount
    # Hamming distance between x,y: popcount(x^y)
    ham=np.zeros((N,N),dtype=np.int8)
    for ys in range(0,N,512):
        ham[:,ys:ys+512]=pc[(idx[:,None]^idx[None,ys:ys+512])]
    ov=m-2*ham.astype(np.int16)                               # sum x_l y_l
    res=[]
    for n in ns:
        Kn=(V*lam**n)@V.T
        Kf=Kn[:,Fall]
        r=np.abs(Kn-Kf)/(Kn+Kf)
        am=np.unravel_index(np.argmax(r),r.shape)
        rmax=r[am]
        frozen=r[0,0]
        # running sup after excising B_k = {|ov| >= m-2k}
        sup_k={}
        for k in range(0,m//2+1):
            mask=np.abs(ov)<m-2*k
            sup_k[k]=r[mask].max() if mask.any() else float('nan')
        # measures
        M1=(psi[:,None]*psi[None,:])*Kn/lam0**n          # joint stationary at sep n
        M1/=M1.sum()
        M2=pi[:,None]*pi[None,:]
        out=dict(n=n,rmax=rmax,am=am,ovam=int(ov[am]),frozen=frozen,
                 top_degenerate=int(np.sum(r>=rmax-1e-9)),sup_k=sup_k)
        for name,M in (("M1",M1),("M2",M2)):
            out[name+"_mean"]=float((M*r).sum())
            # median
            o=np.argsort(r.ravel()); cw=np.cumsum(M.ravel()[o]); med=r.ravel()[o][np.searchsorted(cw,0.5)]
            out[name+"_med"]=float(med)
            for u in (0.3,0.5,0.7):
                out[name+f"_P>{u}"]=float(M[r>u].sum())
            out[name+"_Pov_le2"]=float(M[np.abs(ov)<=2].sum())
        res.append(out)
        del Kn,Kf,r,M1,M2
    return res
if __name__=="__main__":
    J=float(sys.argv[1])
    for m in [int(a) for a in sys.argv[2:]]:
        for o in analyze(m,J):
            am=o['am']
            print(f"J={J} m={m} n={o['n']}: sup={o['rmax']:.4f} argmax=(x={bits(am[0],m)}, y={bits(am[1],m)}) ov={o['ovam']} #ties={o['top_degenerate']} frozen(1,1)={o['frozen']:.4f}")
            print("    sup after excising B_k(|ov|>=m-2k): "+" ".join(f"k{k}:{v:.3f}" for k,v in o['sup_k'].items() if k<=4))
            for nm in ("M1","M2"):
                print(f"    {nm}: mean r={o[nm+'_mean']:.4f} median r={o[nm+'_med']:.4f}  P(r>.3)={o[nm+'_P>0.3']:.3f} P(r>.5)={o[nm+'_P>0.5']:.3f} P(r>.7)={o[nm+'_P>0.7']:.3f}  P(|ov|<=2)={o[nm+'_Pov_le2']:.3f}")
