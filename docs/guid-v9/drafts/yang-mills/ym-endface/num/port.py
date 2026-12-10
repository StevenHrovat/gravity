import numpy as np, sys
from flux import build
gam=0.25
def run(m,J,ns=(1,2,4,8),Ss=(0,2,4),ks=(1,2,3)):
    K,idx,N=build(m,gam,J)
    lam,V=np.linalg.eigh(K); psi=np.abs(V[:,-1]); lam0=lam[-1]; pi=psi**2
    Fall=idx^(N-1); pc=np.array([bin(i).count('1') for i in range(N)])
    ham=np.zeros((N,N),dtype=np.int16)
    for ys in range(0,N,512): ham[:,ys:ys+512]=pc[(idx[:,None]^idx[None,ys:ys+512])]
    ov=m-2*ham; amin=np.minimum(ham,m-ham)   # min disagreement count w.r.t. y or Fy
    out=[]
    for n in ns:
        Kn=(V*lam**n)@V.T; Kf=Kn[:,Fall]; r=np.abs(Kn-Kf)/(Kn+Kf)
        Z=np.trace(Kn); Zt=np.sum(Kn[idx,Fall]); rho_all=(Z-Zt)/(Z+Zt)
        M2=pi[:,None]*pi[None,:]; M1=(psi[:,None]*psi[None,:])*Kn/lam0**n; M1/=M1.sum()
        row=dict(n=n,rho_all=rho_all,frozen=r[0,0])
        for S in Ss:
            msk=np.abs(ov)<=S
            row[f"supR{S}"]=r[msk].max(); row[f"PM1_R{S}"]=M1[msk].sum(); row[f"PM2_R{S}"]=M2[msk].sum()
        for k in ks:
            msk=amin<=k
            row[f"supB{k}"]=r[msk].max(); row[f"PM1_B{k}"]=M1[msk].sum(); row[f"PM2_B{k}"]=M2[msk].sum()
        out.append(row); del Kn,Kf,r,M1,M2
    return out
J=float(sys.argv[1])
for m in [int(a) for a in sys.argv[2:]]:
    for o in run(m,J):
        s=f"J={J} m={m:2d} n={o['n']}: rho_all={o['rho_all']:.4f} frozen={o['frozen']:.4f} | "
        s+=" ".join(f"supR{S}={o[f'supR{S}']:.4f}" for S in (0,2,4))+" | "
        s+=" ".join(f"P2(R{S})={o[f'PM2_R{S}']:.3f}" for S in (0,2,4))+" | "
        s+=" ".join(f"supB{k}={o[f'supB{k}']:.4f}" for k in (1,2,3))+" "+" ".join(f"P2(B{k})={o[f'PM2_B{k}']:.4f}/P1={o[f'PM1_B{k}']:.4f}" for k in (1,2,3))
        print(s,flush=True)
