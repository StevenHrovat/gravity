import numpy as np, sys
m=int(sys.argv[1]); n=int(sys.argv[2]); Ks=float(sys.argv[3]); Kt=float(sys.argv[4])
N=1<<m; idx=np.arange(N); s=1-2*((idx[:,None]>>np.arange(m))&1)
# transfer: spatial energy half on each side: E(x)=Ks/2*sum x x'  per side -> total Ks per slice
E=0.5*Ks*np.sum(s*np.roll(s,-1,axis=1),axis=1)
def Kmat(S):
    sg=np.ones(m); sg[list(S)]=-1
    ov=(s*sg)@s.T
    return np.exp(Kt*ov+E[:,None]+E[None,:])
K=Kmat([]); Kn=np.linalg.matrix_power(K,n-1)
Z=np.trace(K@Kn)
print("exact log(Z_S/Z) for s=1..m (bond-flip on s consecutive links):")
print(" ".join(f"{np.log(np.trace(Kmat(range(k))@Kn)/Z):.4f}" for k in range(1,m+1)))
