import numpy as np, sys
from flux import build
gam=float(sys.argv[1]); J=float(sys.argv[2]); m=int(sys.argv[3])
K,idx,N=build(m,gam,J)
lam,V=np.linalg.eigh(K)
print(f"gamma={gam} J={J} m={m}; columns: s, c=Z_S/Z, eflux_S=(1-c)/(1+c)  [defect on s consecutive links, n steps]")
for n in (1,2,4):
    Z=np.sum(lam**n)
    row=[]
    for s in range(1,m+1):
        mask=(1<<s)-1
        Fs=np.einsum('ik,ik->k',V,V[idx^mask,:])
        c=np.sum(lam**n*Fs)/Z
        row.append((s,c,(1-c)/(1+c)))
    print(" n=%d: "%n+"  ".join(f"s{s}:{c:.3f}/{e:.3f}" for s,c,e in row))
