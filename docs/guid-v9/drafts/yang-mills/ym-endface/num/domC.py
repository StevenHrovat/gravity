import numpy as np
from flux import build
gam=0.25
for J in (0.0,0.1):
    print(f"J={J} gamma={gam}")
    for m in (6,8,10,12):
        K,idx,N=build(m,gam,J)
        lam,V=np.linalg.eigh(K)
        Fall=idx^(N-1)
        FV=V[Fall,:]
        for n in (2,4,8):
            Kn=(V*lam**n)@V.T
            Kf=Kn[:,Fall]                      # K^n(x, F y)
            u_pair=np.max(np.abs(Kn-Kf)/(Kn+Kf))   # sup over all pairs (x,y), sector e=1
            Z=np.trace(Kn)
            ef={}
            for s in (1,2,m):
                mask=(1<<s)-1
                Zs=np.sum(Kn[idx,idx^mask])
                ef[s]=(Z-Zs)/(Z+Zs)
            print(f"  m={m:2d} n={n}: pair-sup={u_pair:.4f} | eflux_S1={ef[1]:.4f} eflux_S2={ef[2]:.4f} eflux_all={ef[m]:.4f} | C_S1={u_pair/ef[1]:.2f} C_S2={u_pair/ef[2]:.2f} C_all={u_pair/ef[m]:.2f}")
