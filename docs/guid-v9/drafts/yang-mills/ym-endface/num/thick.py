import numpy as np, itertools, math, sys
rng=np.random.default_rng(1)
def torus_plaq(L):
    # 2D spatial torus L x L; links (x,y,dir) index
    idx=lambda x,y,d: ((x%L)*L+(y%L))*2+d
    P=[]
    for x in range(L):
        for y in range(L):
            P.append((idx(x,y,0),idx(x+1,y,1),idx(x,y+1,0),idx(x,y,1)))
    return P,2*L*L
def states(m):
    s=((np.arange(2**m)[:,None]>>np.arange(m))&1)*2-1
    return s.astype(np.int8)
def kernel_parts(L,gam,c):
    P,m=torus_plaq(L); S=states(m)
    sig=np.prod(S[:,list(zip(*P))[0]],axis=1)*0
    E=np.zeros(2**m)
    for p in P: E+= np.prod(S[:,list(p)],axis=1)
    E=c*2*E     # c * sum_p Re tr = c*sum 2*sigma_p
    return S,E,m
def flip_index(m): return (2**m-1)-np.arange(2**m)   # flip all bits: spin -> -spin
def Kfull(S,E,gam):
    ov=2*(S.astype(np.int32)@S.astype(np.int32).T)   # sum_l phi = 2*sum x y
    return np.exp(gam*ov+E[:,None]+E[None,:])
def u_of(Kn_rows,m):
    fl=flip_index(m)
    a=Kn_rows; b=Kn_rows[:,fl]
    return np.max(np.abs(a-b)/(a+b),axis=1)
# --- L=2 (m=8): full matrices, max over all x0
print("== interacting Z2 (spatial plaquettes) 2D torus L=2, m=8; u_n = max over ALL (x,y); compare one-step tanh(2*gam*m)")
for gam in [0.02,0.05,0.1,0.2]:
  for c in [0.0,0.2,0.5]:
    S,E,m=kernel_parts(2,gam,c); K=Kfull(S,E,gam)
    Kn=np.eye(2**m); out=[]
    for n in range(1,9):
        Kn=Kn@K; Kn=Kn/Kn.max()
        out.append(u_of(Kn,m).max())
    print(f"gam={gam:5.2f} c={c:3.1f} tanh(2gm)={math.tanh(2*gam*m):.4f} u_n(n=1..8)=", " ".join(f"{v:.3f}" for v in out))
