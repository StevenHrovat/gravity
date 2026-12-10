"""2D Ising twist test: exact Z_p, Z_ap on an L x L torus.
Brute transfer matrix (small L) validates the Kaufman free-fermion formula (any L). mpmath for large L."""
import numpy as np, itertools, sys

def brute(L, K):
    n = L; S = np.array(list(itertools.product([1,-1], repeat=n)))
    row = np.exp(K*np.sum(S*np.roll(S,-1,axis=1),axis=1))      # horizontal bonds in a row
    inter = np.exp(K*S@S.T)                                     # vertical bonds
    T = np.sqrt(row)[:,None]*inter*np.sqrt(row)[None,:]
    w, V = np.linalg.eigh(T)
    flip = np.arange(2**n)[::-1]                                # global spin flip permutes states
    P = np.zeros((2**n,2**n)); P[np.arange(2**n), flip] = 1
    Pd = np.einsum('ij,jk,ki->i', V.T, P, V)                    # parities (+-1)
    Zp = np.sum(w**L); Zap = np.sum(Pd*w**L)
    return Zp, Zap

def Ys(M, N, K):
    """Return (sign_i, log|Y_i|) for the four Kaufman products."""
    c = np.cosh(2*K)/np.tanh(2*K)
    def gam(k):
        if k == 0: return 2*K + np.log(np.tanh(K))
        return np.arccosh(c - np.cos(np.pi*k/N))
    sg = np.ones(4); lg = np.zeros(4)
    def lcosh(x): x=abs(x); return x + np.log1p(np.exp(-2*x)) - np.log(2)
    def lsinh(x): ax=abs(x); return ax + np.log1p(-np.exp(-2*ax)) - np.log(2) if ax>0 else -np.inf
    for r in range(N):
        g1 = gam(2*r+1); g0 = gam(2*r)
        lg[0] += np.log(2)+lcosh(M*g1/2); lg[1] += np.log(2)+lsinh(M*g1/2); sg[1] *= np.sign(g1) if g1!=0 else 0
        lg[2] += np.log(2)+lcosh(M*g0/2); lg[3] += np.log(2)+lsinh(M*g0/2); sg[3] *= np.sign(g0) if g0!=0 else 0
    return sg, lg

def comb(s, sg, lg):
    m = lg.max(); return np.sum(np.array(s)*sg*np.exp(lg-m)), m

if __name__ == '__main__':
    for L in [2,3,4,5,6,7]:
        for K in [0.3, 0.5*np.log(1+np.sqrt(2)), 0.6]:
            Zp, Zap = brute(L, K)
            sg, lg = Ys(L, L, K); lpre = (L*L/2)*np.log(2*np.sinh(2*K)) - np.log(2)
            mp_=[]; ma=[]
            for s in itertools.product([1,-1], repeat=4):
                v, m = comb(s, sg, lg)
                if v<=0: continue
                lv = lpre + m + np.log(v)
                if abs(lv-np.log(Zp))<1e-9: mp_.append(s)
                if Zap>0 and abs(lv-np.log(Zap))<1e-9: ma.append(s)
            print(L, round(K,4), 'Zp', mp_, 'Zap', ma, 'r', Zap/Zp)
