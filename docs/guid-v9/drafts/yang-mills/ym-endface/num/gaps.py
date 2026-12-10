import numpy as np, sys
try: open('/proc/self/oom_score_adj','w').write('1000')
except Exception: pass
from flux import build
def sector_gaps(K,Fp):
    N=K.shape[0]; reps=np.where(np.arange(N)<Fp)[0]; Fr=Fp[reps]
    A=K[np.ix_(reps,reps)]; B=K[np.ix_(reps,Fr)]
    le=np.sort(np.linalg.eigvalsh(A+B))[::-1][:3]; lo=np.sort(np.linalg.eigvalsh(A-B))[::-1][:2]
    return -np.log(lo[0]/le[0]), -np.log(le[1]/le[0]), -np.log(le[2]/le[0])
if __name__=="__main__":
    gam=float(sys.argv[1]); J=float(sys.argv[2])
    print(f"# gaps gamma={gam} J={J}  (g_odd=flux, g_even=singlet first excited, g_even2=second)")
    for m in [int(x) for x in sys.argv[3].split(',')]:
        K,idx,N=build(m,gam,J); Fp=idx^(N-1)
        go,ge,ge2=sector_gaps(K,Fp); del K
        print(f"m={m:2d} N={N}: g_odd={go:.4f} g_even={ge:.4f} g_even2={ge2:.4f} ratio_even/odd={ge/go:.3f}"); sys.stdout.flush()
