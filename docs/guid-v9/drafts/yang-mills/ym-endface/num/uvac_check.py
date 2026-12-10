# check Lanczos vs dense (twolayer_c) at ms=6, ordered, eps=0.2, delta=0: expect g_odd 0.3342, g_even 0.00014
from uvac import TwoLayer,gaps
print(gaps(TwoLayer(3,0.25,0.1,6,0.5,0.25,0.2,0.0)))
print(gaps(TwoLayer(3,0.25,0.1,6,0.1,0.05,0.2,0.0)), "expect ~0.4046, 1.3755")
