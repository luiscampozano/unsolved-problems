"""Two-state search (climb.cpp) with exact rational confirmation."""
import ctypes, os, subprocess, tempfile, math
from exact import *
_so = os.path.join(tempfile.gettempdir(), f"climb_{os.getuid()}.so")
_src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "climb.cpp")
if not os.path.exists(_so) or os.path.getmtime(_so) < os.path.getmtime(_src):
    _t = _so + str(os.getpid()); subprocess.run(["g++", "-O3", "-march=native", "-shared", "-fPIC", "-o", _t, _src], check=True); os.replace(_t, _so)
_L = ctypes.CDLL(_so); _L.climb.restype = ctypes.c_double
_L.climb.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_ulong, ctypes.c_double, ctypes.POINTER(ctypes.c_double)]


def climb(S, starts=50, steps=2000, seed=0, goal=0.02):
    S = list(S); o = (ctypes.c_double * (len(S) + 2))()
    v = _L.climb((ctypes.c_int * len(S))(*S), len(S), starts, steps, seed, goal, o)
    return v, list(o)


def flows(S, k, p, q):
    u, d = [], []
    for i in (0, 1):
        c = [sum((DIRS[r][1][i] - DIRS[r][0][i]) * v * mono(DIRS[r][0], *t) for r, v in zip(S, k)) for t in (p, q)]
        if p[i] == q[i]: return None
        di = (c[1] - c[0]) / (q[i] - p[i]); d.append(di); u.append(di * p[i] - c[0])
    return u, d


def confirm2(S, z, dens=(10**6, 1000, 100, 30, 10, 5, 3, 2, 1)):
    """Exact witness (S, k, u, d, [p, q]) from climb parameters; simplest denominators that still work."""
    out = None
    for den in dens:
        p, q = (Q(1), Q(1)), (rat(math.exp(z[0]), den), rat(math.exp(z[1]), den)); k = [rat(math.exp(a), den) for a in z[2:]]
        if not all(k) or not all(q): break
        w = flows(S, k, p, q)
        if w and check(S, k, w[0], w[1], [p, q]): out = (tuple(S), k, w[0], w[1], [p, q])
    return out
