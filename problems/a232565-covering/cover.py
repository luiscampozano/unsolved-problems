"""Covering-set search for OEIS A232565 (Ordowski's conjecture), candidate P(7) = 2^128 - 2^18 - 1.

Forms (m >= 0):  R(m) = P*2^m - 1  (Riesel side)   and   D(m) = |P - 2^m|  (dual side).
A prime p with e = ord_p(2) kills a whole residue class of m mod e:
  R: p | P*2^m - 1  <=>  2^m = P^{-1} (mod p)      D: p | P - 2^m  <=>  2^m = P (mod p)
For a modulus L, every prime factor p of 2^L - 1 has ord_p(2) | L; if the classes of all such primes
cover Z/L, the form is divisible by one of finitely many primes for every m, hence composite once the
value exceeds the largest prime (checked separately for the few small m).
Usage: python cover.py N K L1 L2 ...   (N: exponent tower, P = 2^(2^N) - 2^K - 1)
"""
import sys, json, time
from sympy import factorint, divisors, primefactors
from sympy.polys.specialpolys import cyclotomic_poly
from sympy import Symbol

x = Symbol('x')
_cache = {}

def prim_part(d):
    return int(cyclotomic_poly(d, x).subs(x, 2))

def factors_of_phi(d, tlimit):
    if d in _cache: return _cache[d]
    n = prim_part(d); t0 = time.time()
    f = factorint(n, limit=None, use_ecm=True, verbose=False) if n.bit_length() < 240 else factorint(n, limit=10**7)
    ps = [p for p in f]
    full = all(__import__('sympy').isprime(p) for p in ps)
    _cache[d] = (ps, full)
    return ps, full

def dlog2(a, p, e):
    # smallest r in [0, e) with 2^r = a mod p, or None (brute force, e small)
    v = 1
    for r in range(e):
        if v == a % p: return r
        v = v * 2 % p
    return None

def run(N, K, L, tlimit=60, P=None):
    if P is None: P = 2**(2**N) - 2**K - 1
    classes = {'R': {}, 'D': {}}
    incomplete = []
    for d in divisors(L):
        if d == 1: continue
        ps, full = factors_of_phi(d, tlimit)
        if not full: incomplete.append(d)
        for p in ps:
            if not __import__('sympy').isprime(p): continue
            e = min(t for t in divisors(d) if pow(2, t, p) == 1)
            if L % e: continue
            if e > 20000: continue
            rR = dlog2(pow(P, -1, p), p, e) if P % p else None
            rD = dlog2(P, p, e) if P % p else None
            if rR is not None: classes['R'][p] = (e, rR)
            if rD is not None: classes['D'][p] = (e, rD)
    out = {'N': N, 'K': K, 'L': L, 'incomplete_factorisations': incomplete}
    for side in 'RD':
        cov = bytearray(L)
        for p, (e, r) in classes[side].items():
            for m in range(r, L, e): cov[m] = 1
        out[side + '_uncovered'] = L - sum(cov)
        if sum(cov) == L:
            # greedy prune to a small covering set
            items = sorted(classes[side].items(), key=lambda t: t[1][0])
            chosen = []; cov2 = bytearray(L)
            for p, (e, r) in sorted(items, key=lambda t: -len(range(t[1][1], L, t[1][0]))):
                new = any(not cov2[m] for m in range(r, L, e))
                if new:
                    chosen.append((p, e, r))
                    for m in range(r, L, e): cov2[m] = 1
                if sum(cov2) == L: break
            out[side + '_cover'] = chosen
    return out

if __name__ == '__main__':
    N, K = int(sys.argv[1]), int(sys.argv[2])
    res = []
    for L in map(int, sys.argv[3:]):
        t = time.time(); r = run(N, K, L); r['secs'] = round(time.time() - t, 1)
        print(json.dumps(r), flush=True); res.append(r)
