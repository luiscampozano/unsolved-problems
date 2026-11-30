"""Covering-set search, version 2 (for GitHub Actions shards).

For P = 2^(2^N) - 2^K - 1 and modulus L, collect primes p with ord_p(2) | L from two sources:
  (a) full factorisation of Phi_d(2) for every d | L with Phi_d(2) below 230 bits (sympy, ECM);
  (b) a sieve over p = 1 + k*d <= B for every d | L (any prime with ord_p(2) = d is 1 mod d).
Each prime kills one residue class of m mod ord_p(2) on each side:
  R(m) = P*2^m - 1 :  2^m = P^{-1} (mod p)        D(m) = |P - 2^m| :  2^m = P (mod p)
Prints, per L, how many residues mod L stay uncovered on each side (0 = covering set found, listed).
Usage: python cover2.py N K B L1 L2 ...
"""
import sys, json, time
from sympy import divisors, isprime, factorint, discrete_log
from sympy.polys.specialpolys import cyclotomic_poly
from sympy.abc import x

phi_cache, sieve_cache = {}, {}

def primes_full(d):
    if d not in phi_cache:
        n = int(cyclotomic_poly(d, x).subs(x, 2))
        phi_cache[d] = [p for p in factorint(n, use_ecm=True) if isprime(p)] if n.bit_length() <= 230 else []
    return phi_cache[d]

def primes_sieve(d, B):
    key = (d, B)
    if key not in sieve_cache:
        out = []
        for p in range(d + 1, B, d):
            if pow(2, d, p) == 1 and isprime(p):
                out.append(p)
        sieve_cache[key] = out
    return sieve_cache[key]

def order2(p, d):
    return min(t for t in divisors(d) if pow(2, t, p) == 1)

def run(N, K, L, B):
    P = 2**(2**N) - 2**K - 1
    cls = {'R': {}, 'D': {}}
    for d in divisors(L):
        if d == 1: continue
        full = primes_full(d)
        sv = primes_sieve(d, B) if (d >= 64 or not full) else []
        for p in set(full) | set(sv):
            if P % p == 0: continue
            e = order2(p, d)
            for side, target in (('R', pow(P, -1, p)), ('D', P % p)):
                try:
                    r = discrete_log(p, target, 2) % e
                except ValueError:
                    continue
                cls[side][p] = (e, r)
    out = {'N': N, 'K': K, 'L': L, 'B': B}
    for side in 'RD':
        cov = bytearray(L)
        for p, (e, r) in cls[side].items():
            cov[r::e] = b'\x01' * len(range(r, L, e))
        unc = [m for m in range(L) if not cov[m]]
        out[side + '_uncovered'] = len(unc)
        out[side + '_uncovered_sample'] = unc[:12]
        if not unc:
            chosen, cov2 = [], bytearray(L)
            for p, (e, r) in sorted(cls[side].items(), key=lambda t: t[1][0]):
                if any(not cov2[m] for m in range(r, L, e)):
                    chosen.append([p, e, r]); cov2[r::e] = b'\x01' * len(range(r, L, e))
            out[side + '_cover'] = chosen
    return out

if __name__ == '__main__':
    N, K, B = map(int, sys.argv[1:4])
    for L in map(int, sys.argv[4:]):
        t = time.time(); r = run(N, K, L, B); r['secs'] = round(time.time() - t, 1)
        print(json.dumps(r), flush=True)
