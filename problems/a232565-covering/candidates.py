"""Moduli L to try: L <= LMAX whose prime factors are all <= 13 (smooth moduli, where 2^L - 1 has many small-order primes)."""
import sys
from sympy import primefactors
LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
shards = int(sys.argv[2]) if len(sys.argv) > 2 else 1
shard = int(sys.argv[3]) if len(sys.argv) > 3 else 0
Ls = [L for L in range(12, LMAX + 1) if L % 2 == 0 and max(primefactors(L)) <= 13 and len(primefactors(L)) >= 2]
print(' '.join(str(L) for i, L in enumerate(Ls) if i % shards == shard))
