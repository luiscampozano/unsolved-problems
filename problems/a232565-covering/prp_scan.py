"""PRP scan for A232565 at n = 7: look for m with P*2^m - 1 or |P - 2^m| probable prime (a counterexample)."""
import sys, gmpy2
P = gmpy2.mpz(2)**128 - 2**18 - 1
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for m in range(lo, hi):
    R = P * gmpy2.mpz(2)**m - 1
    D = abs(P - gmpy2.mpz(2)**m)
    for name, N in (('R', R), ('D', D)):
        if N > 1 and gmpy2.is_prime(N, 2):
            print(name, m, flush=True)
print('done', lo, hi, flush=True)
