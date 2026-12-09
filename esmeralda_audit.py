"""Finite numerical diagnostics, NOT a proof of RH or Legendre.
Run: python esmeralda_audit.py --self-test
     python esmeralda_audit.py --max-n 100 --zeros 50
Optional mpmath is required only to compute zeta zeros in the second command.
"""
import argparse
import cmath
import math
import unittest


def zero_pair(x, gamma, beta=0.5):
    """2 Re(x**rho/rho), for rho=beta+i*gamma and its conjugate."""
    if x <= 1 or gamma <= 0 or not 0 < beta < 1:
        raise ValueError("require x>1, gamma>0 and 0<beta<1")
    phase = gamma * math.log(x)
    return (2 * x**beta * (beta*math.cos(phase) + gamma*math.sin(phase))
            / (beta*beta + gamma*gamma))


def psi_truncated(x, gammas):
    """Truncated explicit formula using supplied critical-line zeros only."""
    if x <= 1:
        raise ValueError("require x>1")
    return (x - math.fsum(zero_pair(x, g) for g in gammas)
            - math.log(2*math.pi) - 0.5*math.log1p(-x**-2))


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = b"\x00" * ((limit-p*p)//p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def von_mangoldt_table(limit):
    values = [0.0] * (limit + 1)
    primes = primes_up_to(limit)
    for p in primes:
        power = p
        while power <= limit:
            values[power] = math.log(p)
            power *= p
    return primes, values


def smooth_weight(t):
    """Normalized smooth bump, strictly positive only for 0<t<1."""
    return math.exp(4 - 1/(t*(1-t))) if 0 < t < 1 else 0.0


def prime_power_budget(n):
    """Upper bound for weighted contributions of proper powers in open interval."""
    b = (n+1)**2
    max_exponent = (b-1).bit_length() - 1
    return math.log(b) * math.fsum(1/k for k in range(3, max_exponent+1))


def interval_stats(n, primes, mangoldt, gammas):
    from bisect import bisect_left, bisect_right
    a, b = n*n, (n+1)**2
    c = n*(n+1)
    p_count = bisect_left(primes, b) - bisect_right(primes, a)
    lower = bisect_left(primes, c) - bisect_right(primes, a)
    upper = bisect_left(primes, b) - bisect_right(primes, c)
    # The explicit formula equals psi_0 at discontinuities (half jump).
    actual = math.fsum(mangoldt[a+1:b]) + (mangoldt[a]+mangoldt[b])/2
    predicted = psi_truncated(b, gammas) - psi_truncated(a, gammas)
    weighted = math.fsum(mangoldt[j]*smooth_weight((j-a)/(b-a))
                         for j in range(a+1, b))
    prime_weight = math.fsum(math.log(p)*smooth_weight((p-a)/(b-a))
                             for p in primes[bisect_right(primes,a):bisect_left(primes,b)])
    return dict(n=n, primes=p_count, lower=lower, upper=upper,
                psi0_delta=actual, psi0_prediction=predicted,
                abs_error=abs(actual-predicted), weighted=weighted,
                prime_weight=prime_weight, proper_power_weight=weighted-prime_weight,
                power_budget=prime_power_budget(n))


class AuditTests(unittest.TestCase):
    def test_pair_matches_complex(self):
        for x in (2.5, 100.0, 1e6):
            for beta in (0.5, 0.7):
                for gamma in (14.134725, 21.022040, 500.0):
                    rho = complex(beta, gamma)
                    expected = 2*(cmath.exp(rho*math.log(x))/rho).real
                    self.assertTrue(math.isclose(zero_pair(x,gamma,beta), expected,
                                                 rel_tol=1e-10, abs_tol=1e-10))

    def test_known_primes_and_powers(self):
        primes, v = von_mangoldt_table(30)
        self.assertEqual(primes,[2,3,5,7,11,13,17,19,23,29])
        self.assertAlmostEqual(v[8],math.log(2))
        self.assertAlmostEqual(v[9],math.log(3))
        self.assertEqual(v[12],0)

    def test_open_intervals_and_power_bound(self):
        primes, v = von_mangoldt_table(101**2)
        for n in range(2,101):
            s = interval_stats(n,primes,v,[])
            self.assertEqual(s['primes'],s['lower']+s['upper'])
            self.assertGreater(s['primes'],0)
            self.assertGreaterEqual(s['proper_power_weight'],-1e-10)
            self.assertLessEqual(s['proper_power_weight'],s['power_budget']+1e-10)
        s = interval_stats(2,primes,v,[])
        self.assertEqual(s['primes'],2)
        self.assertAlmostEqual(s['psi0_delta'],math.log(5)+math.log(7)+math.log(2)
                               +(math.log(2)+math.log(3))/2)

    def test_weight_support(self):
        self.assertEqual(smooth_weight(0),0)
        self.assertEqual(smooth_weight(1),0)
        self.assertEqual(smooth_weight(-0.1),0)
        self.assertEqual(smooth_weight(1.1),0)
        self.assertAlmostEqual(smooth_weight(0.5),1)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test',action='store_true')
    parser.add_argument('--max-n',type=int,default=100)
    parser.add_argument('--zeros',type=int,default=50)
    args=parser.parse_args()
    if args.self_test:
        unittest.main(argv=['audit'],verbosity=2)
        return
    if not 2 <= args.max_n <= 1000 or not 1 <= args.zeros <= 500:
        parser.error('use 2<=max-n<=1000 and 1<=zeros<=500')
    import mpmath
    mpmath.mp.dps=30
    gammas=[float(mpmath.zetazero(k).imag) for k in range(1,args.zeros+1)]
    primes,v=von_mangoldt_table((args.max_n+1)**2)
    rows=[interval_stats(n,primes,v,gammas) for n in range(2,args.max_n+1)]
    print(f'n=2..{args.max_n}: {len(rows)} contiguous samples; {len(gammas)} line zeros')
    print(f'Legendre successes: {sum(r["primes"]>0 for r in rows)}/{len(rows)}')
    print(f'Oppermann split successes: {sum(r["lower"]>0 and r["upper"]>0 for r in rows)}/{len(rows)}')
    print(f'Mean absolute psi_0 increment error: {math.fsum(r["abs_error"] for r in rows)/len(rows):.6f}')
    print(f'Max absolute psi_0 increment error: {max(r["abs_error"] for r in rows):.6f}')
    print('Finite diagnostics only; no assertion about unseen zeros or asymptotic error.')


if __name__=='__main__':
    main()
