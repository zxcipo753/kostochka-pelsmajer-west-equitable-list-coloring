"""Finite checks of the partial cover and the closing inequalities.

All inequalities are tested after clearing denominators. No counterexample
to the coloring theorem is assumed or generated. The tests use abstract
incidences and numerical relaxations, as described in README.md.
"""
from itertools import combinations, product
from math import comb
import json


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def partial_cover():
    """Enumerate disjoint pairs, singles and deleted sets on <= 6 labels."""
    tested = 0
    for n in range(1, 7):
        labels = range(n)
        edges = list(combinations(labels, 2))
        for r in range(n // 2 + 1):
            for pairs in combinations(edges, r):
                paired = set(v for edge in pairs for v in edge)
                if len(paired) != 2*r:
                    continue
                for mask in range(1 << n):
                    if any(mask >> v & 1 for v in paired):
                        continue
                    singles = {v for v in labels if mask >> v & 1}
                    for delete in range(1 << n):
                        omega = {v for v in labels if delete >> v & 1}
                        remaining = sum(omega.isdisjoint(edge) for edge in pairs)
                        require(len(singles - omega) >= len(singles) + r
                                - len(omega) - remaining, (pairs, mask, delete))
                        tested += 1
    return tested


def weights():
    """Check the two weight choices on all labeled graphs through order 5."""
    graphs = cliques = independent = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for bits in range(1 << len(edges)):
            graphs += 1
            adj = [set() for _ in range(n)]
            for i, (v, w) in enumerate(edges):
                if bits >> i & 1:
                    adj[v].add(w)
                    adj[w].add(v)
            # 60 is divisible by every possible closed degree.
            for mask in range(1, 1 << n):
                group = {v for v in range(n) if mask >> v & 1}
                if all(group - {v} <= adj[v] for v in group):
                    require(sum(60 // (1 + len(adj[v])) for v in group) <= 60,
                            (n, bits, mask))
                    cliques += 1
                if (all(group.isdisjoint(adj[v]) for v in group)
                        and all(v in group or group & adj[v] for v in range(n))):
                    require(sum(1 + len(adj[v]) for v in group) >= n, (n, bits, mask))
                    independent += 1
    return graphs, cliques, independent


def exceptional():
    """Check the estimate after removing the b-m term in Case I."""
    checked = 0
    for m in range(3, 70):
        for z in range(2, m):
            for x in range(min(m+1-z, (m+z-4)//2) + 1):
                require(6*m*x + max(0, m-2*x)*x <= 2*m*(x+max(m, 2*x))
                        <= 2*m*(x+m+z-2), (m, z, x))
                checked += 1
    return checked


def shortfall():
    """Stress-test the price savings and the final count at boundary data.

    L counts tight prefixes. Maximize theta subject to its two upper
    bounds. Use both extremes of the eligible star counts. The constraints
    are relaxed: a tree or coloring need not realize the tuple.
    """
    checked = over = negative = 0
    for z in range(3, 29):
        for s in (3, 4, 6, 19, 101):
            for L in range(3, (z*s - 1)//(s-1) + 1):
                for m in sorted({z+1, z+2, z+L//2, z+L+1, 5*z}):
                    for n1 in sorted({max(0, L+z+1-m), L}):
                        for n2 in sorted({0, L-n1}):
                            c = 3*L - 2*n1 - n2
                            bound = min(2*L-z-2, m+(z-1)//(s-1))
                            for theta, h, b in product(
                                    sorted({-1, min(m, bound), bound}),
                                    sorted({3, 4, m}),
                                    (m, m+1, m*s-1, m*s, m*s+1, 10**18)):
                                q = max(0, theta-m)
                                state = (z, s, L, m, n1, n2, theta, h, b)
                                require(q <= n1 and (s-1)*q <= z-1, state)
                                price = b+m+h
                                # Lower bound on savings using the actual two caps.
                                saving = (price - min(1+b, m*s+1))*n1
                                if b == m:
                                    saving += 2*max(0, price-2*(b+2))*n2
                                omissions = b if b > m else 0
                                raw = price*theta - saving - m*omissions
                                common = (2*m+h)*theta - (m+h-1)*n1 - (h-4)*n2
                                require(raw <= common < m*(2*z-2+c), state)
                                require(m*c + (m+h)*n1 + h*n2 >= (2*m+h)*L, state)
                                require(n1+4*n2 < 4*m, state)
                                over += int(b > m and theta > m)
                                negative += int(theta < 0)
                                checked += 1
    return checked, over, negative


def example():
    x = 5999+1-3000
    lower = 9*((32-18)*x+29+2)
    degree = 29*4031
    paths = 29*4000+sum(comb(d+1, 2) for d in (13, 13, 3))
    require(lower > degree > paths, (lower, degree, paths))
    return dict(lower=lower, degree_only=degree, paths=paths)


if __name__ == "__main__":
    graphs, cliques, sets = weights()
    cases, large, negative = shortfall()
    print(json.dumps(dict(pair_tests=partial_cover(), graphs=graphs, cliques=cliques,
                          maximal_independent_sets=sets, case_I=exceptional(),
                          case_II=cases, theta_over_m_and_b_over_m=large,
                          negative_theta=negative, example=example()), indent=2))
