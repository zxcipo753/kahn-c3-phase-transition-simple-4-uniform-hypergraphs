"""Exact finite certificates for the triple-codegree threshold. No input files."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


rejections = set()


def reject(name, reason, fn, *args):
    require(name not in rejections, "duplicate control name")
    try:
        fn(*args)
    except RuntimeError as err:
        require(str(err) == reason, "unexpected failure in " + name + " " + str(err))
        rejections.add(name)
    else:
        raise RuntimeError("accepted mutation " + name)


def pc(x):
    return bin(x).count("1")


def ones(k):
    return (1 << k) - 1


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def disjoint(edges):
    used = set()
    for edge in edges:
        if not used.isdisjoint(edge):
            return False
        used.update(edge)
    return True


def check_matching(edges, ix):
    require(len(set(ix)) == len(ix), "label twice")
    require(disjoint(edges[j] for j in ix), "intersection")


def check_ranks(edges, rank):
    require(all(len(set(e)) == len(e) == rank for e in edges), "rank")
    require(len({frozenset(e) for e in edges}) == len(edges), "repeated support")


def degrees(edges, top):
    out = []
    for r in range(1, top + 1):
        counts = Counter(c for e in edges for c in combinations(sorted(e), r))
        out.append(max(counts.values(), default=0))
    return tuple(out)


def profile(edges, wanted):
    require(degrees(edges, len(wanted)) == wanted, "codegrees")


def schedule(edges, colors, palettes):
    require(len(edges) == len(colors) == len(palettes), "incomplete")
    rows = defaultdict(set)
    for e, c, palette in zip(edges, colors, palettes):
        require(c in palette, "outside list")
        require(rows[c].isdisjoint(e), "color conflict")
        rows[c].update(e)


def check_cover(edges, law, total):
    mass = [0] * len(edges)
    for ix, w in law:
        require(w >= 0, "negative mass")
        check_matching(edges, ix)
        for j in ix:
            mass[j] += w
    require(all(w == 1 for w in mass), "coverage")
    require(sum(w for _, w in law) == total, "wrong budget")


def bijection(edges, ext):
    require(len(edges) == len(ext), "lost label")
    for a, b in zip(edges, ext):
        require(set(a).issubset(b), "lost point")
    for i, j in combinations(range(len(edges)), 2):
        require(bool(set(edges[i]).intersection(edges[j])) ==
                bool(set(ext[i]).intersection(ext[j])), "new conflict")


def pad(edges):
    p = 1 + max(v for e in edges for v in e)
    out = []
    for e in edges:
        out.append(tuple(e) + tuple(range(p, p + 4 - len(e))))
        p += 4 - len(e)
    check_ranks(out, 4)
    return out


def padding_checks():
    edges = [(0, 1, 2), (0, 1, 2), (0, 3), (4, 5), (4, 6, 7)]
    ext = pad(edges)
    bijection(edges, ext)
    profile(ext, (3, 2, 2, 1))
    for ix in subsets(range(len(edges))):
        require(disjoint(edges[i] for i in ix) == disjoint(ext[i] for i in ix),
                "matching correspondence")
    for m in (2, 5, 9):
        triangle = [(0, 1), (0, 2), (1, 2)] * m
        four = pad(triangle)
        profile(four, (2*m, m, 1, 1))
        require(all(set(a).intersection(b) for a, b in combinations(four, 2)),
                "clique")
        check_cover(four, [((i,), 1) for i in range(3*m)], 3*m)
        schedule(four, list(range(3*m)), [range(3*m)] * (3*m))
    for m in range(2, 8):
        wired = [(2*i, 2*i+1, 2*m+2*j, 2*m+2*j+1)
                 for i, j in product(range(m), repeat=2)]
        check_ranks(wired, 4)
        profile(wired, (m, m, 1, 1))
        require(set(Counter(x for edge in wired for x in edge).values()) == {m}, "nonprivate wires")
        wire_colors = [(i+j) % m for i, j in product(range(m), repeat=2)]
        schedule(wired, wire_colors, [range(m)]*len(wired))
        check_cover(wired, [(tuple(k for k, c in enumerate(wire_colors) if c == a), 1)
                            for a in range(m)], m)
        edges = [(0, 1, 2+i, 2+m+i) for i in range(m)]
        profile(edges, (m, m, 1, 1))
        require(disjoint(e[2:] for e in edges), "link matching")
        latin = pad([(i, m+j, 2*m+(i+j) % m) for i in range(m) for j in range(m)])
        profile(latin, (m, 1, 1, 1))
        require(any(disjoint((a, b)) for a, b in combinations(latin, 2)) == (m >= 3), "clone split")
    reject("merged copies in a port", "repeated support", check_ranks,
           [(0, 1, 2, 3), (3, 0, 1, 2)], 4)
    reject("private vertex reused inside job", "rank", check_ranks, [(0, 1, 2, 2)], 4)
    reject("forgotten label", "lost label", bijection, [(0, 1)] * 2, [(0, 1, 2, 3)])
    reject("split third point", "lost point", bijection, [(1, 2, 3)], [(1, 2, 4, 5)])
    reject("private overlap on disjoint jobs", "new conflict", bijection,
           [(0, 1), (2, 3)], [(0, 1, 4, 5), (2, 3, 4, 6)])
    reject("link with repeated endpoint", "codegrees", profile,
           [(0, 1, 2, 3), (0, 1, 2, 4)], (2, 2, 1, 1))
    reject("pair degree inferred from triple degree", "codegrees", profile,
           [(0, 1, 2, 3), (0, 1, 4, 5)], (2, 1, 1, 1))
    reject("two copies in one matching", "intersection", check_matching, ext, [0, 1])
    reject("double credit to same label", "label twice", check_matching, ext, [1, 1])
    reject("missing half covering mass", "coverage", check_cover, ext[:1],
           [((0,), F(1, 2))], F(1, 2))
    reject("spurious negative certificate", "negative mass", check_cover, ext[:1],
           [((0,), 2), ((0,), -1)], 1)
    reject("cover below its own mass", "wrong budget", check_cover, ext[:1], [((0,), 1)], 0)
    reject("unequal list violation", "outside list", schedule, ext[:2], [0, 1], [{0}, {2}])
    reject("same color on different copies", "color conflict", schedule, ext[:2],
           [0, 0], [{0}, {0}])
    reject("partial assignment passed as total", "incomplete", schedule, ext[:2], [0], [{0}])


P = ([(i, (i+1) % 5) for i in range(5)] +
     [(5+i, 5+(i+2) % 5) for i in range(5)] + [(i, i+5) for i in range(5)])
PM = [ix for ix in combinations(range(15), 5) if disjoint(P[j] for j in ix)]
FOUR = [1, 2, 1, 2, 3, 1, 2, 2, 3, 1] + [0]*5


def stress_tests():
    cases = 0
    for d in range(1, 12):
        for r in range(1, d+1):
            for t in range(1, r+1):
                star = [(0, 1+3*i, 2+3*i, 3+3*i) for i in range(d)]
                v = 3*d+1
                edges = pad(star+[(v, v+1)]*r+[(v+2, v+3, v+4)]*t)
                profile(edges, (d, r, t, 1))
                colors = list(range(d))+list(range(r))+list(range(t))
                schedule(edges, colors, [range(d)]*len(edges))
                check_cover(edges, [(tuple(i for i, k in enumerate(colors) if c == k), 1)
                                    for c in range(d)], d)
                cases += 1
    for t in (1, 2, 4):
        family = pad([(0, 1, i) for i in range(2, 7) for _ in range(t)])
        profile(family, (5*t, 5*t, t, 1))
        for test in combinations(range(2, 10), 4):
            hits = sum(bool(set(test).intersection(e)) for e in family)
            require(hits <= 4*t, "outside transversal")
        require(sum(bool(set(range(2, 6)).intersection(e)) for e in family) == 4*t,
                "sharp outside test")
    for k in (1, 2, 3, 4):
        names = set(range(2*k))
        for selection in subsets(names):
            left = set(selection)
            require(any(any(set(s).isdisjoint(part) for s in combinations(names, k))
                        for part in (left, names-left)), "palette split failure")
    for m in range(2, 6):
        # Many jobs have the same two singleton names and different retained pairs.
        # m-1 pairs each occurs m times. Place one occurrence at two common singletons.
        edges = []
        for i in range(m-1):
            for j in range(m):
                a = 2*m+2*(m*i+j)
                edges.append((2*i, 2*i+1, -2, -1) if j == 0 else (2*i, 2*i+1, a, a+1))
        blocks = project(edges, m)
        witness = [row for row in blocks if (-1,) in row and (-2,) in row]
        require(len(witness) == m-1 and all(len(row) == 3 for row in witness), "omission witness")
        require(degrees(edges, 3) == (m, m, 1), "omission profile")
    return cases


def petersen_check():
    check_ranks(P, 2)
    profile(P, (3, 1))
    require(len(PM) == 6 and Counter(k for ix in PM for k in ix) ==
            Counter({k: 2 for k in range(15)}), "six perfect matchings")
    require(Counter(sum(i >= 10 for i in ix) for ix in PM) == {5: 1, 1: 5}, "spokes")
    for ix in PM:
        rest = {frozenset(P[j]) for j in range(15) if j not in ix}
        if min(ix) == 10:
            cycles = [[0, 1, 2, 3, 4], [5, 7, 9, 6, 8]]
        else:
            offset = max(ix) - 10
            cycles = [[5*(j//5)+(j+offset) % 5 for j in path]
                      for path in ((0, 1, 6, 9, 4), (5, 7, 2, 3, 8))]
        require(rest == {frozenset((path[k], path[(k+1) % 5]))
                         for path in cycles for k in range(5)}, "complement")
    require(all(len(set(a+b+c)) < 15 for a, b, c in product(PM, repeat=3)), "Petersen parity")
    schedule(P, FOUR, [range(4)]*15)
    check_cover(P, [(ix, F(1, 2)) for ix in PM], 3)
    for d in range(3, 11):
        edges = P + P[10:]*(d-3)
        profile(edges, (d, d-2))
        law = [(ix, F(1, 2)) for ix in PM if min(ix) < 10]
        law += [(tuple(range(10, 15)), F(1, 2))]
        law += [(tuple(range(j, j+5)), 1) for j in range(15, len(edges), 5)]
        check_cover(edges, law, d)
        coloring = FOUR + [k for k in range(4, d+1) for _ in range(5)]
        for t in range(1, min(d, 5)+1):
            ext = pad(edges + [(10, 11, 12)]*t)
            profile(ext, (d, max(t, d-2), t, 1))
            schedule(ext, coloring + list(range(t)), [range(d+1)]*len(ext))
            full = [(ix+(len(edges)+i//2,) if i < 2*t else ix, F(1, 2))
                    for i, ix in enumerate([ix for ix, w in law for _ in range(int(2*w))])]
            check_cover(ext, full, d)
    reject("three-color Petersen attempt", "color conflict", schedule, P,
           [k % 3 for k in FOUR], [range(3)]*15)
    reject("uniform law missing a perfect matching", "coverage", check_cover,
           P, [(ix, F(3, 5)) for ix in PM[:-1]], 3)


def exactly(rows):
    require(all(sum(row) == 1 for row in rows), "one-hot equation")


def test_bits(y, x, z, diff, both):
    a, b, c, d = y
    return [(a, b, c, d), (c, d, 1-x), (b, d, 1-z),
            (b, c, 1-diff), (d, 1-both)]


def boolean_tests():
    for bits in product(range(2), repeat=8):
        y = bits[:4]
        a, b, c, d = bits[4:]
        good = all(sum(row) == 1 for row in test_bits(y, a, b, c, d))
        require(good == (sum(y) == 1 and y[a*2+b] == 1 and c == a ^ b and d == a*b),
                "row logic")
    for trans in range(4):
        freq = Counter(i ^ j ^ trans for i, j in product(range(3), repeat=2))
        require(sorted(freq.values()) == [2, 2, 2, 3] and min(freq[3], 9-freq[3]) >= 2,
                "translated intersection")
    for q in (1, 2, 3):
        n = 1 << q
        chars = [[1-2*(pc(a & s) % 2) for a in range(n)] for s in range(n)]
        for fbits in range(1 << n):
            f = [(fbits >> a) & 1 for a in range(n)]
            bad = xor = 0
            for a, b in product(range(n), repeat=2):
                wrong = f[a ^ b] != f[a] ^ f[b]
                xor += wrong
                bad += wrong or f[a & b] != f[a]*f[b]
            hats = [sum((1-2*z)*v for z, v in zip(f, row)) for row in chars]
            require(sum(x*x for x in hats) == n*n, "Parseval")
            require(sum(x**3 for x in hats) == n*(n*n-2*xor), "cubic identity")
            s = hats.index(max(hats))
            g = [(1-v)//2 for v in chars[s]]
            require(sum(x != y for x, y in zip(f, g))*n <= xor, "parity distance")
            require(sum(f[a & b] != g[a]*g[b] for a, b in product(range(n), repeat=2))
                    <= 3*bad, "product error")
            if 24*bad < n*n:
                require(pc(s) <= 1 and sum(f[a & b] != g[a & b]
                        for a, b in product(range(n), repeat=2)) <= 3*bad, "coordinate")
    # Positive-error regression at q = 7: flip first-coordinate parity only on the full set.
    n7 = 1 << 7
    full7 = n7 - 1
    f7 = [(a & 1) ^ int(a == full7) for a in range(n7)]
    xor7 = bad7 = 0
    for a, b in product(range(n7), repeat=2):
        wrong = f7[a ^ b] != (f7[a] ^ f7[b])
        xor7 += wrong
        bad7 += wrong or (f7[a & b] != f7[a]*f7[b])
    require(xor7 == 378 and bad7 == 378 and 24*bad7 < n7*n7, "positive-error rate")
    hats7 = [sum((1-2*f7[a])*(1-2*(pc(a & s) % 2)) for a in range(n7)) for s in range(n7)]
    s7 = hats7.index(max(hats7))
    require(s7 == 1 and pc(s7) == 1, "positive-error coordinate")
    g7 = [a & 1 for a in range(n7)]
    require(sum(f7[a] != g7[a] for a in range(n7)) == 1, "positive-error uniform")
    inter7 = sum(f7[a & b] != g7[a & b] for a, b in product(range(n7), repeat=2))
    require(inter7 == 1 and inter7 <= 3*bad7, "positive-error intersection")
    for name, y, bits in [
        ("zero cell row", (0, 0, 0, 0), (0, 0, 0, 0)),
        ("two selected cells", (1, 0, 1, 0), (1, 0, 1, 0)),
        ("incorrect left cell", (0, 1, 0, 0), (1, 1, 1, 0)),
        ("incorrect right cell", (0, 0, 1, 0), (1, 1, 1, 0)),
        ("false parity report", (0, 0, 0, 1), (1, 1, 1, 1)),
        ("false intersection report", (0, 1, 0, 0), (0, 1, 1, 1))]:
        reject(name, "one-hot equation", exactly, test_bits(y, *bits))


def shifts_ok(lam):
    require(len(lam) == 10 and all(0 <= x < 4 for x in lam), "residue")
    require(all(lam[i] != lam[j] for i, j in P), "adjacent shifts")


def intersection(a, b, i):
    require(a & b == 1 << i, "wrong mode")


def zero(w):
    return sum(1 << i for i, r in enumerate(w) if r == 0)


def geometry(q, lam):
    shifts_ok(lam)
    used = set()
    pairs = set()
    for i in range(q):
        for z in product(range(4), repeat=q-1):
            ends = []
            for r in range(10):
                w = tuple(0 if j == i else (z[j-(j > i)] + lam[r]) % 4 for j in range(q))
                require((r, w, i) not in used, "copy overlap")
                used.add((r, w, i))
                ends.append((r, w))
            for k, (r, a) in enumerate(P):
                left, right = ends[r], ends[a]
                intersection(zero(left[1]), zero(right[1]), i)
                pair = frozenset((left, right))
                require(pair not in pairs, "repeated light edge")
                pairs.add(pair)
                yield left, right, k, i
    require(len(used) == 10*q*4**(q-1), "endpoint total")
    for w in product(range(4), repeat=q):
        for i in range(q):
            for r in range(10):
                require(((r, w, i) in used) == (w[i] == 0), "shift inversion")


def choose_lam():
    lam = []
    for i in range(10):
        seen = {lam[v] for e in P if i in e for v in e if v < i}
        lam.append(min(set(range(4))-seen))
    return lam


def expansion(n, a, shifts, length):
    require(n >= 1 and gcd(n, a) == 1, "not bijections")
    require(len(shifts) == 16, "arc count")
    dp = [1] + [0]*(n-1)
    for k in range(length):
        nxt = [0]*n
        for x, val in enumerate(dp):
            if val:
                for j in shifts:
                    nxt[(a*x+j) % n] += val
        dp = nxt
        require(sum(dp) == 16**(k+1), "walk count")
    require(n*min(dp) >= 2*length*16**(length-1), "escape bound")
    return min(dp), max(dp)


def port_certificates():
    lam = choose_lam()
    for q in range(1, 6):
        require(sum(1 for _ in geometry(q, lam)) == 15*q*4**(q-1), "light count")
    walk_min, walk_max = expansion(20240, 17, range(16), 5)
    require((walk_min, walk_max) == (47, 58), "large escape witness")
    for n in range(1, 9):
        for U in subsets(range(n)):
            if 0 < 2*len(U) <= n:
                require(sum((17*x+j) % n not in U for x in U for j in range(16)) >= len(U),
                        "small escape")
    dp = Counter({(v, v, 0, True): 1 for v in (0, 1)})
    for _ in range(33):
        nd = Counter()
        for (start, prev, holes, alt), count in dp.items():
            for v in range(2-prev):
                nd[start, v, holes+1-prev-v, alt and v != prev] += count
        dp = nd
    circ = Counter()
    for (start, prev, h, alt), count in dp.items():
        if start + prev <= 1:
            circ[h+1-start-prev, alt and start != prev] += count
    require(circ[0, True] == 2 and circ[0, False] == 0, "alternation")
    for x, y, p in product(range(2), repeat=3):
        if x+p <= 1 and y+p <= 1:
            require((x != y) <= (1-x-p)+(1-y-p), "controller defect")
    reject("two equal adjacent shifts", "adjacent shifts", shifts_ok, [0]*10)
    reject("illegal shift modulus", "residue", shifts_ok, [4]+lam[1:])
    reject("wrong light coordinate", "wrong mode", intersection, 3, 1, 1)
    reject("second common coordinate", "wrong mode", intersection, 3, 3, 0)
    reject("nonpermutation controller", "not bijections", expansion, 16, 2, range(16), 2)
    reject("insufficient wiring count", "arc count", expansion, 2, 1, range(15), 1)
    reject("trapped minority set", "escape bound", expansion, 8, 1, [0]*16, 3)
    reject("too short a walk certificate", "escape bound", expansion, 20240, 17, range(16), 3)
    return walk_min, walk_max


def incidence_masks(m, f, o, d, k):
    require(m >= 1 and f >= 0 and pc(f) == 2*m and f <= ones(2*d), "half mask")
    require(o >= 0 and pc(o) == m and o <= ones(k), "integral mask")


def validate_masks(data, n, d, k):
    cover = Counter()
    ordinary = Counter()
    load = Counter()
    for edge, m, f, o in data:
        incidence_masks(m, f, o, d, k)
        for x in edge:
            require((cover[x] & f) == 0, "fractional overlap")
            require((ordinary[x] & o) == 0, "integral overlap")
            load[x] += m
            cover[x] |= f
            ordinary[x] |= o
    require(all(load[j] == d and cover[j] == ones(2*d) for j in range(n)), "tight points")
    require(max(load.values()) == d, "maximum degree")
    return cover, ordinary


def base_instance():
    q = 2
    words = list(product(range(4), repeat=q))
    ports = defaultdict(list)
    eqs = []
    assignments = {}
    end = {}
    n = 1265*len(words)
    nextp = 0
    for num, w in enumerate(words):
        cells = [sum(1 << i for i, a in enumerate(w) if a == v) for v in (1, 2, 3, 0)]
        y = [("Y", num, j) for j in range(4)]
        assignments.update(zip(y, cells))
        _, b0, a0, inter = cells
        a, b = a0 | inter, b0 | inter
        for z in (a, b, inter, a ^ b):
            assignments["X", z] = z
        rows = [y, [y[2], y[3], ("X", a)], [y[1], y[3], ("X", b)],
                [y[1], y[2], ("X", a ^ b)], [y[3], ("X", inter)]]
        for row in rows:
            eqs.append((num, row))
            masks = []
            for z in row:
                plus = z[0] == "Y"
                ports[z].append((nextp, plus))
                masks.append(assignments[z] if plus else 3 ^ assignments[z])
            exactly([[(x >> i) & 1 for x in masks] for i in range(q)])
            nextp += 1
        for r in range(10):
            end[r, w] = nextp
            ports["X", inter].append((nextp, False))
            nextp += 1
    require(nextp == 240 and sum(map(len, ports.values())) == 400, "occurrences")
    frequencies = sorted(set(map(len, ports.values())))
    require(frequencies == [1, 3, 4, 23, 45, 111], "port multiplicities")
    require(sorted(len(row) for z, row in ports.items() if z[0] == "Y") ==
            sorted([1, 3, 3, 4]*16), "cell counts")
    require(all(len(ports["X", a]) == 12+11*3**(2-pc(a)) for a in range(4)), "subset counts")
    for size in frequencies:
        expansion(size, 17, range(16), 2)
    data = []
    cycs = defaultdict(list)
    private = n
    locations = []
    for z, occurrences in ports.items():
        count = len(occurrences)
        base = nextp
        nextp += 50*count
        for j, (where, plus) in enumerate(occurrences):
            off = base+50*j
            cycle = []
            for i in range(34):
                pos = i % 2 == 0
                s = i//2
                if s:
                    jj = j if pos else ((j-s+1)*pow(17, -1, count)) % count
                    last = base+50*jj+33+s
                elif pos == plus:
                    last = where
                else:
                    last = private
                    private += 1
                edge = (off+(i-1) % 34, off+i, last)
                a = assignments[z] ^ (0 if pos else 3)
                f = sum(63 << (6*v) for v in range(q) if (a >> v) & 1)
                o = sum(7 << (3*v) for v in range(q) if (a >> v) & 1)
                cycle.append(len(data) if a else -1)
                if a:
                    data.append((edge, 3*pc(a), f, o))
            cycs[z].append(cycle)
            locations.append((where, z, plus, cycle[int(not plus)]))
    require(nextp == n, "designated count")
    lights = {}
    for u, v, k, i in geometry(q, choose_lam()):
        f = sum(1 << (6*i+j) for j, ix in enumerate(PM) if k in ix)
        o = 1 << ((3*i+FOUR[k]) if FOUR[k] < 3 else 6+i)
        lights[len(data)] = i
        data.append(((end[u], end[v], private), 1, f, o))
        private += 1
    require(len(locations) == 400, "port count")
    require((len(data), sum(e[1] for e in data), n) == (9572, 40920, 20240), "base sizes")
    check_ranks([x[0] for x in data], 3)
    cover, ordinary = validate_masks(data, n, 6, 8)
    require(max(m for _, m, _, _ in data) == 6, "base triple maximum")
    # Expand each actual label once, keeping its own private vertex.
    lifted = []
    for e, m, f, o in data:
        fb = [j for j in range(12) if (f >> j) & 1]
        ob = [j for j in range(8) if (o >> j) & 1]
        for j in range(m):
            lifted.append((e+(private,), 1, (1 << fb[2*j]) | (1 << fb[2*j+1]), 1 << ob[j]))
            private += 1
    check_ranks([e for e, _, _, _ in lifted], 4)
    validate_masks(lifted, n, 6, 8)
    del lifted

    def decode(chosen):
        used = [v for j in chosen for v in data[j][0]]
        require(len(set(used)) == len(used), "decoder matching")
        h = n - sum(v < n for v in used)
        values = {}
        for z, cycles in cycs.items():
            raw = []
            for cycle in cycles:
                bits = [int(i in chosen) for i in cycle]
                sound = all(bits[i-1]+bits[i] == 1 for i in range(34))
                raw.append(bits[0] if sound else 0)
            values[z] = int(2*sum(raw) > len(raw))
        errors = sum((j in chosen) != (values[z] == plus) for _, z, plus, j in locations)
        require(errors <= 33*h, "wire decoding")
        fail = {w for w, row in eqs if sum(values[z] ^ (z[0] == "X") for z in row) != 1}
        require(len(fail) <= 34*h, "failed words")
        modes = Counter(lights[j] for j in chosen if j in lights)
        if not fail:
            good = [i for i in range(2) if all(values["X", a] == ((a >> i) & 1) for a in range(4))]
            require(good or not any(values["X", a] for a in range(4)), "coordinate extraction")
            mode = good[0] if good else 0
        else:
            mode = 0
        require(sum(modes.values())-modes[mode] <= 4080*h, "light leakage")
        return h

    decodings = 0
    for j in range(12):
        chosen = {i for i, entry in enumerate(data) if (entry[2] >> j) & 1}
        require(decode(chosen) == 0, "exact decode")
        decodings += 1
        for k in (min(chosen), max(chosen)):
            require(decode(chosen-{k}) > 0, "one removed")
            decodings += 1
    for order in (range(len(data)), reversed(range(len(data)))):
        taken = set()
        chosen = set()
        for k in order:
            if taken.isdisjoint(data[k][0]):
                chosen.add(k)
                taken.update(data[k][0])
        decode(chosen)
        decodings += 1
    require(decodings == 38, "decoding count")
    reject("underweight half cover", "half mask", incidence_masks, 2, 7, 3, 6, 8)
    reject("missing ordinary copy", "integral mask", incidence_masks, 2, 15, 1, 6, 8)
    reject("collision among exact columns", "fractional overlap", validate_masks,
           [((0, 1, 2), 1, 3, 1), ((2, 3, 4), 1, 3, 2)], 0, 2, 2)
    reject("integral columns collide", "integral overlap", validate_masks,
           [((0, 1, 2), 1, 3, 1), ((2, 3, 4), 1, 12, 1)], 0, 2, 2)
    reject("non-tight designated site", "tight points", validate_masks,
           [((0, 1, 2), 1, 3, 1)], 1, 2, 2)
    return n, sum(e[1] for e in data), 12, decodings, cover, ordinary


def link(seen, u, v):
    require(u//3 != v//3, "same controller node")
    require(not seen[u] and not seen[v], "repeated incidence")
    seen[u] = seen[v] = 1


def pair_test(x, p):
    require(x+p <= 1, "blocker collision")


def parameter_check(d, t, m):
    require(6 <= t <= d, "parameter range")
    require(m % 3 == 0 and m <= t <= m+2, "wrong truncation")
    require(4*(m//3) >= t, "ratio rounding")


def controller():
    n, base_jobs, base_cols, base_dec, cover, ordinary = base_instance()
    # New incidence points are indexed from zero in a separate namespace.
    seen = bytearray(99*n)
    counts = Counter()
    d, t, m = 9, 8, 6
    b = d-m
    node_f, node_o = ones(2*m), ones(m)
    block_f, block_o = ones(2*b) << (2*m), ones(b) << 8
    incidence_masks(m, node_f, node_o, d, 11)
    incidence_masks(b, block_f, block_o, d, 11)
    incidence_masks(t, ones(2*t), ones(t), d, 11)
    require(node_f ^ block_f == ones(2*d) and node_o & block_o == 0, "internal masks")
    for j in range(n):
        z = 99*j
        for i in range(33):
            link(seen, z+3*i+1, z+3*((i+1) % 33))
        for a in range(16):
            k = (17*j+a) % n
            link(seen, z+3*(2*a+1)+2, 99*k+3*(2*a+2)+2)
        require(not seen[z+2], "terminal reused")
        seen[z+2] = 1
        require(cover[j] ^ block_f == ones(2*d) and ordinary[j] & block_o == 0,
                "terminal masks")
        counts[3] += 33
        counts[2] += 50
    require(all(seen) and counts == {3: 667920, 2: 1012000}, "incidence coverage")
    jobs = counts[3]*m + counts[2]*b + 40920+t
    require(jobs == 7084448 and (max(t, b), max(t, m), 1) == (8, 8, 1), "full family")
    for d in range(6, 82):
        for t in range(6, d+1):
            m = 3*(t//3)
            parameter_check(d, t, m)
            b = d-m
            require(ones(2*m) ^ (ones(2*b) << (2*m)) == ones(2*d), "load partition")
            require(max(t, b) == max(m, b, t) and max(t, m) == t, "exact extrema")
            for slack in (0, 1, d):
                require(d+slack-b == m+slack, "omission count")
    for length in (3, 4, 5, 6):
        # Small cycles of controller sites with all feasible blocker bits and terminal bits.
        for bits in product(range(2), repeat=length):
            for p in product(*[range(2-max(bits[i-1], bits[i])) for i in range(length)]):
                holes = sum(2-2*p[i]-bits[i-1]-bits[i] for i in range(length))
                require(holes >= sum(bits[i-1] != bits[i] for i in range(length)),
                        "disagreement charge")
                if not holes:
                    require(len(set(bits)) == 1, "controller propagation")
                for terminal in range(2-bits[0]):
                    require((terminal != 1-bits[0]) == (1-bits[0]-terminal), "terminal charge")
    reject("terminal blocker sharing node", "blocker collision", pair_test, 1, 1)
    reject("controller loop with same triple", "same controller node", link, bytearray(6), 0, 1)
    reject("controller incidence spent twice", "repeated incidence", link, bytearray([1]*6), 0, 4)
    reject("threshold larger than degree", "parameter range", parameter_check, 8, 9, 9)
    reject("rounding to next mode", "wrong truncation", parameter_check, 10, 8, 9)
    reject("drop a whole feasible mode", "wrong truncation", parameter_check, 10, 9, 6)
    return (n, base_jobs, base_cols, base_dec), (counts[3], counts[2], jobs)


def partition_check(e, blocks):
    require(all(1 <= len(x) <= 2 for x in blocks), "large block")
    require(disjoint(blocks), "overlap of blocks")
    require(set().union(*blocks) == set(e), "incomplete partition")


def project(edges, cutoff, reverse=False):
    rem = list(map(set, edges))
    blocks = [[] for e in edges]
    for x in sorted({tuple(sorted(p)) for e in edges for p in combinations(e, 2)},
                    reverse=reverse):
        jobs = [i for i, e in enumerate(rem) if e.issuperset(x)]
        if len(jobs) >= cutoff:
            for i in jobs:
                blocks[i].append(x)
                rem[i].difference_update(x)
    for i, e in enumerate(rem):
        blocks[i].extend((x,) for x in sorted(e))
        partition_check(edges[i], blocks[i])
    t = degrees(edges, 3)[2]
    count = Counter(tuple(sorted(a)) for row in blocks for a in subsets(row))
    for names, value in count.items():
        if len(names) == 1 and len(names[0]) == 2:
            require(value >= cutoff, "small pair")
        if len(names) == 2 and all(len(x) == 1 for x in names):
            require(value < cutoff, "large singleton joint")
        if sum(map(len, names)) >= 3:
            require(value <= t, "coincidence count")
    return blocks


def state_law(law, wanted):
    require(all(disjoint(state) for state, weight in law if weight > 0), "state conflict")
    require(sum(weight for state, weight in law) == 1 and
            all(weight >= 0 for state, weight in law), "not a probability")
    for x, val in wanted.items():
        require(sum(w for state, w in law if x in state) == val, "marginal")


def projection_checks():
    # Complete bipartite incidence on pairs, with a separate heavy pair and a light job.
    edges = [(2*i, 2*i+1, 8+2*j, 9+2*j) for i, j in product(range(4), repeat=2)]
    edges += [(16, 17, 18+2*i, 19+2*i) for i in range(4)] + [(26, 27, 28, 29)]
    colors = [(i+j) % 4 for i, j in product(range(4), repeat=2)] + list(range(4)) + [0]
    lists = [{c, (c+1) % 4, 7+2*i, 8+2*i} for i, c in enumerate(colors)]
    schedule(edges, colors, lists)
    profile(edges, (4, 4, 1, 1))
    for rev in (True, False):
        blocks = project(edges, 3, rev)
        require(Counter(tuple(map(len, row)) for row in blocks) ==
                {(2, 2): 16, (2, 1, 1): 4, (1, 1, 1, 1): 1}, "three shapes")
        # Four matching columns and an empty column. Put all singleton names in
        # that empty column to realize the extra marginal simultaneously.
        law = [([x for row, c in zip(blocks, colors) if c == k for x in row], F(1, 5))
               for k in range(4)]
        count = Counter(x for row in blocks for x in row)
        law.append(([x for x in count if len(x) == 1], F(1, 5)))
        state_law(law, {x: F(value+(len(x) == 1), 5) for x, value in count.items()})
    for case in [[(0, 1, 2, 3)]*5, list(combinations(range(6), 4)),
                 [(0, 1, 2, i) for i in range(3, 10)] + [(1, 2, 3, 4)]]:
        for cut, rev in product(range(1, 9), range(2)):
            project(case, cut, rev)
    reject("retain intersecting heavy pairs", "overlap of blocks", partition_check,
           range(4), [(0, 1), (1, 2), (3,)])
    reject("pair projection loses singleton", "incomplete partition", partition_check,
           range(4), [(0, 1), (2,)])
    reject("triple in projected matching", "large block", partition_check,
           range(4), [(0, 1, 2), (3,)])
    reject("flag on occupied vertex", "state conflict", state_law, [([(0,), (0, 1)], 1)], {})
    reject("negative empty probability", "not a probability", state_law,
           [([], -1), ([(0,)], 2)], {})
    reject("overstated vacancy law", "marginal", state_law, [([], 1)], {(0,): F(1, 4)})


def mix_bound(value, L):
    require(F(L-1, 2*L) <= value <= F(1, 2), "cut marginal")


def mix_checks():
    outcomes = 0
    for n in range(1, 10):
        for cyclic in (False, True):
            if cyclic and (n < 4 or n % 2):
                continue
            names = [(i, (i+1) % n if cyclic else i+1) for i in range(n)]
            if not cyclic and n > 1:
                names[0], names[-1] = (1,), (n-1,)
                if n == 2:
                    names[-1] = (1, 2)
            common = (100, 101)
            for shore in (0, 1):
                require(disjoint(names[shore::2] + [common]), "input matching")
            for L in range(2, 6):
                intervals = [list(range(j*L, (j+1)*L)) for j in range(n//L)]
                if intervals:
                    intervals[-1].extend(range(len(intervals)*L, n))
                require(all(L <= len(t) < 2*L for t in intervals), "interval sizes")
                law = []
                ways = 1
                for row in intervals:
                    ways *= len(row)
                for cuts in product(*intervals):
                    groups = []
                    for j in range(n):
                        if j in cuts:
                            continue
                        if j == 0 or j-1 in cuts:
                            groups.append([])
                        groups[-1].append(j)
                    if cyclic and 0 not in cuts and n-1 not in cuts and len(groups) > 1:
                        groups[0].extend(groups.pop())
                    cut_set = set(cuts)
                    surviving = sorted(set(range(n)) - cut_set)
                    adj = {j: [] for j in surviving}
                    for j in surviving:
                        if j + 1 < n and (j + 1) in adj:
                            adj[j].append(j + 1)
                            adj[j + 1].append(j)
                    if cyclic and 0 in adj and (n - 1) in adj:
                        adj[0].append(n - 1)
                        adj[n - 1].append(0)
                    comps = []
                    seen_v = set()
                    for start in surviving:
                        if start in seen_v:
                            continue
                        stack = [start]
                        comp = set()
                        while stack:
                            u = stack.pop()
                            if u in seen_v:
                                continue
                            seen_v.add(u)
                            comp.add(u)
                            stack.extend(adj[u])
                        comps.append(comp)
                    require(len(comps) == len(groups) and
                            {frozenset(c) for c in comps} == {frozenset(g) for g in groups},
                            "segment components")
                    for bits in product(range(2), repeat=len(groups)):
                        kept_idx = [j for bit, seg in zip(bits, groups) for j in seg if j % 2 == bit]
                        kept_set = set(kept_idx)
                        require(kept_set.isdisjoint(cut_set), "cut survived")
                        for bit, seg in zip(bits, groups):
                            require(all((j in kept_set) == (j % 2 == bit) for j in seg),
                                    "segment shore")
                        kept = [names[j] for j in kept_idx]
                        law.append((kept+[common], F(1, ways*(1 << len(groups)))))
                        outcomes += 1
                state_law(law, {common: 1})
                for j, x in enumerate(names):
                    prob = sum(w for state, w in law if x in state)
                    mix_bound(prob, L)
                    expect = next((F(len(row)-1, 2*len(row)) for row in intervals if j in row), F(1, 2))
                    require(prob == expect, "segment mean")
    reject("short terminal interval kept separate", "cut marginal", mix_bound, F(1, 4), 3)
    reject("invented extra selection probability", "cut marginal", mix_bound, F(2, 3), 2)
    return outcomes


def option_weight(prob, numer, omitted):
    w = F(1, 17)
    for i, p in enumerate(prob):
        w *= F(1 if i in omitted else numer[i], p)
    return w


def no_shared(active, sources):
    require(disjoint(sources[i] for i in active), "common input")


def reserve_weight(need, got, h):
    if need != got:
        return 0
    return F(1, h**len(need))


def independent_products():
    tested = 0
    h = F(1, 5)
    for shape in ((2, 2), (2, 1, 1), (1, 1, 1, 1)):
        n = len(shape)
        prob = [F(1, 3+i) for i in range(n)]
        parts = []
        for j, length in enumerate(shape):
            start = sum(shape[:j])
            parts.append(tuple(range(start, start+length)))
        partition_check(range(4), parts)
        for sources in product(range(2), repeat=n):
            counts = Counter(sources)
            active = {j for j in range(n) if counts[sources[j]] == 1}
            no_shared(active, [(u,) for u in sources])
            old = [F(1, 2)]*n
            for I in subsets(range(n)):
                before = option_weight(prob, old, I)
                total = 0
                for bits in product(range(2), repeat=2):
                    new = [bits[sources[j]] if j in active else old[j] for j in range(n)]
                    w = option_weight(prob, new, I)
                    require(option_weight(prob, new, ()) <= w <= 16*before, "product bound")
                    total += w
                    tested += 1
                require(total == 4*before, "conditional product mean")
        for frozen in subsets(range(n)):
            need = {v for j in frozen for v in parts[j]}
            active = [parts[j] for j in range(n) if j not in frozen]
            mean = upper = 0
            for got in map(set, subsets(range(4))):
                mass = h**len(got)*(1-h)**(4-len(got))
                w = reserve_weight(need, got, h)
                mean += mass*w
                if need <= got:
                    upper += F(mass, h**len(need))
                if w:
                    partition_check(range(4), active + [(v,) for v in sorted(got)])
            require(mean == (1-h)**(4-len(need)) and upper == 1, "designation law")
    require(sum(z*(1-z) for z in (0, 1)) == 0 and F(1, 2)**2 > 0, "opposed bits")
    reject("unfrozen correlated factors", "common input", no_shared, [0, 1], [(1, 2), (2,)])
    reject("designated vertex spent as active", "overlap of blocks", partition_check,
           range(4), [(0, 1), (2,), (3,), (1,)])
    return tested


def loads_ok(options):
    load = Counter()
    for edge, w in options:
        for x in edge:
            load[x] += w
    require(all(t <= 1 for t in load.values()), "overloaded slot")


def option_rules(jobs, real, color):
    used = set()
    for edge, w in real:
        require(len(set(edge)) == len(edge) and 2 <= len(edge) <= 5, "option rank")
        require(len(jobs.intersection(edge)) == 1, "job count")
        require(w > 0, "nonpositive weight")
        e = next(iter(jobs.intersection(edge)))
        cols = {color[x] for x in edge if x != e}
        require(len(cols) == 1, "mixed color")
        key = (e, next(iter(cols)))
        require(key not in used, "same job and color")
        used.add(key)


def mark_experiment(jobs, real, color):
    option_rules(jobs, real, color)
    loads_ok(real)
    d = Counter()
    joint = Counter()
    for edge, w in real:
        for x in edge:
            d[x] += w
            for y in edge:
                if y != x:
                    joint[x, y] += w
    slots = set(d)-jobs
    lam = max(joint.values())
    weight = max(w for g, w in real)
    sets = real + [((x,), 1-d[x]) for x in sorted(d) if d[x] < 1]
    theta = F(1, 32)
    u = 1-theta
    rates = [theta*w for g, w in sets]
    adj = [sum(1 << j for j, (a, _) in enumerate(sets) if j != i and set(a).intersection(g))
           for i, (g, _) in enumerate(sets)]
    count = 1 << len(sets)
    retained = [{i for i in range(len(sets)) if (z >> i) & 1 and not z & adj[i]}
                for z in range(count)]
    laws = []
    slotcost = {(x, v): 2*joint[x, v] for x in slots for v in d}
    costs = {}
    for e in jobs:
        b = {x: sum(w*u**(1-len(g)) for g, w in real if e in g and x in g) for x in slots}
        require(sum(b.values()) <= 8, "job total sensitivity")
        for c in set(color.values()):
            require(sum(b[x] for x in slots if color[x] == c) <= 8*weight, "color sensitivity")
        costs[e] = {v: b.get(v, 0)+sum(b[x]*slotcost[x, v] for x in slots) for v in d}
        require(max(costs[e].values()) <= 18*weight and sum(costs[e].values()) <= 72,
                "correction sensitivity")
    nr_clip = 0
    for z, chosen in enumerate(retained):
        check_matching([x[0] for x in sets], tuple(chosen))
        mass = F(1)
        for i, p in enumerate(rates):
            mass *= p if (z >> i) & 1 else 1-p
        live = set(d)-{v for i in chosen for v in sets[i][0]}
        Y = Counter()
        L = Counter()
        for edge, w in real:
            for x in edge:
                if set(edge)-{x} <= live:
                    Y[x] += w*u**(1-len(edge))
        weights = []
        for edge, w in real:
            job = next(iter(jobs.intersection(edge)))
            if set(edge)-{job} <= live:
                wp = w*u**(1-len(edge))
                for x in edge:
                    if x != job:
                        wp *= F(1, max(1, Y[x]))
                L[job] += wp
                if job in live:
                    weights.append((edge, wp))
        clipped = [(g, F(w, max(1, L[next(iter(jobs.intersection(g)))]))) for g, w in weights]
        loads_ok(clipped)
        for e in jobs & live:
            require(sum(w for g, w in clipped if e in g) == min(1, L[e]), "job cap")
        if any(Y[x] > 1 for x in slots):
            nr_clip += 1
        laws.append((mass, live, Y, L))
    require(sum(row[0] for row in laws) == 1 and nr_clip, "mark law")
    for i, p in enumerate(rates):
        prob = sum(row[0] for row, ix in zip(laws, retained) if i in ix)
        expected = p
        for j, q in enumerate(rates):
            if (adj[i] >> j) & 1:
                expected *= 1-q
        require(prob == expected and (1-5*theta)*p <= prob <= p, "isolated mark")
    for v in d:
        prob = sum(mass for mass, live, _, _ in laws if v not in live)
        require(theta-5*theta**2 <= prob <= theta, "hit probability")
        bias = abs(sum(p*y[v] for p, _, y, _ in laws)-d[v])
        require(bias <= 2*(26*theta**2+6*theta*lam), "survival bias")
    for a, b in combinations(d, 2):
        require(sum(p for p, r, _, _ in laws if a not in r and b not in r)
                <= theta*lam+theta**2, "joint hits")
    for z, ix in enumerate(retained):
        freq = Counter()
        for i, p in enumerate(rates):
            zz = z ^ (1 << i)
            diff = {v for j in ix ^ retained[zz] for v in sets[j][0]}
            require(len(diff) <= 30, "change set")
            for v in diff:
                freq[v] += (1-p) if (z >> i) & 1 else p
            delta = laws[z][1] ^ laws[zz][1]
            require(delta <= diff, "survival support")
            for e in jobs:
                require(abs(laws[z][3][e] - laws[zz][3][e]) <= sum(costs[e][v] for v in delta),
                        "Lipschitz divisor")
        require(max(freq.values(), default=0) <= 10, "reverse resampling")
    return count, nr_clip


def mark_checks():
    opts = [((0, 3, 4), F(1, 2)), ((0, 5), F(1, 2)),
            ((1, 3), F(1, 2)), ((1, 6), F(1, 4)),
            ((2, 4), F(1, 2)), ((2, 5, 6), F(1, 2))]
    colors = {3: 0, 4: 0, 5: 1, 6: 1, 7: 0, 8: 0}
    jobs = {0, 1, 2}
    a, b = mark_experiment(jobs, opts, colors)
    c, d = mark_experiment(jobs, [((0, 3, 4, 7, 8), F(1, 2))]+opts[1:], colors)
    for name, reason, edge, w in [
            ("rank six option", "option rank", (0, 3, 4, 5, 6, 7), 1),
            ("two jobs in one option", "job count", (0, 1, 3), 1),
            ("missing job in option", "job count", (3, 4), 1),
            ("zero weight after pruning", "nonpositive weight", (0, 3), 0),
            ("mixed color slots", "mixed color", (0, 3, 5), 1),
            ("two options at a job-color", "same job and color", (0, 4), F(1, 4))]:
        reject(name, reason, option_rules, jobs, opts+[(edge, w)], colors)
    reject("clipping omitted at shared slot", "overloaded slot", loads_ok,
           [((0, 3), F(16, 31)), ((1, 3), F(16, 31))])
    return a+c, b+d


def lower_constants(port_errors=33, shift_errors=34, decoder=4080,
                    denom=278112297607, small=247737603):
    require(2*144 < 2**14 and 3*3*16 == 144, "union ratio")
    require(port_errors >= 1+2*16, "port error budget")
    require(shift_errors >= 1+port_errors, "word error budget")
    require(F(9, 16)*F(2, 9) == F(1, 8) == F(3, 24), "linearity cutoff")
    require(10*3*shift_errors+port_errors == 1053, "marked endpoints")
    require(decoder >= max(1053, 5*24*shift_errors), "large error branch")
    sites = (34+16)*(4+3+3+3+2+10)+5+10
    require(sites == 1265, "hole ledger")
    require(small >= 3*(1+16*decoder*sites), "direct denominator")
    new = 2*(33+16)+1
    cost = 1+new*34
    total = decoder*cost + 34*new
    require((new, cost, total) == (99, 3367, 13740726), "controller ledger")
    require(denom >= cost+16*sites*total, "synchronized denominator")
    require(4*denom == 1112449190428, "rounding constant")
    for q in range(2, 130):
        for t in range(3*q, 3*q+3):
            require(4*q >= t and 3*q <= t, "mode rounding")
        for x in (F(0), F(q, denom), F(q, denom+1), F(q, 82579201), F(q)):
            a = 3*q+cost*x
            require((F(q)-F(a, 4))*F(1, 4)-total*sites*x == F(q-denom*x, 16),
                    "palette inequality")
            require((q-F(3*q+x, 4))*F(1, 4)-decoder*sites*x == F(3*q-small*x, 48),
                    "direct inequality")


def lower_checks():
    lower_constants()
    reject("omit defective cycle cost", "port error budget", lower_constants, 32)
    reject("omit the uncovered equation", "word error budget", lower_constants, 33, 33)
    reject("bad-word branch short by one", "large error branch", lower_constants, 33, 34, 4079)
    reject("direct denominator short by one", "direct denominator", lower_constants,
           33, 34, 4080, 278112297607, 247737602)
    reject("synchronized denominator short by one", "synchronized denominator", lower_constants,
           33, 34, 4080, 278112297606)


margins = set()


def power_sum(terms, scale, target):
    # Sum a*s^p <= scale*s^target uniformly for s >= 2^1024.
    # Bound each ratio by a dyadic upper bound, truncating the saving at 128 bits.
    value = 0
    for a, p in terms:
        require(a >= 0 and p <= target, "wrong power")
        shift = 1024*(target-p)
        require(int(shift) == shift, "nondyadic exponent check")
        value += F(a, 1 << min(128, int(shift)))
    require(value <= scale, "insufficient margin")


def margin(name, terms, scale, target):
    require(name not in margins, "duplicate bound")
    power_sum(terms, scale, target)
    margins.add(name)


def upper_checks():
    # Positive-coefficient envelopes. Write z for the eighth-root exponent,
    # l for the exponent bounding the logarithm.
    z, l = F(1, 8), F(1, 32)
    require(1024 <= 2**32 and 32*2 <= 2**32, "log growth at endpoint")
    require(2**1026 >= 4*2**1024 and 4*512 == 2048, "small ratio")
    require((4//2+6)*(4*4+6*4+46) == 688, "prior fixed-rank exponent")
    margin("coefficient", [(2**30, 0)], 1, l)
    margin("log local lemma", [(2, 0), (100, l)], 1, F(1, 4))
    margin("list ceiling", [(800, -1), (1, -512)], 1, 0)
    require(300-100 == 5*40 and 600-300 == 5*60 and 100 == 5*20, "palette ratios")
    require(4*5 == 20 and F((80-20)**2, 2*80) >= F(1, 8), "reserve deviation")
    margin("trimming room", [(80, -1), (1, -512)], 200, -1)
    margin("reserve tail", [(16, 4)], 1, 384)
    margin("reserve dependencies", [(1, 0), (20, 1024)], 1, 51200)
    margin("array length", [(1, 0), (112, l)], 1, z)
    margin("one mix locality", [(100, 3), (200, 0)], 1, 4)
    margin("array neighbors", [(1, 0), (1, 8)], 1, 224)
    require(112-6-100 == 6 and F(1)-2*z == F(3, 4), "array exponent")
    margin("array Chernoff", [(80*9, 0), (80*339, l)], 1, 6)
    require((F(17, 16))**8 < 2 and 1+2*16 == 33, "dyadic losses")
    margin("array accumulation", [(66, -3)], 1, -2)
    margin("waiting drift", [(3, z-3)], 1, -2)
    require(12-6-1 == 5, "waiting exponent")
    margin("waiting failure", [(12, 0), (12*60, l)], 1, 5)
    for i in range(3):
        margin("option shape "+str(i), [(5**i, 100*i+(4-2*i))], 1, 201)
    require(201-512 == -311, "three-point load")
    margin("initial product errors", [(4, -2)], 1, 0)
    margin("initial Z loss", [(2, -2), (120, -3)], 1, -1)
    margin("initial row perturbation", [(4, -2)], 1, -1)
    margin("initial double", [(2, -98)], 1, -97)
    require(13+4 == 17 and 113+4 == 117 and -97+4 == -93 and -311+4 == -307,
            "per-trial scales")
    variance_factor = 2*16*16*4
    margin("one omission variance", [(variance_factor, 17-93),
                                      (variance_factor, 117-307)], 1, -75)
    margin("two omission variance", [(variance_factor, 117-307-97)], 1, -286)
    margin("one omission tail", [(1, -75+6)], 1, -60)
    margin("two omission tail", [(1, -286+198)], 1, -60)
    require(4+6+4 == 14, "discard count")
    margin("discard bias", [(4, -3), (16*14, -60), (8, -2)], 10, -2)
    margin("job halving exponent", [(2, 201+4)], 1, 384)
    margin("halving neighborhood", [(1, 0), (1000**2, 4*512+113+8)], 1, 51200)
    margin("job propagation", [(20, z-2), (20*59, z-3)], 2, -1)
    margin("row propagation", [(1, z-3), (16, -2), (16, z-5)], 1, -1)
    margin("double propagation", [(2, -98), (1, z-99), (32, -100), (16, z-101)], 1, -97)
    margin("freeze", [(1, z+13+8-97), (1, z+113+8-311),
                      (1, z+100+113+8-311)], 1, -75)
    margin("designated variance", [(4, 8-75+2)], 1, -64)
    margin("designation loss", [(4, -1), (4*57, -2), (4, -60), (4*57, -61)], 7, -1)
    margin("designation tail", [(4, 201+4+2)], 1, 384)
    margin("designation dependencies", [(1, 0), (1000**2, 4*512)], 1, 51200)
    for label, a in zip(('designated', 'singletons', 'pair', 'job'), (-75+4, -97+4, -311+4, 205-512)):
        margin("joint input "+label, [(1, a)], 1, -70)
    margin("round count", [(1, 0), (6, 12+l)], 1, 13)
    margin("inverse fourth", [(4, -12)], F(1, 2), 0)
    margin("individual growth", [(2, 205+24)], 1, 230)
    margin("joint growth", [(2, -70+24)], 1, -44)
    require(5*(1+5) == 30 and 30*10 == 300, "resampling constants")
    margin("reverse read", [(3, 0), (6, -12)], 10, 0)
    require(max(5*j+j*(j-1) for j in range(5)) == 32, "joint survival")
    require(2*32 == 64 and 300*8*2 == 4800 and 70**2 >= 4800, "slot deviation")
    margin("expected clipping", [(9*64, -24), (8*70, -22)], F(1, 2), -21)
    require(8*(1+8) == 72 and 2+8*2 == 18 and 300*72*18 == 388800, "job changes")
    margin("corrected load concentration", [(16*388800, 230+42)], 1, 384)
    margin("live bias", [(5, -24)], F(1, 2), -21)
    margin("count concentration", [(16*300, 42)], 1, 384)
    margin("neighborhood degree", [(5, 512), (5, 0)], 1, 1024)
    margin("mark neighborhoods", [(2**15, 28*512)], 1, 51200)
    margin("local remainder", [(2, 13-21), (1, -12+2*13-21)], 1, -6)
    margin("repair", [(8, -6)], F(1, 2), -4)
    reject("freeze without singleton delay", "wrong power", power_sum, [(1, z+113+8-97)], 1, -75)
    reject("overstated double omission variance saving", "wrong power", power_sum,
           [(2048, -287)], 1, -288)
    reject("missing one incidence in two-slot cost", "insufficient margin", power_sum,
           [(300*72*18, 0)], 388799, 0)
    reject("excessive accumulated repair error", "wrong power", power_sum,
           [(1, -12+2*13-19)], 1, -6)
    reject("invalid concentration at a large scale", "wrong power", power_sum,
           [(16*388800, 350+42)], 1, 384)
    reject("loss budget below divisor contribution", "insufficient margin", power_sum,
           [(560, -22)], 559, -22)


def main():
    lower_checks()
    upper_checks()
    padding_checks()
    petersen_check()
    boolean_tests()
    walk_min, walk_max = port_certificates()
    (n_tight, base_jobs, base_cols, base_dec), (ctrl_nodes, ctrl_blockers, jobs) = controller()
    projection_checks()
    profiles = stress_tests()
    mixed = mix_checks()
    prods = independent_products()
    marks, clips = mark_checks()
    require(profiles == 286 and mixed == 1968 and prods == 1344, "rounding counts")
    require(marks == 1280 and clips == 972, "mark counts")
    require(len(margins) == 52 and len(rejections) == 70, "summary counts")
    print("Petersen perfect matchings", len(PM), "Boolean functions", sum(1 << (1 << q) for q in (1, 2, 3)))
    print("Base q=2:", base_jobs, "jobs,", n_tight, "tight points,", base_cols, "half-columns,", base_dec, "decodings")
    print("Controller D=9 t=8:", ctrl_nodes, "nodes,", ctrl_blockers, "blockers, labeled jobs", jobs)
    print("Affine walk certificate n=" + str(n_tight) + " length=5 min=" + str(walk_min) + " max=" + str(walk_max))
    print("No-gap codegree profiles", profiles)
    print("Mix outcomes", mixed, "omission products", prods)
    print("Mark outcomes", marks, "with overloaded slots", clips)
    print("Uniform power comparisons", len(margins))
    print("Distinct named semantic negative controls", len(rejections))
    print("PASS")


if __name__ == "__main__":
    main()

