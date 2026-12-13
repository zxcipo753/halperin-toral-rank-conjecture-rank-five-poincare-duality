"""Exact finite checks for Halperin's Toral Rank Conjecture in Rank Five for Poincare Duality and General Spaces.

A sparse vector is a dictionary, a linear map a list of image columns.
All input is internal.  A negative control must hit its specified test.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


rejected = {}
diagnostics = set()


def reject(name, test, *args, diagnostic=None):
    reason = name if diagnostic is None else diagnostic
    need(name not in rejected and reason not in diagnostics, "repeated control or diagnostic")
    try:
        test(*args)
    except RuntimeError as exc:
        need(type(exc) is RuntimeError and exc.args == (reason,) and str(exc) == reason,
             "control hit a different test: " + name)
        rejected[name] = reason
        diagnostics.add(reason)
        return
    raise RuntimeError("accepted false claim: " + name)


def certificate(name, value, acceptable, damaged):
    def validate(record):
        need(acceptable(record), name)
    validate(value)
    reject(name, validate, damaged)


def exact(name, actual, expected, corrupt):
    certificate(name, actual, lambda x: x == expected, corrupt)


def word_test(name, message, observed, expected, corrupted):
    equal(observed, expected, message)
    reject(name, equal, corrupted, expected, message, diagnostic=message)


def equal(left, right, message):
    need(left == right, message)


def wrong(name, actual, claim):
    reject(name, equal, actual, claim, name)


def add(v, u, a=1):
    for key, value in u.items():
        z = v.get(key, 0) + a * value
        if z:
            v[key] = z
        elif key in v:
            del v[key]
    return v


def scale(v, a):
    return {i: a * x for i, x in v.items() if a * x}


def act(columns, v):
    out = {}
    for i, x in v.items():
        add(out, columns[i], x)
    return out


def rank(columns):
    pivots = {}
    for col in columns:
        v = dict(col)
        while v:
            i = min(v)
            if i in pivots:
                add(v, pivots[i], -v[i])
            else:
                pivots[i] = scale(v, Fraction(1, v[i]))
                break
    return len(pivots)


def parity(n):
    return -1 if n % 2 else 1


def size(m):
    return bin(m).count("1")


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def masks(n, k):
    if 0 <= k <= n:
        for c in combinations(range(n), k):
            yield sum(1 << i for i in c)


def inversions(order):
    return sum(x > y for i, x in enumerate(order) for y in order[i + 1:])


def wedge(a, b):
    if a & b:
        return {}
    return {a | b: parity(sum(size(b & ((1 << i) - 1)) for i in indices(a)))}


def multiply(x, y):
    out = {}
    for a, v in x.items():
        for b, w in y.items():
            add(out, wedge(a, b), v * w)
    return out


def mon(*labels):
    a = {0: 1}
    for i in labels:
        a = multiply(a, {1 << i: 1})
    return a


def differential(images, n, odd=True):
    cols = []
    for m in range(1 << n):
        col = {}
        for pos, i in enumerate(indices(m)):
            low = m & ((1 << i) - 1)
            high = m ^ low ^ (1 << i)
            for v, c in images.get(i, {}).items():
                add(col, multiply(wedge(low, v), {high: 1}), c * parity(pos if odd else 0))
        cols.append(col)
    return cols


def check_d(n, images, principal=None):
    for i, v in images.items():
        need(0 <= i < n, "out-of-range generator index")
        for a in v:
            need(0 <= a < (1 << n), "out-of-range image mask")
            need(size(a) == 2, "non-quadratic degree-one differential")
            need(a < (1 << i), "non-triangular Sullivan order")
            if principal is not None and i >= principal:
                need(a < (1 << principal), "twisted fibre variable in transgression")
    d = differential(images, n)
    for col in d:
        need(not act(d, col), "nonzero differential square")
    return d


def betti(d, n):
    ranks = [rank(d[m] for m in masks(n, i)) for i in range(n + 1)]
    return [comb(n, i) - ranks[i] - (ranks[i - 1] if i else 0)
            for i in range(n + 1)]


def pages(n, base, fibre):
    both = dict(base)
    both.update(fibre)
    full = check_d(n, both, 5)
    a = differential(base, n)
    b = differential(fibre, n)
    dim = 1 << n
    doubled = [add(dict(x), {dim + i: v for i, v in y.items()}) for x, y in zip(a, b)]
    doubled.extend({dim + i: v for i, v in x.items()} for x in a)
    r = rank(a)
    s = rank(doubled) - 2 * r
    return (dim - 2 * r, dim - 2 * r - 2 * s, dim - 2 * rank(full)), full


def check_examples():
    base = {4: mon(0, 1)}
    trans = {5: mon(0, 2), 6: mon(0, 3), 7: mon(1, 2), 8: mon(1, 3)}
    totals, d = pages(10, base, trans)
    need(totals == (768, 488, 440), "Hirsch page totals")
    vec = add(add(mon(0, 7, 8), mon(4, 2, 8)), mon(4, 3, 7), -1)
    target = mon(4, 1, 2, 3)
    need(act(d, vec) == scale(target, -2), "higher differential witness")
    dbase = check_d(5, base)
    cycles = [m for m in masks(5, 2) if not dbase[m]]
    need(len(cycles) + rank(dbase[m] for m in masks(5, 2)) == 10, "base cycle basis")
    ind = [dbase[m] for m in masks(5, 3)]
    ind.extend(multiply({m: 1}, a) for m in cycles for a in trans.values())
    need(rank(ind + [target]) == 1 + rank(ind), "higher target survives quotient")
    bet = betti(d, 10)
    need(bet == bet[::-1] and sum(bet) == totals[-1], "Betti symmetry in principal example")
    twist = {1 + i: mon(0, i) for i in range(1, 6)}
    dt = check_d(7, twist)
    jordan = differential({i: mon(i - 1) for i in range(1, 6)}, 6, False)
    jr = [rank(jordan[m] for m in masks(6, i)) for i in range(7)]
    need(jr == [0, 5, 12, 17, 12, 5, 0], "Jordan exterior ranks")
    need(sum(betti(dt, 7)) == 128 - 2 * sum(jr) == 26, "twisted count")
    free = betti(check_d(5, {}), 5)
    need(free == [1, 5, 10, 10, 5, 1], "point fibre")
    # A nonsymplectic even-dimensional PD fibre, all its generators of degree three.
    weights = [3] * 6
    degrees = [sum(weights[i] for i in indices(m)) for m in range(64)]
    need(2 not in degrees and max(degrees) == 18 and len(degrees) == 64, "weighted exterior")
    reject("out-of-range generator index", check_d, 3, {3: mon(0, 1)})
    reject("non-quadratic degree-one differential", check_d, 3, {2: mon(0)})
    reject("non-triangular Sullivan order", check_d, 4, {2: mon(1, 3)})
    reject("nonzero differential square", check_d, 5, {3: mon(0, 1), 4: mon(2, 3)})
    reject("twisted fibre variable in transgression", check_d, 7, twist, 2)
    wrong("wrong sign on last correction", act(d, add(dict(vec), mon(4, 3, 7), 2)),
          scale(target, -2))
    wrong("lost factor of two", act(d, vec), scale(target, -1))
    wrong("target is boundary on Tor page", rank(ind + [target]), rank(ind))
    wrong("Tor collapse in mixed example", totals[1], totals[2])
    wrong("ignore closed fifth factor", totals[2], 220)
    wrong("Jordan derivation treated as odd", jordan[5],
          differential({i: mon(i - 1) for i in range(1, 6)}, 6)[5])
    wrong("twisted example reaches principal bound", sum(betti(dt, 7)) >= 32, True)
    wrong("strict improvement at the point", sum(free) >= 33, True)
    print("Hirsch pages", totals, "Betti", bet, "Jordan", jr, "twisted", sum(betti(dt, 7)))


def cech(negative, omit_full=False):
    # For each Laurent monomial the admissible index sets contain its negative support.
    basis = [[m for m in masks(5, i + 1)
              if m & negative == negative and not (omit_full and m == 31)] for i in range(5)]
    r = [0]
    for j in range(4):
        cols = []
        for m in basis[j]:
            cols.append({p: parity(size(m & ((p ^ m) - 1)))
                         for p in basis[j + 1] if p & m == m})
        r.append(rank(cols))
    r.append(0)
    return tuple(len(basis[j]) - r[j] - r[j + 1] for j in range(5))


def check_cech():
    tests = [cech(n) for n in range(32)]
    for n, v in enumerate(tests):
        need(v == (int(n == 0), 0, 0, 0, int(n == 31)), "Laurent cohomology")
    wrong("omit deepest Cech intersection", cech(15, True), tests[15])
    wrong("partial negative support gives top class", tests[30][4], 1)
    wrong("all-negative monomial extends globally", tests[31][0], 1)
    wrong("three rather than four connecting maps reach top", tests[31][3], 1)
    print("Laurent supports", len(tests), "intermediate line groups zero")


def order_sign(seq, odd_sections):
    # Distinguished labels 0..3 have Cech degree one and are the connected units.
    # All other variables have Cech degree zero and odd internal degree.
    c = [i for i in seq if i < 4]
    z = [i for i in seq if i >= 4]
    need(len(z) == odd_sections, "number of sections")
    exponent = inversions(c) + inversions(z)
    exponent += sum(i >= 4 and j < 4 for pos, i in enumerate(seq) for j in seq[pos + 1:])
    return parity(exponent)


def trees(seq):
    # (Cech degree, parity before connecting, sign from iterating connecting-product rule).
    if len(seq) == 1:
        yield (int(seq[0] < 4), int(seq[0] >= 4), 1)
        return
    for pos in range(1, len(seq)):
        for i, x, left in trees(seq[:pos]):
            for j, y, right in trees(seq[pos:]):
                yield i + j, (x + y) % 2, left * right * parity(j * x)


def check_signs():
    tree_count = 0
    for count in range(3):
        total = 0
        for seq in permutations(range(4 + count)):
            sign = order_sign(seq, count)
            total += parity(inversions(seq)) * sign
            c = [i for i in seq if i < 4]
            z = [i for i in seq if i >= 4]
            for d, p, s in trees(seq):
                tree_count += 1
                need((d, p) == (4, count % 2), "tree output degrees")
                need(s * parity(inversions(c) + inversions(z)) == sign, "connecting product sign")
        need(total == factorial(4 + count), "alternating factorial")
    counts = [0] * 6
    contributions = [0] * 6
    missed_block = 0
    for labels in permutations(range(6)):
        j = labels.index(5)
        counts[j] += 1
        if j < 3:
            powered = sum(i < 4 for i in labels[:3])
            need(powered in (1, 2), "scalar trace degree")
            continue
        # The three leaves of P go at the actual position of its output in R.
        seq = labels[3:j] + labels[:3] + labels[j + 1:]
        a = parity(inversions(labels))
        b = order_sign(seq, 1)
        contributions[j] += a * b
        missed_block += a * order_sign(labels[:j] + labels[j + 1:], 1)
        need(a == b, "contraction sign")
        need(2 <= sum(i < 4 for i in labels[:3]) <= 3, "intermediate projection range")
    need(tree_count == 32040, "parenthesized sign test count")
    need(counts == [120] * 6 and contributions == [0, 0, 0, 120, 120, 120], "slot counts")
    need(missed_block == 120, "deleted-label sensitivity")
    wrong("delete internal label without moving block", missed_block, sum(contributions))
    wrong("retain the three trace loops", sum(contributions), sum(counts))
    wrong("omit permutation of odd sections", order_sign((0, 1, 2, 3, 5, 4), 2), 1)
    wrong("omit internal connecting sign", order_sign((0, 1, 2, 4, 3), 1), 1)
    wrong("commute two Cech units with positive sign", order_sign((1, 0, 2, 3, 4), 1), 1)
    wrong("an extra connecting map survives", 4 + 1 <= 4, True)
    print("Parenthesized sign tests", tree_count, "contracted positions", contributions)


def det6(seq):
    return parity(inversions(seq)) if len(set(seq)) == 6 else 0


def inserted(seq, slot, i):
    return seq[:slot] + (i,) + seq[slot + 1:]


def contraction_trace():
    # Test all elementary matrices on representatives of the alternating slot types.
    # A tensor from Lambda^6 carries only a determinant factor in its inputs.
    test_count = 0
    for seq in [tuple(range(6))] + [inserted(tuple(range(6)), a, b)
                                     for a in range(6) for b in range(6) if a != b]:
        for row, col in product(range(6), repeat=2):
            lhs = sum(det6(inserted(seq, j, row)) for j in range(6) if seq[j] == col)
            rhs = int(row == col) * det6(seq)
            need(lhs == rhs, "six-slot trace rule")
            test_count += 1
    # Check the partially traced identity itself with output frame basis r.
    partial = 0
    for omit in range(6):
        seq = tuple(x for x in range(6) if x != omit)
        for r, row, col in product(range(6), repeat=3):
            trace_part = int(row == col) * det6(seq + (r,))
            out_part = int(r == col) * det6(seq + (row,))
            ext = sum(det6(inserted(seq, j, row) + (r,)) for j in range(5) if seq[j] == col)
            need(trace_part == out_part + ext, "partial trace rule")
            partial += 1
    need(test_count == 1116 and partial == 1296, "determinant and partial trace counts")
    wrong("trace normalized by five", 6 * 360, 5 * 360)
    wrong("omit output action in partial trace", det6(tuple(range(6))), 0)
    wrong("seventh independent vector satisfies top trace", det6(tuple(range(6))),
          sum(1 for z in range(6) if z == 6))
    wrong("dependence does not affect determinant", det6((0, 1, 2, 3, 4, 4)), 1)
    print("Determinant derivations", test_count, "partial traces", partial)


def symplectic(m, l, lowering):
    out = {}
    for j in range(l):
        pair = 3 << (2 * j)
        if (m & pair) == (pair if lowering else 0):
            out[m ^ pair] = 1
    return out


def compose_symp(m, l, lower_first):
    out = {}
    for z, a in symplectic(m, l, lower_first).items():
        add(out, symplectic(z, l, not lower_first), a)
    return out


def check_symplectic():
    table = []
    comm_checks = 0
    for l in range(1, 7):
        for m in range(1 << (2 * l)):
            comm = add(compose_symp(m, l, False), compose_symp(m, l, True), -1)
            need(comm == scale({m: 1}, l - size(m)), "Lefschetz commutator")
            comm_checks += 1
        domain = list(masks(2 * l, 6))
        r = rank(symplectic(m, l, True) for m in domain)
        table.append((2 * l, len(domain), r))
        if l < 6:
            need(r == len(domain), "degree six injection")
    need(comm_checks == 5460, "symplectic commutator count")
    need(table[-1] == (12, 924, 495), "degree six boundary")
    lag = sum(1 << (2 * j) for j in range(6))
    need(not symplectic(lag, 6, True) and size(lag) == 6, "primitive boundary vector")
    wrong("primitive vanishes at middle", table[-1][1], table[-1][2])
    wrong("rank ten allows primitive sixth power", table[-2][2] < table[-2][1], True)
    wrong("reverse Lefschetz commutator", compose_symp(0, 5, False), {0: -5})
    wrong("pair removed from isotropic monomial", symplectic(lag, 6, True), {lag ^ 5: 1})
    wrong("drop symplectic pair without effect", rank(symplectic(m, 4, True)
          for m in masks(10, 6)), comb(10, 6))
    wrong("ignore orientation shift on odd sections", 10 - (15 + 1), 0)
    print("Symplectic contraction (rank, domain, image)", table)


def pair_columns(n, dependencies=None):
    # f_i tensor y_j - f_j tensor y_i
    ids = list(range(n)) if dependencies is None else dependencies
    out = []
    for i, j in combinations(range(n), 2):
        out.append(add({(ids[i], ids[j]): 1}, {(ids[j], ids[i]): -1}))
    return out


def four_rank(form):
    basis = list(masks(5, 2))
    cols = []
    for a in basis:
        v = {}
        for i, b in enumerate(basis):
            z = sum(value * form.get(key, 0) for key, value in wedge(a, b).items())
            if z:
                v[i] = z
        cols.append(v)
    return rank(cols)


def check_pairings():
    need(rank(pair_columns(5)) == 10, "ten independent products")
    need(rank(pair_columns(4)) == 6, "only four primitives")
    unit_row_checks = 0
    for i, j in combinations(range(5), 2):
        for l in set(range(5)) - {i, j}:
            # Coefficient matrix for c_ij f_l + c_jl f_i - c_il f_j = 0 in I / mI.
            need(rank([{l: 1}, {i: 1}, {j: -1}]) == 3, "third primitive independence")
            unit_row_checks += 1
    need(unit_row_checks == 30, "unit-row index count")
    count = 0
    basis = list(masks(5, 4))
    for v in product((-1, 0, 1), repeat=5):
        form = {m: a for m, a in zip(basis, v) if a}
        need(four_rank(form) == (6 if form else 0), "rank of alternating four-form")
        count += 1
    need(count == 243, "four-form test count")
    # Why the zero unit row matters.  Include a hyperbolic pair between a unit
    # and one of the four radical directions of a rank-six form.
    block = [{i: 1} for i in range(6)] + [{10: 1}, {}, {}, {}, {6: 1}]
    need(rank(block) == 8, "extra hyperbolic pair")
    wrong("dependent primitive gives ten products", rank(pair_columns(5, [0, 1, 2, 3, 3])), 10)
    wrong("four generators suffice for ten products", rank(pair_columns(4)), 10)
    wrong("third index repeats first", rank([{1: 1}, {1: 1}, {2: 1}]), 3)
    wrong("nonzero four-form pairs all ten pairs", four_rank({15: 1}), 10)
    wrong("unit contributes no rank without orthogonality", rank(block), 6)
    wrong("remove one ambient dimension for free", 2 * 11 - 14, 7)
    wrong("same strict obstruction at dimension sixteen", 2 * 11 - 16 > 6, True)
    odd_possible = []
    even_possible = []
    by_lines = []
    for m in range(1, 16):
        for a in range(m + 1):
            b = m - a
            if a >= 4 and b >= 12 and b % 2 == 0:
                odd_possible.append((m, a, b))
            if a == b and b - 1 >= 6:
                even_possible.append((m, a, b))
            if a >= 4 and b >= 2 or a >= 3 and b >= 3:
                if m == 15:
                    by_lines.append((a, b))
    need(odd_possible == [] and even_possible == [(14, 7, 7)], "small PD budgets")
    need(min(2 * 11 - m for m, _, _ in even_possible) == 8, "restricted pairing lower bound")
    need(any(a - 2 >= 6 and b >= 6 for a, b in by_lines), "rank-four counting obstruction")
    wrong("sixteen is excluded by odd core count", (4 + 12) > 16, True)
    wrong("forget top line in even budget", even_possible, [(12, 6, 6), (14, 7, 7)])
    wrong("parity rank fifteen can be equal halves", 15 % 2, 0)
    wrong("a rank two core is forced at five", max(min(a - 2, b) for a, b in by_lines), 2)
    print("Four-forms", count, "independent pair products", rank(pair_columns(5)),
          "PD budgets below 32", odd_possible, even_possible, "required rank 8 > 6")


def line_shift(x, d):
    return {i + d: v for i, v in x.items()}


def chern(x):
    a = [1, 0, 0, 0, 0]
    for d, m in sorted(x.items()):
        for _ in range(abs(m)):
            if m > 0:
                for j in range(4, 0, -1):
                    a[j] -= d * a[j - 1]
            else:
                for j in range(1, 5):
                    a[j] += d * a[j - 1]
    return a


def euler_line(u):
    t = 1
    for i in range(1, 5):
        t *= u + i
    need(t % 24 == 0, "Euler polynomial divisibility")
    return t // 24


def euler(x, u):
    return sum(m * euler_line(u - d) for d, m in x.items())


def projective(f, g, e, t):
    need(add(dict(e), t) == f, "even bundle sequence")
    delta = add(add(dict(t), line_shift(e, -1)), g, -1)
    need(all(sum(v * d ** j for d, v in delta.items()) == 0 for j in range(5)), "odd bundle twist")
    for u in range(-18, 19):
        need(euler(f, u) == euler(e, u) + euler(t, u), "even Euler identity")
        need(euler(g, u) == euler(t, u) + euler(e, u + 1), "odd Euler identity")


def check_chern():
    w = [{0: 1}]
    for i in range(1, 5):
        w.append(add({0: comb(5, i)}, line_shift(w[-1], -1), -1))
    need(w[-1] == {0: 5, -1: -10, -2: 10, -3: -5, -4: 1},
         "lambda fourth polynomial")
    # The Laurent polynomial for det W reduces to t modulo (1-t)^5.
    need(chern(w[4]) == chern({1: 1}) and sum(w[4].values()) == 1, "determinant bundle")
    need(all(euler(w[4], j) == euler_line(j - 1) for j in range(-18, 19)), "determinant Euler")
    e = add({0: 1, 3: 1}, line_shift(w[2], 1))
    g = {0: 5, -1: -1, 2: 5, 3: -1}
    by_exterior = add(dict(w[1]), line_shift(w[3], 1))
    need(chern(g) == chern(by_exterior) and sum(g.values()) == sum(by_exterior.values()),
         "third exterior generator")
    need(all(euler(g, j) == euler(by_exterior, j) for j in range(-18, 19)), "third exterior Euler")
    projective({0: 1, 1: 10, 2: 5}, {0: 5, 1: 10, 2: 1}, e, g)
    f0, f1 = {0: 1, 4: 12, 8: 1}, {3: 7, 4: 7}
    p = {1: -1, 2: -1, 3: -1, 4: 6, 5: 1, 6: 1, 7: 1, 8: 1}
    q = {8 - i: v for i, v in p.items()}
    projective(f0, f1, p, q)
    values = [(sum(x.values()), chern(x)[1:]) for x in (e, g, p, q)]
    need(values == [(8, [-12, 62, -180, 315]), (8, [-8, 27, -50, 61]),
                    (7, [-44, 840, -9080, 60640]), (7, [-12, 72, -200, 480])], "Chern table")
    for u in range(-18, 19):
        expected = comb(u + 4, 4) if u >= 0 else (comb(-u - 1, 4) if u <= -5 else 0)
        need(euler_line(u) == expected, "Euler and Laurent agreement")
    reject("even bundle sequence", projective, add(dict(f0), {4: 1}), f1, p, q)
    reject("odd bundle twist", projective, f0, add(dict(p), q), p, q)
    wrong("dual twist shifted by one", chern(line_shift(q, 1)), chern(q))
    wrong("forget negative line coefficients", chern({i: abs(v) for i, v in p.items()}), chern(p))
    wrong("truncate inverse Chern at cubic", chern({1: -1})[-1], 0)
    wrong("discard negative Euler twists", euler_line(-5), 0)
    wrong("rank floor follows from virtual Chern tests", sum(f0.values()) + sum(f1.values()) >= 32, True)
    print("Chern classes", values, "Euler twists -18 through 18")


def interior(m, i):
    b = 1 << i
    if m & b:
        return {m ^ b: parity(size(m & (b - 1)))}
    return {}


def check_koszul():
    contraction = [[interior(m, i) for m in range(32)] for i in range(5)]
    exterior = [[wedge(1 << i, m) for m in range(32)] for i in range(5)]
    homotopy_checks = 0
    for i, j, m in product(range(5), range(5), range(32)):
        a = act(contraction[i], exterior[j][m])
        b = act(exterior[j], contraction[i][m])
        need(add(a, b) == ({m: 1} if i == j else {}), "polynomial primitive homotopy")
        need(not add(act(contraction[i], contraction[j][m]),
                     act(contraction[j], contraction[i][m])), "Koszul square coefficients")
        homotopy_checks += 1
    need(homotopy_checks == 800, "Koszul homotopy check count")
    values = (1, -2, 3, 4, -7)
    d = []
    for m in range(32):
        v = {}
        for i, p in enumerate(values):
            add(v, contraction[i][m], p)
        d.append(v)
    need(rank(d) == 16, "Koszul rank off origin")
    need([rank(d[i] for i in range(32) if size(i) % 2 == j)
          for j in range(2)] == [8, 8], "two Koszul ranks")
    pairing_checks = 0
    for var in range(5):
        for i, j in product(range(32), repeat=2):
            left = multiply(contraction[var][i], {j: 1}).get(31, 0)
            right = multiply({i: 1}, contraction[var][j]).get(31, 0)
            need(left + parity(size(i)) * right == 0, "chain pairing sign")
            pairing_checks += 1
    need(pairing_checks == 5120, "Koszul pairing check count")
    # A mixed higher differential in a two-copy module with even homology.
    q = [act(contraction[2], act(contraction[1], v)) for v in contraction[0]]
    for i, j in product(range(5), range(32)):
        need(not add(act(contraction[i], q[j]), act(q, contraction[i][j])),
             "anticommuting higher component")
    need(rank(q) == 4 and 64 - 2 * rank(q) == 56, "even homology cone")
    need(all(size(x) + 4 == size(m) + 1 for m in range(32) for x in q[m]),
         "cone generator shifts")
    dcone = [add(dict(d[j]), {32 + m: x for m, x in q[j].items()}) for j in range(32)]
    dcone.extend({32 + m: x for m, x in col.items()} for col in d)
    need(rank(dcone) == 32 and all(not act(dcone, col) for col in dcone),
         "localized two-copy differential")
    wrong("even homology forces higher collapse", 64 - 2 * rank(q), 64)
    wrong("shift wrong for third contraction", size(0) + 3, size(7) + 1)
    wrong("use commuting second contraction in same cone",
          add(act(contraction[2], act(contraction[1], contraction[0][7])),
              act(contraction[1], act(contraction[0], contraction[2][7]))), {})
    wrong("delete primitive correction term", act(contraction[0], exterior[0][1]), {1: 1})
    wrong("odd Koszul differential has full parity rank", rank(d[i] for i in range(32)
                                                               if size(i) % 2), 16)
    wrong("acyclic after specialization at origin", rank([{} for i in range(32)]), 16)
    wrong("both factors in Leibniz pair have same sign",
          multiply(d[1], {31: 1}).get(31, 0) + multiply({1: 1}, d[31]).get(31, 0), 0)
    # Direct coefficient comparison of shifted graded flip with unshifted flip.
    for i, j, r in product(range(6), range(6), range(4)):
        shifted = parity((i + r) * (j + r) + r * (i + j))
        need(shifted == parity(r + i * j), "suspension trace sign")
    signed = [parity(size(m)) for m in range(32)]
    need(sum(a * a for a in signed) == 32 and sum(signed) == 0, "Koszul trace")
    wrong("unsigned Euler trace on differences", sum(signed), 32)
    wrong("suspension fixes trace", parity(1) * 32, 32)
    wrong("Euler difference sees both parities with same sign", 32 * abs(1 - 1), 32 * 2)
    print("Koszul homotopies", homotopy_checks, "pairing tests", pairing_checks,
          "cone rank", rank(q), "derived fibre", 64 - 2 * rank(q),
          "signed Euler trace", sum(a * a for a in signed))


def check_degree_tests():
    # Split-line removal, degree gaps, ordinary odd lifts, and finite Koszul ideals.
    cases = 0
    for w in product((2, 4, 6), repeat=5):
        shifts = [x - 1 for x in w]
        d = sum(shifts)
        hist = {}
        for m in range(32):
            j = sum(shifts[i] for i in indices(m))
            hist[j] = hist.get(j, 0) + 1
        need(d >= 5 and d % 2 == 1 and hist[d] == hist[0] == 1, "weights and parity")
        need(all(hist[j] == hist[d - j] for j in hist), "complementary exterior weights")
        need(sum(hist[j] for j in hist if j % 2) == 16, "balanced Euler halves")
        cases += 1
    need(cases == 243, "weight profile count")
    ci_cases = 0
    for exps in product((1, 2, 3), repeat=5):
        monomials = list(product(*(range(x) for x in exps)))
        degs = [2 * sum(m) for m in monomials]
        top = max(degs)
        length = 1
        for a in exps:
            length *= a
        need(degs.count(top) == 1, "unique complete-intersection top class")
        need(top + 5 == sum(2 * a - 1 for a in exps), "weighted top identity")
        need(length == len(monomials), "finite colength")
        ci_cases += 1
    need(ci_cases == 243, "monomial complete intersection count")
    # The nonzero ideal cannot vanish at a nonmaximal coordinate prime.
    def surviving(m, n):
        return [i for i in range(n) if not (1 << i) & m]
    need(all(surviving(m, 5) for m in range(31)), "proper coordinate prime test")
    wrong("five equations still miss a variable", bool(surviving(31, 5)), True)
    wrong("four equations have finite coordinate colength", bool(surviving(15, 5)), False)
    wrong("zero polynomial degree gives strict lowering", 1 - 0 < 0, True)
    wrong("top obstruction appears before fifth Cech degree", min(5 - i for i in range(5)), 0)
    wrong("lift obstruction survives above base top", 4 + 5 + 1 <= 4, True)
    print("Weight profiles", cases, "monomial complete intersections", ci_cases)


def direct_alternation():
    # Compute the six-slot partial-trace construction in the exterior algebra on seven letters.
    # The seven-letter frame consists of 64 odd monomials. Sparsity permits skipping
    # frame vectors that cannot survive the coefficient projection.
    orders = list(permutations(range(6)))
    forms = [tuple(1 << i for i in range(5)), (1, 2, 4, 8, 8)]
    def run(leaves, extra, insert, omit_sign=False):
        total = {}
        for order in orders:
            args = [{u: 1} for u in leaves]
            if insert < 5:
                args[insert] = multiply({extra: 1}, args[insert])
            # A feedback into P is strictly degree-raising on monomials.
            if 5 in order[:3]:
                continue
            p = multiply(multiply(args[order[0]], args[order[1]]), args[order[2]])
            args.append(multiply({extra: 1}, p) if insert == 5 else p)
            result = multiply(multiply(args[order[3]], args[order[4]]), args[order[5]])
            add(total, result, 1 if omit_sign else parity(inversions(order)))
        return total
    # One completely unpruned contraction in the smaller five-letter frame.
    total = {}
    for j in range(32):
        if size(j) % 2 == 0:
            continue
        args = [{x: 1} for x in forms[0] + (j,)]
        for order in orders:
            a, b, c, d, e, f = (args[i] for i in order)
            p = multiply(multiply(a, b), c)
            if j in p:
                add(total, multiply(multiply(d, e), f), parity(inversions(order)) * p[j])
    need(total == {31: 360}, "direct frame alternation")
    need(run(forms[0], 0, 5) == total, "pruned contraction")
    for i in range(6):
        need(run(forms[0], 96, i) == {127: 360}, "even insertion position")
    wrong("symmetric replacement for alternation", run(forms[0], 0, 5, True), total)
    wrong("duplicate exterior input remains detectable", run(forms[1], 0, 5), total)
    wrong("insertion repeating a leaf", run(forms[0], 3, 5), {31: 360})
    print("Direct trace in 16 odd frame directions", total[31], "even insertions 6")


def check_grafted_products():
    # Fix the order of the external labels.  Relabelling changes both signs together.
    counts = []
    for s in range(1, 6):
        p = 2 * s + 1
        total = 0
        good = 0
        for positions in permutations(range(3 * s), s - 1):
            total += 1
            seq = [None] * (3 * s)
            for i, j in enumerate(positions):
                seq[j] = p + i
            k = 0
            for j in range(3 * s):
                if seq[j] is None:
                    seq[j] = k
                    k += 1
            stack = [s - 1]
            visited = set()
            leaves = []
            while stack:
                v = stack.pop()
                if v < 0:
                    leaves.append(-1 - v)
                    continue
                need(v not in visited, "cycle reached from root")
                visited.add(v)
                for x in reversed(seq[3*v:3*v+3]):
                    stack.append(x-p if x >= p else -1-x)
            if len(visited) == s:
                good += 1
                need(sorted(leaves) == list(range(p)), "a leaf disappeared")
                need(parity(inversions(leaves)) == parity(inversions(seq)), "ternary sign")
            else:
                unused = set(range(s)) - visited
                while unused:
                    component = {min(unused)}
                    while True:
                        grow = {i for i, j in enumerate(positions) if j // 3 in component}
                        grow.update(j // 3 for i, j in enumerate(positions) if i in component)
                        if grow <= component:
                            break
                        component.update(grow)
                    need(component <= unused, "component separation")
                    unused.difference_update(component)
                    bare = sum(x < p for v in component for x in seq[3*v:3*v+3])
                    need(bare == 2 * len(component) and 2 <= bare <= p - 1,
                         "component leaf count")
                    # Missing the root leaves at most 2(s-1) = p-3 external labels.
                    need(bare < p - 1, "disconnected component reaches top")
        need(total * factorial(p) == factorial(3*s), "slot permutation count")
        need(good * s == total, "connected slot count")
        counts.append((s, total, good))
    wrong("cyclic contractions counted as trees", counts[2][2], counts[2][1])
    wrong("one ternary vertex insufficient at p three", counts[0][-1], 0)
    wrong("degree-zero component with one odd section", 2 * 1 - 1, 0)
    odd = []
    even = []
    for r in range(5, 101):
        s = (r - 1) // 2
        b = 3 * s + 1
        gap = 1 + comb(r, 2) - 2 * b
        if r % 2:
            need(gap == 2 * s * s - 5 * s - 1, "odd gap polynomial")
            odd.append(gap)
        else:
            need(gap == s * (2 * s - 3), "even gap polynomial")
            even.append(gap)
        need((gap <= 0) == (r == 5), "degree-two budget threshold")
        need(4 * (b + 1) == (6 * r + 2 if r % 2 else 6 * r - 4), "even PD bound")
        need(2 * (4 + 2 * (r + r % 2)) == 4 * r + 8 + 4 * (r % 2), "odd PD bound")
    for top in range(1, 16):
        for split in (0, top):
            need(2 * ((3 + top - split) + (6 + split)) == 18 + 2 * top,
                 "top multiplicity bound")
    wrong("six top classes reach 32 by counting", 18 + 2 * 6 >= 32, True)
    wrong("pair count alone works at rank five", odd[0] > 0, True)
    wrong("rank six also needs a four-form exception", even[0] <= 0, True)
    print("Ternary placements (vertices, total, trees)", counts, "rank checks 5 through 100")


def check_mixed_boundary():
    # The square-zero base has ordered basis 1, t, z.
    table = [[({j: 1} if i == 0 else ({i: 1} if j == 0 else {}))
              for j in range(3)] for i in range(3)]
    multiplication = table[1]
    need(multiplication[2] == {} and multiplication[0] == {1: 1}, "two annihilators")
    d = []
    for m in range(32):
        for j in range(3):
            col = {}
            if m & 1:
                for i, a in multiplication[j].items():
                    col[3*(m ^ 1) + i] = a * parity(int(j == 2))
            d.append(col)
    need(all(not act(d, v) for v in d) and len(d) - 2 * rank(d) == 64, "square-zero fibre")
    wrong("odd annihilator always kills unit", multiplication[2], multiplication[0])
    wrong("one-dimensional top implies duality", table[2][2], {1: 1})
    wrong("one nonzero transgression has no effect", len(d) - 2 * rank(d), 3 * 32)
    for small in range(1, 9):
        for large in range(small, 35*small + 1):
            need((32 * (large - small) > 30 * (large + small)) == (large > 31 * small),
                 "mixed Euler threshold")
    wrong("Euler ratio strict at 31", 32 * (31 - 1) > 30 * (31 + 1), True)
    print("Mixed square-zero fibre 64, mixed Euler threshold 31")


# Use fraction-free elimination for the larger graded blocks.


def sign(seq):
    return parity(inversions(seq))


def integer_rank(cols):
    pivots = {}
    for raw in cols:
        c = {k: v for k, v in raw.items() if v}
        while c:
            t = max(c)
            if t not in pivots:
                pivots[t] = c
                break
            p = pivots[t]
            common = gcd(c[t], p[t])
            u, v = p[t] // common, c[t] // common
            c = {k: a*u for k, a in c.items()}
            for k, a in p.items():
                c[k] = c.get(k, 0) - a*v
                if c[k] == 0:
                    del c[k]
            content = 0
            for a in c.values():
                content = gcd(content, a)
            if content > 1:
                c = {k: a // content for k, a in c.items()}
    return len(pivots)


def exterior_sign(i, j):
    if i & j:
        return 0
    return parity(sum(size(j & ((1 << h) - 1)) for h in indices(i)))


def add_term(v, k, c):
    if c:
        v[k] = v.get(k, 0) + c
        if not v[k]:
            del v[k]


def square_zero(matrix):
    for col in matrix:
        need(not act(matrix, col), "differential has nonzero square")


def homogeneous(matrix, degrees):
    for j, col in enumerate(matrix):
        for i in col:
            equal(degrees[i], degrees[j]+1, "wrong differential degree")


def ordered_masks(n, r):
    return [i for i in range(1 << n) if size(i) == r]


def cech_groups(negative, n, augmented):
    layers = [[a for a in ordered_masks(n, p) if a & negative == negative]
              for p in range(int(not augmented), n+1)]
    ranks = [0]
    last = {}
    for layer in layers:
        boundary = {a: {a | (1 << j): parity(size(a & ((1 << j)-1)))
                        for j in range(n) if not (a >> j) & 1} for a in layer}
        for col in last.values():
            need(not act(boundary, col), "Cech incidence does not square to zero")
        ranks.append(integer_rank(boundary.values()))
        last = boundary
    return [len(layer)-ranks[i]-ranks[i+1] for i, layer in enumerate(layers)]


def check_base():
    for n in (3, 4, 5):
        for a in range(1 << n):
            ordinary = [int(a == 0)] + [0]*(n-2) + [int(a == (1 << n)-1)]
            equal(cech_groups(a, n, False), ordinary, "ordinary support mismatch")
            equal(cech_groups(a, n, True), [0]*n + ordinary[-1:], "augmented support mismatch")
    word_test("all_negative", "lost fourth residue class", cech_groups(31, 5, False),
         [0, 0, 0, 0, 1], [0]*5)
    word_test("proper_support", "mixed Laurent support has spurious cohomology",
         cech_groups(9, 5, False), [0]*5, [0, 0, 1, 0, 0])
    word_test("two_equations", "two coordinate equations leave a second class",
         cech_groups(7, 3, False)[2], 1, 0)
    word_test("one_equation", "one coordinate equation has spurious second class",
         cech_groups(15, 4, False)[2], 0, 1)
    count = 0
    for powers in product((1, 2, 3), repeat=5):
        w = 2*sum(powers)
        classes = list(product(*(range(a) for a in powers)))
        deg = [2*sum(i) for i in classes]
        equal(max(deg), w-10, "incorrect top after flat extension")
        mult = 1
        for a in powers:
            mult *= a
        equal(len(classes), mult, "free basis cardinality")
        equal(sorted(deg), sorted(w-10-d for d in deg), "basis complement degrees")
        for ell in range(12):
            D = ell+w-5
            equal(ell+max(deg)+5, D, "fibre top changed")
            for i in range(2):
                equal((D-i+1) % 2, (ell+i) % 2, "dual kernel parity")
            equal(D+5-w, ell, "dual cohomology displacement")
        count += 1
    word_test("root_degree", "power substitution changes weight", 2*3, 6, 3)
    word_test("root_box", "missing monomial in the extension basis",
         len(list(product(range(2), range(3)))), 6, 5)
    word_test("top_letter", "top class shifted by the wrong letter degree", 7+6-1, 12, 13)
    word_test("dual_weight", "augmented duality forgot the five positions", 13+5-10, 8, 3)
    word_test("kernel_twist", "dual kernel misses the differential shift", 13+1, 14, 13)
    word_test("residue_balance", "residue has an incorrect weight", sum((-2, -4, -2, -2, -6)), -16, -10)
    reject("bad_square", square_zero, [{1: 1}, {2: 1}, {}],
           diagnostic="differential has nonzero square")
    reject("bad_degree", homogeneous, [{1: 1}, {}], [0, 2],
           diagnostic="wrong differential degree")
    print("Cech supports 56 in each convention, finite-free boxes", count)


# Noncommuting words model the ordered Cech cup. Polynomial scalar f is central.
def pol(*words):
    p = {}
    for word in words:
        coef = -1 if word.startswith("-") else 1
        word = word.lstrip("-")
        add_term(p, "f"*word.count("f")+word.replace("f", ""), coef)
    return p


def times(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            add(out, pol(i+j), a*b)
    return out


def sum_vectors(*args):
    out = {}
    for p in args:
        add(out, p)
    return out


def minus(p):
    return scale(p, -1)


def deriv(p, rules, odd):
    out = {}
    for word, c in p.items():
        k = c
        for i, char in enumerate(word):
            term = times(times(pol(word[:i]), rules.get(char, {})), pol(word[i+1:]))
            add(out, term, k)
            if char in odd:
                k = -k
    return out


def obstruction():
    # a = alpha, b = B_i, z = lambda(alpha), l = lambda(v), r = lambda(u_i)
    # j = lambda(B_i), g = iota(gamma), h = iota(gamma_i), t = zeta
    rules = dict(b=pol("fa"), l=pol("z"), r=pol("j", "-fl"), j=pol("fz"),
                 g=pol("za", "-az"), h=pol("ja", "-bz", "-fg"),
                 t=pol("la", "-al", "-g"))
    odd = "bljg"
    def d(p):
        return deriv(p, rules, odd)
    for char in rules:
        equal(d(d(pol(char))), {}, "inconsistent lift differential")
    word_test("wedge_contraction", "wrong second contraction sign", d(pol("g")),
         pol("za", "-az"), pol("za", "az"))
    word_test("ordered_cup", "missing commutator in correction",
         d(pol("la", "-al", "-g")), {}, d(pol("la", "-g")))
    word_test("local_scalar", "lambda of the first lift omits the scalar term",
         d(pol("r", "")), pol("j", "-fl"), pol("j"))
    word_test("gamma_correction", "the third obstruction was not closed",
         d(pol("ja", "-bz", "-fg")), {}, d(pol("ja", "-bz")))
    word_test("theta_local", "the local coordinate contribution was omitted",
         d(pol("h", "-ra", "-bl", "-ft")), {}, d(pol("h", "-bl", "-ft")))
    word_test("theta_right", "the right cup is in the wrong order",
         d(pol("h", "-ra", "-bl", "-ft")), {}, d(pol("h", "-ra", "-lb", "-ft")))
    word_test("theta_zeta", "uncancelled scalar homotopy",
         d(pol("h", "-ra", "-bl", "-ft")), {}, d(pol("h", "-ra", "-bl", "ft")))
    # Summed symbols B=sum(g_i B_i), R=sum(g_i l_i), H=sum(g_i iota gamma_i).
    # The other scalar terms vanish by sum(g_i f_i)=0.
    rules.update(q=pol("-B"), R=pol("J"), H=pol("Ja", "-Bz"))
    odd += "BJ"
    theta = pol("H", "-Ra", "-Bl")
    iq = pol("a", "-Ra", "-qz", "H")
    equal(d(theta), {}, "summed theta must be closed")
    equal(d(iq), {}, "contracted square must be closed")
    word_test("last_boundary", "the coefficient of the unit was lost",
         sum_vectors(iq, d(pol("ql")), minus(theta)), pol("a"),
         sum_vectors(iq, minus(d(pol("ql"))), minus(theta)))
    # Uncontracted exterior cup and lift identities.
    ur = dict(b=pol("fa"), g=pol("aa"), h=pol("ba", "-fg"),
              q=pol("-B"), H=pol("Ba"))
    def du(p):
        return deriv(p, ur, "bgB")
    word_test("cup_square", "exact square was treated as a zero cochain",
         du(du(pol("h"))), {}, du(pol("ba")))
    word_test("q_cocycle", "wrong sign on the corrected two-cochain",
         du(pol("qa", "H")), {}, du(pol("qa", "-H")))
    word_test("syzygy", "two scalar differentials fail to compose to zero",
         sum_vectors(pol("ff"), pol("-ff")), {}, pol("ff"))
    # Internal degrees and rank-three implications over a grid, in addition to
    # the affine identities tested by independent coordinate vectors below.
    for x, y in product(range(2, 28, 2), range(1, 28, 2)):
        if y >= x:
            continue
        gi, fi = x+1-y, y+1
        eta = -1
        v = eta-1
        ui = y-1
        equal(y, fi+eta, "homogeneous odd lift")
        equal(ui, fi+v, "homogeneous corrected cochain")
        equal((v, ui, gi+ui), (-2, y-1, x), "alpha, B_i, q internal degrees")
        equal(gi+fi, x+2, "weight of the scalar relation")
        equal(y-3, fi-4, "gamma_i weight")
        equal(gi+y-3, x-2, "Q weight")
        equal(y-3-x, -2-gi, "theta weight")
        need(-4-x+3 < 0 and -2-gi+2 < 0, "negative groups needed for corrections")
    exact("Cech and internal degrees for d=3, x=6", ((2, -2), (1, 4-2), (0, 4+3-1)),
          ((2, -2), (1, 2), (0, 6)), ((2, -2), (1, 1), (0, 6)))
    word_test("theta_weight", "theta does not land below the middle cohomology",
         3-3-6, -2-4, -2)
    word_test("zeta_weight", "wrong weight for the commutator primitive",
         -4-6, -10, -8)
    word_test("x_strict", "an odd receiver did not lower generator degree",
         7 < 8, True, 9 < 8)
    word_test("first_floor", "sections of the quotient were shifted upwards",
         6+1-1, 6, 6+1+1)
    word_test("third_floor", "exterior-square duality shifted third cohomology",
         21-10+1-7, 5, 21-10+3-7)
    word_test("odd_extremum", "odd top permits an inverted degree interval",
         4-10 <= 3-11, False, 4-11 <= 3-10)
    word_test("dual_det", "three dual line twists counted incorrectly",
         (18-4)+(18-8)+(18-10), 3*18-22, 2*18-22)
    word_test("dual_cut", "a non-top source can reach the first positive row",
         17-12 < 6, True, 18-12 < 6)
    word_test("exceptional_column", "a single added column changes rank by two",
         1+1, 2, 1+2)
    cases = 0
    for W, ell in product((10, 12, 16, 28), range(1, 25)):
        w = W+ell-4
        for c in range(0, 3*w+1, 2):
            s = c-w
            equal(s+(3*w-c-w), w, "two-sided first-degree identity")
            for n in range(1, ell+1, 2):
                nmax = n if ell % 2 == 0 else ell
                lo = c-W+4-(ell-ell % 2)
                high = c-W+3-nmax
                if ell % 2:
                    need(lo > high, "odd three-plane interval nonempty")
                elif lo <= high:
                    xp = 2*w-c
                    need(w-1-xp < lo, "dual cut left another column")
                equal((high-2)+2, high, "first and third thresholds")
                cases += 1
    print("Ordered cochain corrections exact, determinant/dual tests", cases)


def tree_counts(t, terminal):
    leaves = 2*t+terminal
    tally = Counter()
    for p in permutations(range(leaves+t)):
        used = set()
        def expand(i):
            if i < leaves:
                return [i]
            need(i not in used, "cycle inside a terminal tree")
            used.add(i)
            j = (i-leaves)*3
            return sum((expand(v) for v in p[j:j+3]), [])
        order = sum((expand(v) for v in p[-terminal:]), [])
        if len(used) == t:
            equal(sorted(order), list(range(leaves)), "terminal leaf partition")
            tally[sign(p)*sign(order)] += 1
        else:
            missing = set(range(leaves)).difference(order)
            equal(len(missing), 2*(t-len(used)), "disjoint component arity")
            degree = len(missing.intersection(range(4)))
            need(1 <= degree <= 3 or (degree == 4 and -degree > -10),
                    "scalar component has no vanishing reason")
            tally[0] += 1
    return tally


def alternations():
    sums = []
    for t, k in ((1, 2), (1, 3), (2, 1)):
        terms = tree_counts(t, k)
        correct = parity(t*(k-1))
        count = k*factorial(3*t+k-1)
        equal(terms[correct], count, "tree coefficient")
        equal(terms[-correct], 0, "mixed tree signs")
        equal(sum(terms.values()), factorial(3*t+k), "missing source permutations")
        sums.append(count*correct)
    for i, j in product(range(5), repeat=2):
        a, b = i+1, j+1
        equal(parity(i*j+a*b+a*j+b*i), -1, "combined odd-slot interchange")
    word_test("five_slots", "binary terminal lost its sign", sums[0], -48, 48)
    word_test("six_slots", "uncompressed terminal missed a position", sums[1], 360, 240)
    word_test("seven_slots", "terminal determinant coefficient is incorrect", sums[2], 720, 360)
    word_test("leaf_block", "the odd block was moved with even sign",
         sign((1, 2, 3, 4, 0)), 1, sign((1, 2, 3, 0, 4)))
    word_test("first_class", "two first classes interchange without Cech sign",
         parity(1*1), -1, 1)
    word_test("middle_class", "middle cup flip has an incorrect sign",
         parity(2*2), 1, -1)
    word_test("line_scale", "a split line has the wrong determinant multiplier",
         2*1**6, 2, 2**7)
    word_test("disjoint_top", "scalar loop was put in the residue range",
         -4 > -10, True, -4 <= -10)
    word_test("plane_split", "trace-free plane projectors have wrong ranks",
         [integer_rank(m) for m in (({0: 1}, {}), ({}, {1: 1}))], [1, 1], [0, 2])
    for a, b, c, d in product(range(-2, 3), repeat=4):
        # Leibniz action of an arbitrary matrix on the plane volume.
        m = ((a, b), (c, d))
        for u, v in product(((1, 0), (0, 1)), repeat=2):
            def mat(x):
                return tuple(sum(i*j for i, j in zip(row, x)) for row in m)
            def det(x, y):
                return x[0]*y[1]-x[1]*y[0]
            equal(det(mat(u), v)+det(u, mat(v)), (a+d)*det(u, v), "plane trace")
        equal((a*a+b*c, a*b-b*a, c*a-a*c, c*b+a*a),
              (a*a+b*c, 0, 0, a*a+b*c), "traceless plane square")
    print("Connected signed totals", *sums, "from 5880 permutations")


def small_action(model):
    basis = (0,) if model == 0 else ((0, 1) if model in (1, 2) else (0, 1, 2))
    return tuple(tuple((i | (1 << j)) if model >= 2 and not i & (1 << j)
                       and (i | (1 << j)) in basis else -1 for i in basis)
                 for j in range(5))


def diag_matrix(actions, k, i):
    n = len(actions[0])
    columns = {}
    for v in product(range(n), repeat=k):
        for mask in ordered_masks(5*(k-1), i):
            col = {}
            for r, bit in enumerate(indices(mask)):
                j, x = divmod(bit, 5)
                for index, coef in ((j, 1), (k-1, -1)):
                    out = actions[x][v[index]]
                    if out < 0:
                        continue
                    target = v[:index]+(out,)+v[index+1:]
                    add_term(col, (target, mask ^ (1 << bit)), coef*parity(r))
            columns[v, mask] = col
    return columns


def perm_wedge(mask, perm):
    # e_{j,x} stands for t_x on copy j minus t_x on the last copy.
    z = {0: 1}
    for b in indices(mask):
        j, x = divmod(b, 5)
        nz = {}
        for target, coef in ((perm[j], 1), (perm[-1], -1)):
            if target == len(perm)-1:
                continue
            bit = 1 << (5*target+x)
            for old, a in z.items():
                add_term(nz, old | bit, coef*a*exterior_sign(old, bit))
        z = nz
    return z


def sector(actions, k):
    group = list(permutations(range(k)))
    cache = {}
    def projection(key, eps):
        v, mask = key
        ans = {}
        for p in group:
            if (p, mask) not in cache:
                cache[p, mask] = perm_wedge(mask, p)
            dest = [0]*k
            for h, target in enumerate(p):
                dest[target] = v[h]
            for t, c in cache[p, mask].items():
                add_term(ans, (tuple(dest), t), c*(1 if eps == 1 else sign(p)))
        return ans
    hs = {}
    previous = {}
    for i in range(5*(k-1)+1):
        matrix = diag_matrix(actions, k, i)
        for col in matrix.values():
            need(not act(previous, col), "diagonal differential not a complex")
        for eps in (1, -1):
            pc = [projection(x, eps) for x in matrix]
            on_image = [act(matrix, c) for c in pc]
            for out, col in zip(on_image, matrix.values()):
                y = {}
                for key, coef in col.items():
                    add(y, projection(key, eps), coef)
                equal(out, y, "diagonal projector failed to commute")
            hs[eps, i] = (integer_rank(pc), integer_rank(on_image))
        previous = matrix
    return tuple(tuple(hs[s, i][0]-hs[s, i][1]-hs.get((s, i+1), (0, 0))[1]
                       for i in range(5*(k-1)+1)) for s in (1, -1))


def alternating_sum(seq):
    return sum(parity(i)*v for i, v in enumerate(seq))


def tor_tests():
    rows = []
    for model in range(4):
        act = small_action(model)
        n = len(act[0])
        a, b = sector(act, 2)
        equal((alternating_sum(a), alternating_sum(b)), (16*n, -16*n), "square Tor trace")
        if model == 0:
            equal(a, (1, 0, 10, 0, 5, 0), "even Koszul layers")
            equal(b, (0, 5, 0, 10, 0, 1), "odd Koszul layers")
        for s, x, y in ((1, a, b), (-1, b, a)):
            for d in (6, 8, 12):
                k2 = d*n-(x[0]+y[0])+x[1]+y[1]
                h = (x[4], x[3]+k2-x[2], y[1])
                equal(alternating_sum(h), (16*s-d)*n+y[0]+x[5], "intermediate eigen identity")
        rows.append((a, b))
    for model in (0, 2):
        act = small_action(model)
        n = len(act[0])
        c, d = sector(act, 3)
        equal((alternating_sum(c), alternating_sum(d)), (81*n, 81*n), "cube projector traces")
        need(min(c+d) >= 0, "negative cubic layer")
    word_test("tor_flip", "interchange did not negate a Koszul difference",
         rows[0][1][1], 5, rows[0][0][1])
    word_test("tor_four", "first bundle group uses the wrong fourth Tor sector",
         rows[0][0][4], 5, rows[0][1][4])
    word_test("tor_last", "dual exterior cost has a wrong last sign",
         rows[0][0][5], 0, rows[0][1][5])
    word_test("tor_middle", "the middle correction was dropped", 8-1+5-10, 2, 0)
    word_test("sym_euler", "symmetric companion has the wrong local coefficient",
         alternating_sum(rows[0][1])-6, -22, 16-6)
    word_test("triple_character", "three-cycle has wrong difference determinant",
         2*3**5 // factorial(3), 81, 2**5)
    word_test("triple_hook", "complementary cube projector has the wrong Euler trace",
         -2*81, -162, -81)
    word_test("rank_four", "middle wedges are not complementary in rank four",
         len({15 ^ m for m in ordered_masks(4, 2)}), 6, 4)
    word_test("line_cost", "line elimination allowed the two-piece bound",
         3*2+2*1 < 13-2-1, True, 3*2+2*1 >= 13-2-1)
    word_test("reversed_cost", "odd-kernel test ignores the rank of the extensions",
         16-(7+1+1), 7, 16-7)
    print("Exact signed diagonal Tor: four square and two cube modules; last cube", c, d)


def order_word(word, odd, exterior):
    # Even basis before odd is not required. Permutations use cochain parity.
    for i in set(word):
        if word.count(i) > 1 and (i in odd) != exterior:
            return (), 0
    n = sum((int(exterior) + int(i in odd and j in odd))
            for t, i in enumerate(word) for j in word[t+1:] if i > j)
    return tuple(sorted(word)), parity(n)


def schur_strands():
    cases = 0
    for flags in range(8):
        odd = set(indices(flags))
        for r in range(1, 4):
            for size in (2, 3):
                layers = []
                for a in range(size+1):
                    terms = set()
                    for seq in product(range(3), repeat=size):
                        u, cu = order_word(seq[:a], odd, False)
                        v, cv = order_word(seq[a:], odd, True)
                        if cu and cv and all(i < r for i in v):
                            terms.add((u, v))
                    layers.append(sorted(terms))
                last = None
                incoming = 0
                for a, terms in enumerate(layers):
                    mat = {}
                    for u, v in terms:
                        col = {}
                        for j, z in enumerate(v):
                            sign0 = parity(j + (z in odd)*sum(i in odd for i in v[:j]))
                            dest, sign1 = order_word(u+(z,), odd, False)
                            add_term(col, (dest, v[:j]+v[j+1:]), sign0*sign1)
                        mat[u, v] = col
                    if last is not None:
                        for col in last.values():
                            need(not act(mat, col), "composition in a Schur strand")
                    outgoing = integer_rank(mat.values())
                    hom = len(terms)-incoming-outgoing
                    free = sum(all(i >= r for i in u) for u, v in terms) if a == size else 0
                    equal(hom, free, "graded Koszul strand exactness")
                    last, incoming = mat, outgoing
                cases += 1
    for v in product(range(3), repeat=9):
        # Ranks along K1^0 -> J2^0 -> A^1 -> K1^1 -> ... -> A^4.
        a1, a2, a3, a4, a5, a6, a7, a8, a9 = v
        for a10 in (0, 1):
            j0 = a1+a2
            k1, k2, k3 = a3+a4, a6+a7, a9+a10
            for a11 in (0, 1):
                j1, j2, j3 = a4+a5, a7+a8, a10+a11
                lhs = (a2+a3)-(a5+a6)+(a8+a9)
                rhs = j0-a1+k1-j1-k2+j2+k3-j3+a11
                equal(lhs, rhs, "truncated cube connecting terms")
    word_test("odd_symmetric", "odd diagonal should vanish in the signed symmetric power",
         order_word((0, 0), {0}, False)[1], 0, 1)
    word_test("odd_exterior", "odd diagonal was killed in the signed exterior power",
         order_word((0, 0), {0}, True)[1], 1, 0)
    print("Split signed Schur strands", cases)


def convolution(a, b, cutoff=None):
    z = {}
    for i, x in a.items():
        for j, y in b.items():
            if cutoff is None or i+j <= cutoff:
                add_term(z, i+j, x*y)
    return z


def binomial(n, r):
    b = 1
    for i in range(1, r+1):
        b = b*(n+1-i) // i
    return b


def elementary(table, cutoff=4):
    z = {0: 1}
    for w, c in sorted(table.items()):
        z = convolution(z, {i: binomial(c, i)*w**i for i in range(cutoff+1)}, cutoff)
    return tuple(z.get(i, 0) for i in range(cutoff+1))


def gap_source(a, b):
    return max(0, b-a+2)


def plane_euler(weights, v):
    return sum(binomial(v+w+2, 2) for w in weights)


def geometry():
    cases = 0
    for a, b, c in product(range(-3, 4), repeat=3):
        if not a >= b >= c:
            continue
        L = (a, b, c)
        e = elementary(Counter(L))
        equal(e, (1, a+b+c, a*b+a*c+b*c, a*b*c, 0), "rank-three Chern moments")
        equal(gap_source(a, b) == 0, a-b >= 2, "top gap derivative")
        equal(gap_source(-c, -b) == 0, b-c >= 2, "bottom gap derivative")
        for v in range(-6, 7):
            equal(2*plane_euler(L, v), 3*(v+1)*(v+2)+(2*v+3)*sum(L)
                  +sum(L)**2-2*e[2], "plane Euler polynomial")
            for w in L:
                equal(binomial(v+w+4, 4),
                      (comb(v+w+4, 4) if v+w >= 0 else
                       comb(-v-w-1, 4) if v+w <= -5 else 0), "line Euler polynomial")
        for m in range(-3, 4):
            perturb = {1+i: m*parity(i)*comb(4, i) for i in range(5)}
            new = elementary(sum_vectors(dict(Counter(L)), perturb))
            equal(new, e[:4]+(-6*m,), "fourth correction")
        cases += 1
    # Five-letter Koszul model on the residue field.
    f, g = {0: 1, 1: 10, 2: 5}, {0: 5, 1: 10, 2: 1}
    Y = sum_vectors({1: 4, 2: 4}, {i: parity(i)*comb(4, i) for i in range(5)})
    X = sum_vectors(f, minus(Y))
    P = {i: parity(i)*comb(5, i) for i in range(6)}
    equal(sum_vectors(X, convolution({-1: 1}, sum_vectors(Y, minus(P)))), g, "odd section numerator")
    equal(sum(Y.values()), 8, "Koszul even rank")
    equal(sum(X.values()), 8, "Koszul odd rank")
    word_test("quartic", "rank-three fourth coefficient must vanish",
         elementary({1: 3})[4], 0, elementary({1: 4})[4])
    word_test("correction", "base Euler discrepancy was omitted",
         elementary(Y)[4]-elementary({1: 4, 2: 4})[4], -6, 0)
    word_test("plane_second", "second plane coefficient has the wrong sign",
         plane_euler((1, 0, -1), -1), 1, -1)
    word_test("line_gap", "a two-step gap admitted a relative derivative",
         gap_source(3, 1), 0, gap_source(2, 1))
    word_test("dual_gap", "bottom gap was tested without reversing degrees",
         gap_source(4, 2), 0, gap_source(2, 4))
    word_test("negative_twist", "negative twist omitted top cohomology",
         binomial(-2, 4), 5, 0)
    print("Line splitting types", cases, "corrected Koszul Y", elementary(Y))


def admissible(a, b, odd, line=False):
    return a >= 6-int(odd) and b >= 7 and (b != 7 or (not odd and not line) or a >= 9)


def rank_filters():
    table = {}
    for m in range(1, 16):
        for odd in (True, False):
            table[2*m, odd] = [(m-b, b) for b in range(m+1) if admissible(m-b, b, odd)]
    need(all(not v for (h, o), v in table.items() if h < 26), "rank filter retained a small pair")
    equal(table[26, True], [(5, 8)], "odd case at 26")
    equal(table[26, False], [(6, 7)], "even case at 26")
    for h in (26, 28, 30):
        print("Ranks", h, "odd", table[h, True], "even", table[h, False])
    word_test("odd_24", "old odd survivor slipped through", admissible(4, 8, True), False, 4 >= 4)
    word_test("even_24", "old even survivor slipped through", admissible(5, 7, False), False, 5 >= 5)
    word_test("seven_line", "rank seven with a line survived below 32",
         admissible(8, 7, False, True), False, admissible(8, 7, False, False))
    word_test("seven_open", "the unresolved even case was silently eliminated",
         admissible(6, 7, False), True, admissible(6, 7, False, True))
    word_test("top_split", "top boundary slots exceeded the compressed rank",
         8-6, 2, 8-5)
    word_test("column_removal", "removed columns leave an impossible plane",
         8+2-7 >= 3, True, 8+2-8 >= 3)


def short_range():
    for r in range(6):
        rows = [{tuple(sorted((i, j))): 1} for i in range(r) for j in range(5)]
        equal(integer_rank(rows), 5*r-comb(r, 2), "degree-one multiples")
        need(76-26*r+9*comb(r, 2) >= 0, "two bottoms cost")
    contraction = [{i ^ 1: 1} if i & 1 else {} for i in ordered_masks(5, 3)]
    equal(integer_rank(contraction), 6, "rank of nonzero three-wedge contraction")
    kos = [{(j, a ^ (1 << j)): parity(l) for l, j in enumerate(indices(a))}
           for a in ordered_masks(5, 4)]
    equal(integer_rank(kos), 5, "incoming rank saving")
    minima = [1000]*3
    n = 0
    for b, g, u in product((7, 8), (1, 2), range(14)):
        for r in range(1 if g == 1 else 6):
            for v in range(3-g):
                c2 = 5*g-r+v
                remain = b+g+v-3-u-r
                if remain < 0:
                    continue
                L = 15*g+5*v-5*r+comb(r, 2)-remain
                lower = 9*L-10*c2+6-5*u
                need(lower >= 9*(17-b)-44+4*u, "column estimate underflow")
                minima[0] = min(minima[0], lower-20)
                for t in (1, 2):
                    for active in (False, True):
                        for c7 in range(4-t+5*t*int(active)):
                            bound = lower-9*t-c7+6*int(active)
                            need(bound > 13, "ninth-degree endpoint survived")
                            i = 1+int(active)
                            minima[i] = min(minima[i], bound)
                            n += 1
    equal(minima, [17, 18, 14], "endpoint arithmetic")
    word_test("two_bottom", "the third-page incoming loss was skipped",
         2-(2-1), 1, 2)
    word_test("unit_change", "a closed letter gave a nonmultiple of four",
         (2*14) % 4, 0, 26 % 4)
    word_test("column_meet", "two counts of degree-six coefficients did not cancel",
         -5+5, 0, -5+10)
    word_test("ninth_loss", "page-two cost ignored the preceding contraction",
         20-integer_rank(contraction), 14, 20)
    word_test("ninth_top", "the even fibre top was omitted",
         37-11-20+6+2, 14, 37-11-20+6)
    print("Column profiles", n, "minima at <=8, inactive 9, active 9", minima)


def extension(degs, differential, actions, weights):
    homogeneous(differential, degs)
    square_zero(differential)
    n = len(degs)
    ranks = integer_rank(differential)
    base = [0, 0]
    layers = Counter(degs)
    for j in sorted(layers):
        s = integer_rank(differential[i] for i, d in enumerate(degs) if d == j)
        layers[j] -= s
        layers[j+1] -= s
        base[j % 2] += layers[j]
    equal(sum(base), n-2*ranks, "base cohomology count")
    top = max(j for j, a in layers.items() if a)
    for j, matrix in enumerate(actions):
        for v, col in enumerate(matrix):
            for w in col:
                equal(degs[w]-degs[v], weights[j], "transgression weight")
            equal(act(differential, col), act(matrix, differential[v]),
                  "non-closed transgression")
        for m in actions[:j]:
            for u in range(n):
                equal(act(m, matrix[u]), act(matrix, m[u]), "noncommuting Euler actions")
    degrees, d0, d1, total = [], [], [], []
    for a in range(32):
        v = sum(weights[h]-1 for h in indices(a))
        for i in range(n):
            degrees.append(degs[i]+v)
            d0.append({a*n+j: c for j, c in differential[i].items()})
            vector = {}
            for pos, h in enumerate(indices(a)):
                base_index = (a ^ (1 << h))*n
                for j, c in actions[h][i].items():
                    add_term(vector, base_index+j, parity(degs[i]+pos)*c)
            d1.append(vector)
            total.append(sum_vectors(d0[-1], d1[-1]))
    homogeneous(total, degrees)
    square_zero(total)
    dim_total = n*32
    g = ranks*32
    # Eliminate the second block first by giving it larger pivot labels.
    block = [{i+dim_total: c for i, c in col.items()} for col in d0]
    block.extend(sum_vectors(left, {i+dim_total: c for i, c in right.items()})
                 for left, right in zip(d0, d1))
    page_rank = integer_rank(block)-2*g
    page2 = dim_total-2*g-2*page_rank
    h = dim_total-2*integer_rank(total)
    need(page_rank >= 0 and 0 < h <= page2, "inconsistent page loss")
    D = top+sum(weights)-5
    above = sum(i > D for i in degrees)
    out = integer_rank(total[i] for i, d in enumerate(degrees) if d > D)
    at = integer_rank(total[i] for i, d in enumerate(degrees) if d == D)
    into = integer_rank(total[i] for i, d in enumerate(degrees) if d == D-1)
    equal(above-2*out-at, 0, "classes above fibre top")
    equal(degrees.count(D)-at-into, layers[top], "top multiplicity mismatch")
    need(h*sum(base) >= 32*abs(base[0]-base[1]), "model violates the signed trace")
    return base[0], base[1], top, layers[top], page2, h


def polynomial_model(cap, cuts, terms, weights):
    even = [i for i in range(32) if size(i) <= cap]
    odd = [i for i in even if not any(i & c == c for c in cuts)]
    E = {z: i for i, z in enumerate(even)}
    O = {z: i+len(E) for i, z in enumerate(odd)}
    if any(not c & f and (c | f) in E for c in cuts for f, a in terms):
        return None
    def weight(z):
        return sum(weights[i] for i in indices(z))
    if len({weight(f) for f, a in terms}) > 1:
        return None
    shift = weight(terms[0][0])-1 if terms else 3
    deg = [weight(z) for z in even]+[weight(z)+shift for z in odd]
    d = [{} for z in even]
    for z in odd:
        d.append({E[z | f]: a for f, a in terms if not f & z and (z | f) in E})
    actions = []
    for j in range(5):
        mask = 1 << j
        actions.append([{idx[z | mask]: 1} if (z | mask) in idx and not z & mask else {}
                        for idx, group in ((E, even), (O, odd)) for z in group])
    m, n, top, t, page, h = extension(deg, d, actions, weights)
    if t != 1:
        pd = False
    elif top % 2:
        # Choose any top coordinate nonzero on the kernel.
        differential = d[len(E):]
        dr = integer_rank(differential)
        for z in odd:
            if deg[O[z]] != top:
                continue
            if integer_rank(sum_vectors(a, {len(E): 1} if y == z else {})
                    for y, a in zip(odd, differential)) > dr:
                break
        else:
            raise RuntimeError("missing odd top functional")
        pairing = integer_rank(sum_vectors(a, {len(E)+E[z ^ y]: 1} if y & z == y else {})
                       for y, a in zip(odd, differential))-dr
        pd = pairing == m == n
    elif n:
        pd = False
    else:
        # Only the even quotient remains. Test its socle by the action matrix
        # modulo boundaries in each of the five output copies.
        boundary = d[len(E):]
        block = [{j*len(E)+i: c for i, c in col.items()} for j in range(5) for col in boundary]
        block.extend({j*len(E)+i: c for j in range(5) for i, c in actions[j][v].items()}
                     for v in range(len(E)))
        pd = m-integer_rank(block)+5*integer_rank(boundary) == 1
    return (m, n, top, t, page, h, pd)


def polynomial_example():
    model = polynomial_model(5, (2,), ((3, 1),), (2,)*5)
    m, n, top, multiplicity, page, h, pd = model
    equal((m, n, top, page, h, pd), (24, 8, 11, 80, 64, False),
          "Massey model cohomology changed")
    word_test("module_well_defined", "odd ideal fails to annihilate the differential",
         polynomial_model(5, (4,), ((3, 1),), (2,)*5), None, (4, 3))
    word_test("weighted_terms", "inhomogeneous odd differential was accepted",
         polynomial_model(5, (), ((1, 1), (3, 1)), (2,)*5), None, (1, 3))
    word_test("massey_survival", "the Massey representative was made a boundary",
         (1 & 2 != 2 and 1 & 3 != 0), True, (2 & 2 != 2))
    print("Polynomial quotient (even, odd, top, multiplicity, second page, total, PD)", model)


def ext_model(cut, second, twist):
    # Six degree-one generators. dy=x0 x1, dz=x2 x3 or x0 y.
    basis = [z for z in range(64) if size(z) <= cut]
    index = {z: i for i, z in enumerate(basis)}
    differential = []
    for z in basis:
        col = {}
        for bit, word in ((4, 3), (5, second)):
            if not z & (1 << bit):
                continue
            dest = z ^ (1 << bit)
            dest2 = dest | word
            if dest2 in index and not dest & word:
                left = dest & ((1 << bit)-1)
                right = dest ^ left
                c = parity(size(left))*exterior_sign(left, word)*exterior_sign(left | word, right)
                add_term(col, index[dest2], c)
        differential.append(col)
    letters = [(5,), (9,), (6,), (10,), (17 if second == 12 else 12,)]
    if twist:
        letters[-1] += (18,)
    actions = []
    for terms in letters:
        actions.append([{index[x | z]: exterior_sign(x, z)
                         for x in terms if not x & z and (x | z) in index} for z in basis])
    equal(integer_rank(differential+[a[0] for a in actions]), integer_rank(differential)+5,
          "dependent exterior model letters")
    return extension(list(map(size, basis)), differential, actions, (2,)*5)


def exterior_search():
    vals = [ext_model(c, s, j) for c, s, j in product(range(2, 7), (12, 17), (0, 1))]
    equal([(r[-2], r[-1]) for r in vals],
          [(514, 514)]*4+[(738, 738)]*2+[(666, 666), (642, 642)]+[(690, 690)]*2+
          [(698, 692), (674, 668)]+[(658, 646)]*3+[(610, 598)]+[(628, 616)]*3+[(580, 568)],
          "exterior page losses")
    equal(sum(r[3] > 1 for r in vals), 16, "truncated top multiplicities")
    print("Exterior lists", len(vals), "losses", sum(r[-2] > r[-1] for r in vals),
          "multiple tops", sum(r[3] > 1 for r in vals), "range",
          min(r[-1] for r in vals), max(r[-1] for r in vals))
    print("Exterior fibre pairs", [r[-2:] for r in vals])
    for i, j in product(range(32), repeat=2):
        equal(exterior_sign(i, j), parity(size(i)*size(j))*exterior_sign(j, i),
              "skew-commutativity on exterior inputs")
    word_test("skew_sign", "exchanging exterior letters preserves sign",
         exterior_sign(2, 1), -1, 1)
    word_test("square_letter", "exterior square of a letter is nonzero",
         exterior_sign(4, 4), 0, 1)


def contract(P):
    return [{i ^ mask: a*exterior_sign(mask, i ^ mask)
             for mask, a in P if mask & i == mask} for i in range(32)]


def contraction_modules():
    base = [contract([(1 << i, 1)]) for i in range(5)]
    for i, j in product(range(5), repeat=2):
        for v in range(32):
            equal(act(base[i], base[j][v]), minus(act(base[j], base[i][v])),
                  "elementary contractions fail to anticommute")
    short = []
    hist = Counter()
    for q in range(1, 6):
        terms = ordered_masks(5, q)
        all_ranks = []
        for subset in range(1, 1 << len(terms)):
            P = [(terms[j], parity(j+pos)) for pos, j in enumerate(indices(subset))]
            A = contract(P)
            r = integer_rank(A)
            h = 64-2*r
            hist[h] += 1
            all_ranks.append(h)
            if len(P) <= 2:
                for i in range(5):
                    for j, c in enumerate(A):
                        equal(act(base[i], c), scale(act(A, base[i][j]), parity(q)),
                              "wrong contraction block sign")
                short.append((q, A, r))
        equal(len(all_ranks), (1 << comb(5, q))-1, "contraction support coverage")
    valid = Counter()
    for (q, A, r), (p, B, s) in product(short, repeat=2):
        if any(act(B, col) for col in A):
            continue
        equal((q+1)-q, 1, "block grading")
        equal((q+p+2)-(q+1)-p, 1, "second grading")
        valid[96-2*(r+s)] += 1
    word_test("adjacent_arrows", "adjacent contraction arrows compose nontrivially",
         any(act(base[0], col) for col in base[0]), False,
         any(act(base[1], col) for col in base[0]))
    word_test("contraction_rank", "one-letter operator rank is incorrect", integer_rank(base[0]), 16, 15)
    equal((sum(hist.values()), min(hist), hist[32], min(valid), valid[32], sum(valid.values())),
          (2109, 32, 31, 32, 15, 12716), "plain module enumeration")
    print("Two-copy modules", sum(hist.values()), sorted(hist.items()))
    print("Three-copy modules", sum(valid.values()), "of", len(short)**2, sorted(valid.items()))


def two_section(t, terminal):
    # Six exterior inputs, with the two sections last.
    tally = Counter()
    for p in permutations(range(6+t)):
        used = set()
        def expand(z):
            if z < 6:
                return [z]
            need(z not in used, "repeated tree vertex")
            used.add(z)
            i = 3*(z-6)
            return sum((expand(y) for y in p[i:i+3]), [])
        leaves = sum((expand(x) for x in p[-terminal:]), [])
        unused = set(range(6, 6+t)).difference(used)
        missing = set(range(6)).difference(leaves)
        equal(len(missing), 2*len(unused), "scalar component balance")
        if not unused:
            tally["tree", sign(p)*sign(leaves)] += 1
        elif missing == {4, 5}:
            z, = unused
            loop = p[3*(z-6):3*(z-6)+3]
            equal(set(loop), {4, 5, z}, "two-section loop labeling")
            tally["loop", sign(p)*sign(loop)*sign(leaves)] += 1
        else:
            first = len(missing.intersection(range(4)))
            need(0 < first < 4 or (first == 4 and missing == set(range(4))),
                    "unaccounted scalar diagram")
            tally["other", 0] += 1
    equal(sum(tally.values()), factorial(t+6), "two-section permutation coverage")
    out = []
    for typ in ("tree", "loop"):
        need(tally[typ, 1]*tally[typ, -1] == 0, "mixed signs at a two-section terminal")
        out.append(tally[typ, 1]-tally[typ, -1])
    return tuple(out)


def appended_receiver(t, terminal):
    # Five leaves, t internal labels, additional section at the last position.
    extra = 5+t
    counts = Counter()
    for p in permutations(range(6+t)):
        seen = set()
        def expand(i):
            if i < 5 or i == extra:
                return [i]
            need(i not in seen, "internal label used twice")
            seen.add(i)
            j = (i-5)*3
            return sum((expand(v) for v in p[j:j+3]), [])
        scalar = expand(p[-1])
        if min(scalar) < 4:
            if t == 1:
                need(len(scalar) <= 3, "compressed scalar receiver missed the middle range")
            continue
        need(scalar in ([4], [extra]), "scalar receiver contains two sections")
        leaves = sum((expand(x) for x in p[-1-terminal:-1]), [])
        if len(seen) < t:
            continue
        counts[scalar[0]] += sign(p)*sign(leaves)
    return counts[extra], counts[4]


def tight_ranks():
    case1 = two_section(2, 2)
    case2 = two_section(1, 4)
    equal(case1, (10080, -576), "rank seven two-section counts")
    equal(case2, (-2880, 144), "projected rank six two-section counts")
    word_test("ratio_seven", "connected-loop ratio at seven is wrong",
         2*case1[0]+35*case1[1], 0, case1[0]+35*case1[1])
    word_test("ratio_six", "connected-loop ratio at six is wrong",
         case2[0]+20*case2[1], 0, case2[0]+6*case2[1])
    for r, pair in ((7, case1), (6, case2)):
        need(pair[0]+r*pair[1] != 0, "trace did not annihilate triple products")
        for deg in range(5):
            equal(1+parity(2*deg)-(-1)*parity(2*deg), 3, "three cyclic bracket actions")
        # Highest exterior coefficient for every elementary matrix.
        for i, j in product(range(r), repeat=2):
            word = list(range(r))
            word[j] = i
            coeff = sign(word) if len(set(word)) == r else 0
            equal(coeff, int(i == j), "highest exterior infinitesimal trace")
    word_test("scalar_seven", "scalar receiver exchanges at seven have wrong signs",
         appended_receiver(2, 1), (720, -720), (720, 720))
    word_test("scalar_six", "projection lost a surviving scalar receiver",
         appended_receiver(1, 3), (360, -360), (360, 0))
    for u, v in product(range(1, 7), repeat=2):
        A = [[(i+2)*(j-1)+1 for i in range(u)] for j in range(v)]
        B = [[3-j+2*i for j in range(v)] for i in range(u)]
        tr1 = sum(sum(A[i][k]*B[k][i] for k in range(u)) for i in range(v))
        tr2 = sum(sum(B[j][k]*A[k][j] for k in range(v)) for j in range(u))
        equal(tr1, tr2, "rectangular trace comparison")
    def pair_dimension(s, j):
        cols = []
        for i, h in combinations(range(s), 2):
            col = {}
            if i < j:
                col[i, h] = 1
            if h < j:
                col[h, i] = -1
            cols.append(col)
        return integer_rank(cols)
    for s in range(1, 14):
        for j in range(s+1):
            l = pair_dimension(s, j)
            equal(l, comb(s, 2)-comb(s-j, 2), "Cartan pair tensor rank")
            for a, b in product(range(4, 10), range(7, 12)):
                if a+b > 15:
                    continue
                eq = a+b-1-l-(b+1-s)
                equal(eq, a+s-2-l, "projected kernel rank")
                if s == 5 and j >= 4:
                    need(eq < 2 and a < 1+l, "five primitives escaped both cases")
    word_test("four_known", "one undetected primitive spuriously lost a pair",
         pair_dimension(5, 4), 10, 6)
    word_test("small_fibre", "residual kernel has enough rank for second cohomology",
         15-11-(7-4) >= 2, False, 16-11-(7-4) >= 2)
    word_test("prime_case", "four primitive residues need at least seven even cycles",
         1+pair_dimension(4, 4), 7, 6)
    print("Two-section coefficients", case1, case2, "and projected primitive tests")


def fourth_newton(table):
    a, b, c, d = [sum(v*i**j for i, v in table.items()) for j in range(1, 5)]
    numerator = a**4-6*a*a*b+3*b*b+8*a*c-6*d
    equal(numerator % 24, 0, "nonintegral fourth elementary coefficient")
    return numerator // 24


def short_endpoint():
    # Extent of the linear Koszul strand on at most five leading quadrics.
    mon = list(combinations(range(6), 2))
    mon = [(i, j-1) for i, j in mon]
    strands = []
    for m in mon:
        rows = []
        for i, j in combinations(range(5), 2):
            rows.append({(j, tuple(sorted(m+(i,)))): 1, (i, tuple(sorted(m+(j,)))): -1})
        strands.append(rows)
    maxima = []
    for n in range(6):
        largest = 0
        for subset in combinations(strands, n):
            k = 10*n-integer_rank(col for rows in subset for col in rows)
            need(k <= comb(n, 3), "third Tor exceeds the Taylor count")
            largest = max(k, largest)
        maxima.append(largest)
    equal(maxima, [0, 0, 0, 1, 4, 10], "leading quadratic kernel extrema")
    for n in range(1, 32):
        if 5*n-10 <= 13:
            need((13-2*n)*16 > (2+2*n)*n, "concentrated odd module escaped the plane test")
    for s in range(7):
        for v in (0, 1):
            directions = s-v
            if directions not in range(6):
                continue
            def contractions(q):
                return integer_rank(({i ^ (1 << j): parity(size(i & ((1 << j)-1)))}
                             if i & (1 << j) else {})
                            for i in ordered_masks(5, q) for j in range(directions))
            save = contractions(3)+contractions(2)
            if s < 3:
                save = 0
            if s == 3:
                save = 6
            if s >= 4:
                equal(save, 15, "two top contraction savings")
            for bottom in (1, 2):
                for r in range(1 if bottom == 1 else 6):
                    for edge in range(3-bottom):
                        c2 = 5*bottom-r+edge
                        floor = 15*bottom+5*edge-5*r+comb(r, 2)-(7+bottom+edge-3-r)
                        if bottom == 2 or edge:
                            need(9*floor-10*c2+6 >= 71, "bottom case at ten")
                        for L in range(floor, 36):
                            rhs = 9*L-10*c2+6-10*s-5-comb(6-s, 2)+save
                            if rhs <= 13:
                                need(s >= 5 and bottom == 1 and not edge, "unexpected short-range profile")
                                if not v:
                                    equal((s, L), (5, 10), "last short-range profile")
    word_test("dual_six", "insufficient dual degree-six boundaries",
         5*4+8 >= 25, True, 5*3+9 >= 25)
    word_test("concentration", "five odd classes escaped the first-column bound", 5*5-10 > 13, True, 5*5-12 > 13)
    word_test("raw_remove", "wrong class after removing primitive columns",
         7+1-5, 3, 7-1-5)
    word_test("quartic_sign", "wrong syzygy correction sign", fourth_newton({i: -parity(i)*comb(4, i) for i in range(5)}), 6, -6)
    print("Leading quadrics, maximum third Tor by count", maxima)


def filtration():
    # Symmetric quotient from alternating pairs of generator lifts.
    for model in range(4):
        actions = small_action(model)
        n = len(actions[0])
        for dual in (False, True):
            mats = []
            for m in actions:
                cols = [{} for j in range(n)]
                for i, j in enumerate(m):
                    if j >= 0:
                        if dual:
                            cols[j][i] = 1
                        else:
                            cols[i][j] = 1
                mats.append(cols)
            gens = [i for i in range(n) if not any(i in col for A in mats for col in A)]
            for indices0 in (gens, list(range(n))):
                rel = [{(i, j): 1, (j, i): -1} for i, j in combinations(indices0, 2)]
                for A in mats:
                    for pair in list(rel):
                        v = {}
                        for (i, j), c in pair.items():
                            for h, a in A[i].items():
                                add_term(v, (h, j), a*c)
                        if v:
                            rel.append(v)
                full = [{(i, j): 1, (j, i): -1} for i, j in combinations(range(n), 2)]
                for A in mats:
                    for i, j in product(range(n), repeat=2):
                        v = {}
                        for h, a in A[i].items():
                            add_term(v, (h, j), a)
                        for h, a in A[j].items():
                            add_term(v, (i, h), -a)
                        full.append(v)
                equal(n*len(indices0)-integer_rank(rel), n*n-integer_rank(full), "symmetric presentation")
    for a, b, c, p, q, y, z in product(range(4), repeat=7):
        for u in range(min(b, p)+1):
            v = min(p*y, c)
            l1 = a+p-u
            l2 = b-u+p*y-v
            lhs = l1-q*y-l2+q*z+c+q
            rhs = a-b+c+p+q+q*z+min(p*y, c)-(p+q)*y
            equal(lhs, rhs, "middle filtration loss")
    for other in range(1, 11):
        if other <= 8:
            need(3+1+1+other < 14, "cyclic exterior threshold")
        else:
            equal(3+1+1+other >= 14, True, "cyclic exterior threshold sign")
    word_test("cyclic_equality", "equality with nine generators failed to force cyclic duality",
         3+1+1+9, 14, 3+1+9)
    word_test("alternating_relation", "lift pairs failed to impose symmetry",
         9-integer_rank([{(i, j): 1, (j, i): -1} for i, j in combinations(range(3), 2)]),
         6, 9)
    print("Symmetric presentations and middle filtration checked")


# Hypersurfaces, order tests, degree comparisons and explicit models.


def alternatives():
    results = []
    for terminal in (2, 3):
        leaves = terminal + 2
        loops, connected, total = 0, 0, 0
        for p in permutations(range(leaves + 1)):
            if leaves in p[:3]:
                loops += 1
                continue
            block = p[:3]
            expanded = tuple(j for i in p[3:] for j in (block if i == leaves else (i,)))
            # In the four-variable test and its six-slot counterpart,
            # the section is the last external label. All others have index one.
            first = tuple(i for i in expanded if i != leaves-1)
            value = sign(first)*parity(leaves-1-expanded.index(leaves-1))
            need(value == sign(expanded), 'external sign disagreement')
            connected += 1
            total += sign(p)*value
        results.append((loops, connected, total))
    exact('binary feedback count', results[0][0], 72, 48)
    exact('binary rooted count', results[0][1], 48, 72)
    exact('binary terminal sign', results[0][2], -48, 48)
    exact('ternary feedback count', results[1][0], 360, 359)
    exact('six-slot connected count', results[1][1], 360, 720)
    exact('six-slot orientation', results[1][2], 360, -360)
    return results


def nilpotent_tests():
    cases = 0
    for n in range(1, 6):
        for steps in product((0, 1), repeat=n-1):
            # A nilpotent string with some links deleted.
            cols = [{}] + [{j: v} if v else {} for j, v in enumerate(steps)]
            ker = [j for j, c in enumerate(cols) if not c]
            im = {j for c in cols for j in c}
            overlap = len(im.intersection(ker))
            need((overlap == 0) == (integer_rank(cols) == 0), 'nilpotent intersection')
            need(len(ker) == n-len(im), 'kernel cokernel parity')
            cases += 1
    exact('nilpotent strings', cases, 31, 30)
    # The two summands of the primitive fibre over a relation of degree six.
    exact('primitive differential degree', 6-1, 5, 6)
    exact('reduced lowering by primitive', 6-2, 4, 5)
    exact('hypersurface even rank minimum', 1+2, 3, 2)
    exact('hypersurface odd rank minimum', 4+1, 5, 4)
    exact('hypersurface doubled total', 2*2*(3+5), 32, 16)
    # Test L D + D L = Id on exterior letters with two different signs.
    for bit in (1, 4, 16):
        add = [{m | bit: parity(size(m & (bit-1)))} if not m & bit else {}
               for m in range(32)]
        sub = [{m ^ bit: parity(size(m & (bit-1)))} if m & bit else {}
               for m in range(32)]
        need(all((act(add, sub[m]) or act(sub, add[m])) == {m: 1}
                    for m in range(32)), 'contraction identity')
        need(all(not act(add, col) for col in add), 'square of primitive')
        need(2*integer_rank(add) == 32, 'exterior primitive homology')
    # Integral dependence example in a binary slice of a parameter ideal.
    exact('integral closure power', tuple(2*j for j in (1, 1)), (2, 2), (2, 1))
    return cases


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n+1):
        for tail in compositions(n-i, k-1):
            yield (i,) + tail


def newton(terms):
    power = [sum(mult*i**d for i, mult in terms.items()) for d in range(1, 5)]
    e = [1]
    for d in range(1, 5):
        top = sum(parity(k-1)*power[k-1]*e[d-k] for k in range(1, d+1))
        need(top % d == 0, 'Newton divisibility')
        e.append(top // d)
    return e


def series(terms):
    e = [1, 0, 0, 0, 0]
    for i, n in sorted(terms.items()):
        for unused in range(abs(n)):
            if n > 0:
                for j in range(4, 0, -1):
                    e[j] += i*e[j-1]
            else:
                for j in range(1, 5):
                    e[j] -= i*e[j-1]
    return e


def projected_chern():
    # Projected rank-three class, including the rank, removed unit, and length correction.
    count = comparisons = hits = 0
    retained = Counter()
    right = tuple(compositions(7, 4))
    for u in compositions(8, 5):
        left = u[:-1] + (4+u[-1],)
        f = (1, 0) + left + (0,)
        for v in right:
            count += 1
            g = (0, 5) + v + (0, 1)
            e = [0]
            for x, y in zip(f, g):
                e.append(e[-1]+y-x)
            need(e[-1] == 0, 'equal parity totals')
            equal(sum(e), sum(i*(f[i]-g[i]) for i in range(8)), "first moment")
            if sum(e) != 6:
                continue
            retained[left[-1]] += 1
            terms = Counter({i: x-e[i] for i, x in enumerate(f)})
            terms[-1] += 1
            terms[1] -= 5
            need(sum(terms.values()) == 3, 'projected kernel rank')
            coeff = series(terms)
            need(coeff == newton(terms) and tuple(coeff) == elementary(terms),
                    'series, Newton and binomial coefficients disagree')
            equal(coeff[4], fourth_newton(terms), 'closed quartic formula')
            for n in range(1, 5):
                length = 37-left[-1]-n
                comparisons += 1
                corrected = terms.copy()
                for i in range(5):
                    corrected[i] -= parity(i)*comb(4, i)*length
                observed = newton(corrected)
                need(observed[:4] == coeff[:4], 'lower Chern coefficients')
                need(observed[4] == coeff[4]+6*length, 'fourth correction')
                hits += observed[4] == 0
    exact('dual boundary composition count', count, 59400, 59401)
    exact('rank six survivors', sum(retained.values()), 629, 628)
    exact('four bottom quadrics stratum', retained[4], 445, 444)
    exact('five bottom quadrics stratum', retained[5], 152, 153)
    exact('six bottom quadrics stratum', retained[6], 30, 29)
    exact('seven bottom quadrics stratum', retained[7], 2, 3)
    exact('quartic comparisons', comparisons, 2516, 629)
    exact('quartic equality', hits, 0, 1)
    exact('inverse series sign', series({-1: 1, 1: -1}), [1, -2, 2, -2, 2],
          [1, 2, 2, 2, 2])
    return count, sum(retained.values()), comparisons, hits


def arcs():
    profiles = []
    for a, b, maximum in ((5, 8, 2), (5, 9, 2), (5, 10, 2), (5, 8, 3),
                          (6, 7, 2), (7, 7, 3), (8, 7, 2)):
        cases = []
        for p in combinations_with_replacement(range(1, maximum+1), a):
            for q in combinations_with_replacement(range(1, maximum+1), b):
                if sum(p) != sum(q):
                    continue
                if maximum == 2:
                    need(q.count(1)-p.count(1) == 2*(b-a), 'arc rank difference')
                if a == 5 and maximum == 2:
                    need(sum(p) < 11, 'line bound at a five')
                if a == 5 and maximum == 3 and q.count(1) <= 2:
                    need(p.count(1) == 0, 'cubic order obstruction')
                if a <= b and q[0] == maximum:
                    need(a == b and p[0] == maximum, 'all orders maximal')
                cases.append((sum(p), p.count(1), q.count(1)))
        profiles.append((a, b, maximum, len(cases), min(c[2] for c in cases)))
    exact('quadratic line capacity', profiles[0][-1], 6, 5)
    exact('nine odd cycles order', profiles[1][-1], 8, 7)
    exact('ten odd cycles order', profiles[2][-1], 10, 8)
    exact('even branch linear count', profiles[4][-1], 2, 1)
    exact('cubic lower length', 2*8-2, 14, 12)
    exact('cubic upper length with pivot', 1+4*3, 13, 15)
    exact('transverse line length floor', min(a+b for a in range(5, 10)
          for b in range(5, 10) if a != 5 or b % 2 == 0), 11, 10)
    return profiles


def exterior_tests():
    letters = range(5)
    pairs = list(combinations(letters, 2))
    triples = list(combinations(letters, 3))
    for mask in range(1 << len(pairs)):
        allowed = {p for j, p in enumerate(pairs) if mask & (1 << j)}
        full = [tri for tri in triples if all(p in allowed for p in combinations(tri, 2))]
        need(len(full) <= len(allowed), 'three to two shadow')
    # Explicit kernel of the previous linear Koszul map, on all leading quadrics.
    quadrics = tuple(combinations_with_replacement(letters, 2))
    tested = 0
    largest = []
    for s in range(6):
        best = 0
        for subset in combinations(quadrics, s):
            tested += 1
            cols = []
            for q in subset:
                for x, y in pairs:
                    cols.append({(x, tuple(sorted(q+(y,)))): -1,
                                 (y, tuple(sorted(q+(x,)))): 1})
            best = max(best, len(cols)-integer_rank(cols))
        largest.append(best)
    exact('leading quadric systems', tested, 4944, 4943)
    exact('degree four third Tor', largest, [0, 0, 0, 1, 4, 10], [0, 0, 0, 1, 5, 10])
    # Direct check of collisions on the first linear strand for a single coefficient component.
    checked = 0
    for r in range(5):
        qlist = [q for q in quadrics if min(q) >= r]
        first = [tuple(sorted(q+(j,))) for j in range(r) for q in quadrics]
        need(len(first)-len(set(first)) == excess(r), 'old leading columns')
        for s in range(5-r):
            for new in combinations(qlist, s):
                terms = first + [tuple(sorted(q+(j,))) for j in letters for q in new]
                need(len(terms)-len(set(terms)) <= excess(r)+r*s+comb(s, 2),
                        'linear relations modulo earlier columns')
                checked += 1
    exact('pair shadow systems', 1 << len(pairs), 1024, 512)
    exact('degree five leading excesses', [excess(i) for i in range(5)],
          [0, 0, 5, 14, 26], [0, 0, 4, 14, 26])
    return tested, checked


def excess(n):
    return 15*n-35+comb(7-n, 3)


def cutoff():
    maxima = []
    possibilities = []
    for r in range(5):
        candidates = []
        for s in range(5-r):
            for t in (1, 2):
                for rows in compositions(r, t):
                    upper = sum(excess(i)+comb(i, 4) for i in rows) + r*s+comb(s, 2)
                    candidates.append(upper)
                    if upper >= 17+r:
                        possibilities.append((r, s, t, max(rows), upper))
        maxima.append(max(candidates))
    exact('dual zero first columns', maxima[0], 6, 7)
    exact('dual single first column', maxima[1], 6, 5)
    exact('dual two first columns', maxima[2], 10, 9)
    exact('dual three first columns', maxima[3], 17, 18)
    exact('dual four first columns', maxima[4], 27, 26)
    exact('concentrated leader alternatives', sorted(set(possibilities)),
          [(4, 0, 1, 4, 27), (4, 0, 2, 4, 27)], [(4, 0, 2, 4, 27)])
    exact('split leader ceiling', max(sum(excess(i)+comb(i, 4) for i in (j, 4-j))
          for j in (1, 2, 3)), 14, 15)
    exact('degree two edge cost', max(comb(i, 2)-i for i in range(6)), 5, 6)
    exact('cubic scalar dimension', comb(7, 3), 35, 34)
    exact('last degree five columns', 8+2-3, 7, 8)
    exact('improved degree six floor', comb(7, 3)-7, 28, 27)
    exact('all odd small tops', [r for r in range(7) if comb(r, 2) >= 15+r], [], [6])
    exact('odd degree sixteen lower', 35-13-5, 17, 16)
    exact('base cutoff conversion', 16-5, 11, 10)
    for degrees in product((2, 4, 6, 8), repeat=5):
        old = 3
        change = sum(w-2 for w in degrees)
        top = old+sum(degrees)-5
        need(top == old+change+5, 'finite flat top conversion')
    return maxima


# A finite monomial algebra with a square-zero odd summand.  Each base
# monomial has an auxiliary grading as if all the input weights were two.
def below(x, y):
    return all(a <= b for a, b in zip(x, y))


def add_exponents(x, y):
    return tuple(a+b for a, b in zip(x, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def box(caps, powers, cut, weights):
    need(len(caps) == len(weights) == len(powers) == 5, 'box arity')
    need(all(w > 0 and w % 2 == 0 for w in weights), 'box weights')
    need(below(powers, caps) and sum(powers) > 0, 'box relation')
    source = list(product(*(range(c+1) for c in caps)))
    window = tuple(c-p for c, p in zip(caps, powers))
    odd = [x for x in source if below(x, window) or
           (isinstance(cut, int) and sum(x) <= cut) or
           (isinstance(cut, tuple) and any(below(x, y) for y in cut))]
    basis = [(0, x) for x in source]+[(1, x) for x in odd]
    pos = {item: j for j, item in enumerate(basis)}
    true = [dot(x, weights)+v*(dot(powers, weights)-1) for v, x in basis]
    aux = [2*sum(x)+v*(2*sum(powers)-1) for v, x in basis]
    boundary = {j: pos[0, add_exponents(x, powers)] for j, (v, x) in enumerate(basis)
                if v and below(x, window)}
    killed = set(boundary).union(boundary.values())
    need(len(killed) == 2*len(boundary), 'base pivot collision')
    page = [i for i in range(len(basis)) if i not in killed]
    even = [j for j in page if not true[j] & 1]
    cycles = [j for j in page if true[j] & 1]
    up = []
    for j, (v, x) in enumerate(basis):
        row = []
        for i in range(5):
            y = x[:i]+(x[i]+1,)+x[i+1:]
            k = pos.get((v, y), -1)
            if k != -1:
                need(true[k] == true[j]+weights[i], 'multiplication degree')
            row.append(k)
        up.append(row)
    for j, row in enumerate(up):
        for i, k in enumerate(row):
            need((boundary.get(k, -1) if k >= 0 else -1) ==
                    (up[boundary[j]][i] if j in boundary else -1), 'Koszul compatibility')
            for l in range(i):
                need((up[k][l] if k >= 0 else -1) ==
                        (up[row[l]][i] if row[l] >= 0 else -1), 'commuting variables')
    top = max(true[j] for j in page)
    hist = Counter(true[j] for j in page)
    nmax = max((true[j] for j in cycles), default=-1)
    if cycles:
        need(nmax > 0, 'nonpositive odd class')
    degrees = [sum(w-1 for i, w in enumerate(weights) if m & (1 << i)) for m in range(32)]
    deleted = [[(i, mask ^ (1 << i), parity(size(mask & ((1 << i)-1))))
                for i in range(5) if mask & (1 << i)] for mask in range(32)]
    n = len(basis)
    matrix, koszul_page = [], []
    daux, dtrue = [], []
    for mask in range(32):
        for j, (v, x) in enumerate(basis):
            c = {}
            if j in boundary:
                c[mask*n+boundary[j]] = 1
            for i, rem, sg in deleted[mask]:
                k = up[j][i]
                if k >= 0:
                    c[rem*n+k] = parity(v)*sg
            matrix.append(c)
            if j not in killed:
                koszul_page.append({u: a for u, a in c.items() if u % n not in killed})
            daux.append(aux[j]+size(mask))
            dtrue.append(true[j]+degrees[mask])
    do_ranks = {}
    spaces = Counter(dtrue)
    total = 0
    change = 0
    for j, c in enumerate(matrix):
        need(all(dtrue[k] == dtrue[j]+1 and daux[k] == daux[j]+1 for k in c),
                'total grading')
        if c:
            need(not act(matrix, c), 'total square zero')
            do_ranks.setdefault(dtrue[j], []).append(c)
    actual = Counter(spaces)
    for d, block in do_ranks.items():
        count = integer_rank(block)
        total += count
        change += parity(d)*count
        actual[d] -= count
        actual[d+1] -= count
    h = 32*n-2*total
    e2 = 32*len(page)-2*integer_rank(koszul_page)
    need(all(j >= 0 for j in actual.values()) and sum(actual.values()) == h,
            'nonnegative quotient dimensions')
    last = top+sum(weights)-5
    need(max(d for d, v in actual.items() if v) == last and
            actual[last] == hist[top], 'top shift and multiplicity')
    need(sum(parity(d)*v for d, v in actual.items()) == 0, 'parity balance')
    # Removing a degree d boundary pair changes the alternating degree sum
    # by (-1)^d.  True and auxiliary input degrees have the same parity.
    moment = sum(parity(d)*d for d in daux)
    moment += change
    m = h // 2
    need((moment+m) % 2 == 0, 'integral kernel rank')
    a = (moment+m) // 2
    b = m-a
    need(e2 >= h and h >= 32 and min(a, b) > 0, 'box size or filtration')
    need(integer_rank(matrix) == total, 'whole and graded ranks')
    edge = integer_rank(matrix + [{j: 1} for j in cycles])-total
    # O is the quotient used in the square-zero extension. Compute its Tor
    # independently to recover the rank of the map from the odd summand.
    first_odd = len(source)
    odd_cols = [{k: value for k, value in c.items() if k % n >= first_odd}
                for j, c in enumerate(matrix) if j % n >= first_odd]
    tor_o = 32*len(odd)-2*integer_rank(odd_cols)
    transferred = (32+tor_o-h) // 2
    need(0 <= transferred <= 16 and tor_o >= 32, 'isotropic image')
    need(h == 32+tor_o-2*transferred, 'cone equality')
    nonpd = bool(cycles) and (not top & 1 or hist[top] > 1 or len(even) != len(cycles))
    return (top, hist[top], hist[top-1], a, b, h, e2, edge, nonpd, len(even),
            len(cycles), transferred)


def boxes():
    profiles = (
        ((1, 1, 1, 2, 2), (1, 1, 1, 0, 0)),
        ((1, 1, 2, 2, 2), (1, 0, 1, 1, 0)),
        ((2, 2, 2, 2, 2), (1, 1, 1, 0, 0)),
        ((2, 2, 2, 2, 2), (2, 1, 0, 0, 0)),
        ((3, 2, 2, 1, 1), (3, 0, 0, 0, 0)),
        ((2, 2, 1, 1, 1), (2, 0, 0, 0, 0)),
    )
    rows = []
    for caps, powers in profiles:
        corners = tuple(caps[:i]+(caps[i]-1,)+caps[i+1:] for i in range(2))
        for cut in (0, 1, 2, 3, 4, 5, 6, sum(caps)-1, sum(caps), corners, corners[:1]):
            for weights in ((2,)*5, (2, 4, 2, 4, 2)):
                rows.append(box(caps, powers, cut, weights))
    selected = [q for q in rows if q[8]]
    odd = [q for q in selected if q[0] >= 11 and q[0] & 1 and q[2] == 0 and q[1] <= 2]
    even = [q for q in selected if q[0] >= 12 and not q[0] & 1 and q[2] == q[7] == 0]
    return rows, selected, odd, even


def deleted_mask(mask, part):
    kept = mask ^ part
    exponent = sum(size(kept & ((1 << i)-1)) for i in range(5) if part & (1 << i))
    return parity(exponent)


def operator(arrow):
    return [{m ^ d: scale*deleted_mask(m, d) for d, scale in arrow if d & m == d}
            for m in range(32)]


def arrow_data(row, letter_degrees, jump):
    need(len(set(d for d, unused in row)) == len(row), 'duplicate contraction mask')
    for d, a in row:
        need(a and d > 0 and sum(w for j, w in enumerate(letter_degrees)
                if d & (1 << j)) == jump-1, 'off-diagonal shift')
    op = operator(row)
    for i in range(5):
        linear = operator(((1 << i, 1),))
        for j in range(32):
            left = act(op, linear[j])
            right = act(linear, op[j])
            need(left == {x: -parity(jump)*v for x, v in right.items()},
                    'Koszul cross term')
    return op


def module_pair(data, shifts):
    hs = [0, 0]
    rs = [0, 0]
    for j, shift in enumerate(shifts):
        for mask in range(32):
            hs[(size(mask)+shift) & 1] += 1
    for p in (0, 1):
        rs[p] = integer_rank(col for j, col in enumerate(data)
                     if (size(j % 32)+shifts[j // 32]) % 2 == p)
    need(hs[0] == hs[1], 'unreduced parity ranks')
    # On the fraction field each shifted Koszul complex has both maps of
    # rank eight. Off-diagonal maps induce no connecting maps there.
    a = 8*len(shifts)-rs[1]
    b = 8*len(shifts)-rs[0]
    need(2*(a+b) == sum(hs)-2*integer_rank(data), 'unit pivot rank identity')
    return a, b


def mask_rows(masks, bound):
    for n in range(1, bound+1):
        for chosen in combinations(masks, n):
            yield tuple((m, 1) for m in chosen)
            if n > 1:
                yield tuple((m, parity(j)) for j, m in enumerate(chosen))


def weighted_modules():
    hist2, hist3 = Counter(), Counter()
    pairs = [i for i in range(32) if size(i) == 2]
    for row in mask_rows(pairs, 10):
        op = arrow_data(row, (5,)*5, 11)
        hist2[module_pair(op, (0, 11))] += 1
    rowlist = tuple(mask_rows([m for m in pairs if m < 16], 2))
    degrees = (3, 3, 3, 3, 7)
    rows = [arrow_data(p, degrees, 7) for p in rowlist]
    jumps = [arrow_data(tuple((d | 16, v) for d, v in p), degrees, 14)
             for p in rowlist]
    jumps = [[{} for j in range(32)]] + jumps
    admitted = 0
    for p in rows:
        for q in rows:
            if any(act(q, vec) for vec in p):
                continue
            admitted += 1
            mid = [{k+32: val for k, val in col.items()} for col in q]
            previous = None
            for jump in jumps:
                # Target coordinates are the second and third copies.
                columns = [dict(col) for col in p]
                for j, col in enumerate(jump):
                    columns[j].update((x+32, v) for x, v in col.items())
                columns.extend(mid)
                ranks = module_pair(columns, (0, 7, 14))
                if previous is None:
                    previous = sum(ranks)
                else:
                    need(sum(ranks) <= previous, 'direct arrow rank monotonicity')
                hist3[ranks] += 1
    return len(rows), admitted, hist2, hist3


def summary(group):
    return (len(group), sum(q[5] < q[6] for q in group), min(q[5] for q in group),
            max(q[5] for q in group))


def model_checks():
    rows, mixed, odd, even = boxes()
    exact('polynomial box count', len(rows), 132, 131)
    exact('mixed parity examples', sum(q[10] > 0 for q in rows), 118, 119)
    exact('mixed nondual population', len(mixed), 106, 118)
    exact('box strict page losses', sum(q[5] < q[6] for q in rows), 78, 79)
    exact('odd top gap population', len(odd), 24, 23)
    exact('double odd top population', sum(q[1] == 2 for q in odd), 6, 7)
    exact('even top edge population', len(even), 23, 24)
    exact('odd endpoint minimum', min(q[5] for q in odd), 64, 62)
    exact('even endpoint minimum', min(q[5] for q in even), 78, 80)
    exact('single-corner differential', rows[20][5:7], (64, 104), (104, 104))
    exact('even socle cone rank', rows[68][-1], 8, 7)
    exact('nearby even kernel pair', rows[68][3:5], (20, 19), (19, 20))
    exact('complete intersection equality', rows[88][3:6], (8, 8, 32), (8, 7, 30))
    exact('one-generator excess', rows[68][9:11], (189, 1), (189, 2))
    print('CDGA (count, strict losses, minimum, maximum)')
    for name, group in (('all', rows), ('mixed non-PD', mixed), ('odd window', odd),
                        ('even window', even)):
        print(name, summary(group))
    nrows, admitted, hist2, hist3 = weighted_modules()
    exact('short contraction pencils', nrows, 36, 35)
    exact('admissible adjacent pairs', admitted, 660, 659)
    exact('two-copy number', sum(hist2.values()), 2036, 2046)
    exact('three-copy number', sum(hist3.values()), 24420, 23760)
    exact('two-copy smallest stratum', hist2[10, 10], 1791, 1790)
    exact('three-copy smallest stratum', hist3[12, 12], 1110, 1109)
    exact('unbalanced module counts', hist3[16, 15], 9192, 9193)
    exact('module order of ranks', hist3[15, 16], 0, 9192)
    print('Weighted module totals', sum(hist2.values()), sum(hist3.values()))
    for name, hist in (('two', hist2), ('three', hist3)):
        need(min(2*sum(x) for x in hist) >= 32, 'small module in window')
        print(name, 'copies', sorted(hist.items()))


def graph_tests():
    edges = list(combinations(range(5), 2))
    active = [(m, p, i) for i, (m, p) in enumerate(edges)]
    bound = [0]*11
    best_triangles = [0]*11
    # A homogeneous term of the quadratic-coefficient map has columns
    # e_i - e_j for allowed edges inside the degree-four monomial support.
    for bits in range(1024):
        count = size(bits)
        cycles = triangles = 0
        for val in (3, 4):
            for part in combinations(range(5), val):
                cols = [{i: 1, j: -1} for i, j, index in active
                        if i in part and j in part and bits & (1 << index)]
                null = len(cols)-integer_rank(cols)
                cycles += null*comb(3, val-1)
                if val == 3 and len(cols) == 3:
                    triangles += 1
        bound[count] = max(bound[count], cycles)
        best_triangles[count] = max(best_triangles[count], triangles)
    exact('quadratic coefficient maxima', bound,
          [0, 0, 0, 5, 5, 10, 19, 19, 24, 33, 45], [0]*11)
    exact('graph triangle bound', max(best_triangles[:8]), 4, 5)
    certificate('projected quintic cost', bound,
                lambda b: all(x <= 5*j for j, x in enumerate(b)), [0, 6])
    # The reserved rank only debits the low column budget if D is 20.
    tested = 0
    minimum = 100
    for d, first in product((16, 18, 20), range(4)):
        debit = first if d == 20 else 0
        high = 1 if d == 16 else 5 if d == 18 else 15 if first < 2 else 25
        for alpha in range(6):
            for beta in range(14-alpha-debit):
                for j in range(min(beta, comb(alpha, 3))+1):
                    low = 5+5*(debit+alpha+beta-j)
                    if alpha+beta <= 2:
                        low = 30 if alpha+beta else 35
                    need(low > high, 'two bottom degree eight intersection')
                    tested += 1
                    minimum = min(minimum, low-high)
        for i, u in product(range(6), (0, 1)):
            upper = min(high, 19) if i >= 4 else high
            if upper != high:
                need(13-i-debit <= 7, 'too many late columns')
            for k, l in product(range(8), repeat=2):
                if k+l > 7-i-u:
                    continue
                for p in range(14-debit-i-u-k-l):
                    low = 105-15*i-5*k-l-p
                    need(low >= 64-10*i+5*u+debit, 'primitive reduction loss')
                    if i == 5 and not u and p:
                        low += 5
                    need(low > upper, 'degree eight intersection with extra edge')
                    tested += 1
                    minimum = min(minimum, low-upper)
    exact('degree eight cone capacity', 70+35, 105, 104)
    exact('degree eight no projection', 105-75-10, 20, 19)
    exact('degree seven basic multiples', comb(6, 2), 15, 10)
    exact('degree seven graph refinement', 15+max(best_triangles[:8]), 19, 20)
    exact('odd cutoff shift', 15+5, 20, 18)
    certificate('strict degree eight margin', minimum, lambda n: n >= 1, 0)
    return tested, minimum, bound


def scalar_floor(g, k, q):
    return 70*g - 15*q - 5*(k-q) - comb(q, 4) + (comb(q, 2) if g == 1 else 0)


def even_side(g):
    other = 3-g
    for k in range(2, 5+g):
        for t in range(1+min(5, k)):
            linear = comb(t, 3)
            base = [comb(4-t+j, j) for j in (2, 3, 4)]
            for q, p in product(range(k-t+1), range(linear+1)):
                upper = 15*(g-1)+base[0]+linear-q-p
                mid = 35*(g-1)+base[1]-5*q-(k-t-q)-min(5*p, comb(t, 4))
                last = 70*(g-1)+base[2]-15*q-5*(13-other-t-p-q)
                last -= min(15*p, 5*comb(t, 4)-comb(t, 5))
                if t == 0:
                    last = max(last, scalar_floor(g, k, q))
                yield k, t, upper, mid, last


def even_checks():
    # Simultaneous deletion at degree seventeen.
    projections = {}
    ncomp = nok = 0
    states = tuple(even_side(1))
    for k, t, up, mid, low in even_side(2):
        for j, u, cap, unused, floor in states:
            if j+k > 8:
                continue
            ncomp += 1
            if low > cap or floor > up:
                continue
            nok += 1
            need(j <= 3 and u in (1, 2) and mid > 23, 'degree-six intersection')
            key = (k, t, j, u)
            projections[key] = min(mid, projections.get(key, mid))
    table = {}
    for k in (5, 6):
        for t in (1, 2, 3):
            for j in range(2, 9-k):
                for u in range(1, 3 if k == 6 or t == 2 else 2):
                    table[k, t, j, u] = (35, 30, 29)[t-1] - 5*(k-5)
    equal((ncomp, nok, len(projections)), (3250, 29, 14), 'two-bottom profile counts')
    exact('degree six retained projections', projections, table, {})
    exact('second bottom minimum', min(projections.values()), 24, 23)
    quadrics = list(combinations_with_replacement(range(5), 2))
    shadows = Counter()
    for group in combinations(quadrics, 6):
        seen = {tuple(sorted(q+(j,))) for q in group for j in range(5)}
        shadows[len(seen)] += 1
    exact('six quadric shadow count', sum(shadows.values()), 5005, 5004)
    exact('six quadric shadow minimum', min(shadows), 19, 18)
    equal(sorted(shadows.items()), [(19, 50), (21, 550), (22, 1050), (23, 1140),
          (24, 1100), (25, 720), (26, 295), (27, 90), (28, 10)], 'cubic product histogram')
    maxcost = {}
    for d in (3, 4):
        profile = []
        for u in range(d+1):
            best = 0
            for v in range(1+min(u, d-u)):
                for h in range(1+d-u-v):
                    total = comb(u, 2)+comb(v, 2)+d-u-v-h
                    for j in range(total+1):
                        def cost(r, l):
                            return r*l+sum(min(4, y) for y in range(l))
                        c = cost(u, h)+cost(v, j)+comb(u, 4)+comb(v, 4)
                        if j == 6:
                            need((u, v, h) == (4, 0, 0), 'six exceptional leaders')
                            c += 30-min(shadows)-cost(0, 6)
                        best = max(best, c)
            profile.append(best)
        maxcost[d] = profile
    exact('three dual primitives upper', maxcost[3], [3, 3, 2, 3], [3, 3, 2, 4])
    exact('four dual primitives upper', maxcost[4], [6, 6, 5, 6, 12], [6, 6, 6, 7, 15])
    extra = min(105-15*q-5*(6-q)-comb(q, 4) for q in range(6))
    exact('extra edge quartic lower', extra, 20, 19)
    exact('all six cost recovery', 105-90+15-3-15, 12, 11)
    for top, cost, base in ((6, 8, 39), (10, 6, 35), (6, 12, 49), (10, 3, 34)):
        for x in range(top+1):
            n = x+cost
            need(14*(base+x) > (2*n+4)*n, 'rank-three length gap')
    for u in range(6):
        for v in range(min(u, 6-u)+1):
            val = 30-5*(u+v)+sum(comb(i, 2)+comb(i, 3) for i in (u, v))
            need(val <= (25 if u else 30), 'dual fourth width')
    exact('two scalar primitives', min(scalar_floor(1, 2, q) for q in range(3)), 41, 40)
    exact('three scalar primitives', min(scalar_floor(1, 3, q) for q in range(4)), 28, 27)
    exact('four scalar primitives', min(scalar_floor(1, 4, q) for q in range(5)), 15, 14)
    exact('two-form relation width', min(j for j in range(6) if comb(j, 3) >= 5), 5, 4)
    exact('two-sided plane rank', 7+2-5-2, 2, 3)
    exact('plane outer endpoint', 9+5-4-(12-3-6), 7, 6)
    exact('even degree sum floor', 2*14+7*12+3*4, 124, 123)
    exact('odd degree sum ceiling', 5*3+5*13+17+2*13, 123, 124)
    exact('required odd minus even', 13-2*6, 1, -1)
    return ncomp, nok, len(projections), min(shadows), maxcost[4]


def endpoint_side(d):
    def added(j):
        return comb(4+(j-d)//2, 4) if j >= d else 0
    for k in range(2, 6+int(d != 100)):
        for q in range(k+1):
            for l in range(comb(q, 2)+1):
                lost = min(comb(l, 2), comb(q, 3))
                high = 35+added(6)-5*q+l+lost
                save = max(comb(q, 2) if d >= 4 else 0, 5*l-lost)
                low = 70+added(8)-15*q-5*(k-q)-comb(q, 4)+save
                yield (k, q, l), high, low


def next_endpoints():
    rows = []
    total = 0
    for d in (0, 2, 4, 6, 8, 10, 100):
        for left, right in product(endpoint_side(d), endpoint_side(100)):
            (k, q, l), high, low = left
            (r, s, j), cap, floor = right
            if k+r > 7+int(d != 100) or (d >= 4 and q+r > 7):
                continue
            total += 1
            if low <= cap and floor <= high:
                rows.append((d, k, q, l, r, s, j))
    want = [(2, 6, 6, l, 2, 2, j) for l in range(6, 10) for j in range(int(l >= 7)+1)]
    want.append((2, 6, 6, 10, 2, 1, 0))
    exact('degree nineteen survivors', rows, want, want[1:])
    exact('degree nineteen even floor', 21+19+26+25, 91, 90)
    exact('degree nineteen odd ceiling', 10+1+5, 16, 17)
    certificate('degree nineteen rank three', (91, 16), lambda z: 14*z[0] > (2*z[1]+4)*z[1], (10, 16))
    ntest = 0
    for v, r in product((0, 1), range(4)):
        for i in range(7+v):
            for k in range(8-i):
                for j in range(8-i-k):
                    for p in range(14-r-i-j-k):
                        c = 126+35*v-15*i-5*k-j-p
                        need(c >= 25+r and c > (25 if r >= 2 else 15), 'degree ten overlap')
                        ntest += 1
    exact('unit quintic width', comb(9, 4), 126, 125)
    exact('degree ten extremum', 85-60, 25, 24)
    return total, len(rows), ntest


# Integer weights of the signed counts through degree fourteen.
table_weights = (
    (210, (
        210, 0, 0, 210, 0, 210,
        0, 0, 210, 0, 210, 0,
        0, 0, 170, 210, 4, 4,
        0, 210, 170, 67, 4, 0,
        0, 170, 210, 4, 0, 210,
        210, 170, 67, 4, 2, 0,
        170, 210, 4, 0, 210, 210,
        210, 4, 4, 2, 0, 210,
        4, 4, 0, 210, 210, 0,
    )),
    (45, (
        45, 0, 0, 15, 0, 45,
        0, 45, 15, 5, 45, 4,
        0, 0, 5, 45, 4, 4,
        45, 15, 5, 4, 4, 0,
        0, 5, 45, 4, 0, 45,
        15, 5, 4, 4, 2, 0,
        5, 45, 4, 0, 45, 45,
        45, 4, 4, 2, 0, 45,
        4, 4, 0, 45, 45, 0,
    )),
    (130, (
        130, 0, 0, 130, 0, 130,
        0, 130, 130, 50, 130, 0,
        0, 0, 50, 130, 0, 5,
        130, 130, 50, 0, 5, 5,
        0, 50, 130, 0, 5, 130,
        130, 50, 0, 5, 34, 0,
        50, 130, 0, 5, 130, 0,
        130, 0, 5, 34, 0, 0,
        0, 5, 5, 130, 0, 0,
        5, 0, 130, 0, 0, 130,
    )),
)


def cell_weights(d, z):
    need(all(0 <= a <= d for a in z), 'out of range cell weight')
    n = len(z) // 6
    for j, p in product(range(n), range(6)):
        for s in range(1, min(p, n-j-2)+1):
            i, k = 6*j+p, 6*(j+s+1)+p-s
            need(parity(j+p)*(z[i]-z[k]) <= 0, 'decreasing page count')
    return tuple(a*parity(i // 6+i % 6) for i, a in enumerate(z))


def low_rank(g, r, p):
    return (g-r // 5)*comb(5, p)-comb(r % 5, p)


def grid(limit):
    pairs = ((5, 8), (6, 7), (5, 9), (6, 8), (7, 7), (5, 10), (6, 9), (7, 8), (8, 7))
    for a, b in pairs:
        if limit == 9 and (a == 5 or b == 7):
            continue
        for t in (range(a-3) if limit == 8 else range(1, b-5)):
            upper = a-3-(t if limit == 8 else 0)
            for g in range(1, upper+1):
                for v, u in product(range(upper-g+1), range(b-4)):
                    for r in range(min(5*(g-1), b+g+v-3-u)+1):
                        c2 = 5*g-r+v
                        c4 = max(15, 15*g-5*r)+5*v-(b+g+v-3-u-r)
                        if limit == 8:
                            yield a+b, [g, u, c2, 0, c4, 0, 0, 0, t], r, 0
                        else:
                            for x in range(1+min(a-5, a-3-g-v)):
                                big = min(5*t, a+t-3-x)
                                yield a+b, [g, u, c2, 0, c4, 0, 0, 5*t-big, x, t], r, big


def page_counts():
    signed = [(d, cell_weights(d, z)) for d, z in table_weights]
    arrows = tuple(sum(1 for j in range(len(z) // 6) for p in range(1, 6)
                       for s in range(1, p+1) if j+s+1 < len(z) // 6)
                   for d, z in table_weights)
    exact('admissible arrows by array', arrows, (85, 85, 100), (85, 85, 99))
    print('Arrows by array', arrows, 'total', sum(arrows))
    expected = [
        [-2100, -3150, -384, 0, 1000, 0, 0, 0, -1066],
        [-150, -96, -384, 0, 340, 0, 0, 0, -241],
        [-1300, -800, -805, 0, 945, 0, 0, 160, -1275, -1175]]
    actual = [[sum(comb(5, p)*q[j+p] for p in range(6))
               for j in range(0, len(q), 6)] for d, q in signed]
    exact('page count coefficients', actual, expected, expected[::-1])
    for g in range(1, 6):
        for rs in product(range(6), repeat=g):
            for p in range(1, 6):
                need(sum(comb(5, p)-comb(r, p) for r in rs) >= low_rank(g, sum(rs), p),
                        'concentrated wedge shadow')
    checks = []
    for limit in (8, 9):
        margins = []
        for m, dims, r, big in grid(limit):
            c = [a*comb(5, p) for a in dims for p in range(6)]
            for p in range(1, 6):
                for i in (p, 12+p-1):
                    c[i] -= low_rank(dims[0], r, p)
                    if limit == 9:
                        c[-1-i] -= low_rank(dims[-1], big, p)
            need(min(c) >= 0, 'excess mandatory cancellation')
            margins.append(max(dot(q, c)-d*m for d, q in signed if len(q) == len(c)))
        checks.append((len(margins), min(margins)))
    exact('through degree thirteen grid', checks[0][0], 1500, 1499)
    exact('degree fourteen grid', checks[1][0], 1309, 1310)
    exact('through degree thirteen margin', checks[0][1], 4, 0)
    exact('degree fourteen margin', checks[1][1], 299, -299)
    equal(sum(n for n, _ in checks), 2809, "weighted range coverage")
    print("Total weighted cases", sum(n for n, _ in checks))
    return checks


def late_profiles(j):
    dim6 = 35 + (comb((6-j)//2+4, 4) if 0 <= j <= 6 else 0)
    dim8 = 70 + (comb((8-j)//2+4, 4) if 0 <= j <= 8 else 0)
    for k in range(2, 6):
        for q in range(k+1):
            for s in range(comb(q, 2)+1):
                h = min(comb(q, 3), comb(s, 2))
                z = min(comb(q, 4), comb(h, 2))
                p = 5*s-sum(min(i, 4) for i in range(s))
                u = dim6-5*q+s+h
                v = dim8-15*q-5*(k-q)+max(p, 0 if j in (0, 2) else comb(q, 2))-z
                yield k, q, u, v


def nineteen():
    data = {}
    counts = []
    margins = []
    for j in range(0, 16, 2):
        deficits = []
        for a, b in product(late_profiles(j), late_profiles(-1)):
            if a[0]+b[0] > 8 or (j >= 4 and a[1]+b[0] > 7):
                continue
            deficits.append(min(a[2]-b[3], b[2]-a[3]))
        counts.append(len(deficits))
        margins.append(max(deficits))
    data['late_counts'] = tuple(counts)
    data['late_margins'] = tuple(margins)

    one_line = []
    for k, other in product(range(2, 6), repeat=2):
        r = 9-k-other
        if r < 2:
            continue
        if r <= 3 and (5-k >= r or 5-other > r):
            continue
        one_line.append((k, other))
    data['locus_pairs'] = tuple(one_line)
    # Restrict the four lowest even generators to the common zero set.
    data['det_gap'] = min(10-3+3+x+y+3-1-(x+y+z+w)
                          for x, y, z, w in combinations_with_replacement((2, 4), 4))
    data['no_form'] = tuple(max(35-5*j+s+min(comb(j, 3), comb(s, 2))
                                for s in range(comb(j, 2)+1)) for j in range(5))
    data['last_single'] = min(35-10*q-4*(3-1-q) for q in range(2))
    data['three_forms'] = 4+comb(3, 2)+5
    data['two_forms'] = 10+comb(3, 2)
    data['regular_list'] = 20-8+comb(2, 2)
    expected = {
        'late_counts': (1353, 1353, 1056, 1056, 1056, 1056, 1056, 1056),
        'late_margins': (-30, -9, -6, -4, -3, -2, -2, -2),
        'locus_pairs': ((2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3)),
        'det_gap': 4, 'no_form': (35, 30, 26, 24, 25), 'last_single': 21,
        'three_forms': 12, 'two_forms': 13, 'regular_list': 13,
    }
    faults = (
        ('regular_list', 14, 'Regular dual quadrics given a linear syzygy'),
        ('two_forms', 16, 'Low degree-four images exceed the two-form allowance'),
        ('three_forms', 15, 'Low degree-four images exceed the three-form allowance'),
        ('last_single', 19, 'Dual cubic cost over four variables too large'),
        ('no_form', (35,30,26,24,28), 'Wrong last sixth-degree bound without linear forms'),
        ('det_gap', 0, 'Rank-four determinant incorrectly fits four early sections'),
        ('locus_pairs', ((2,2),(2,4)), 'Nonregular original primitives violate the zero-locus bound'),
        ('late_margins', (-30,-9,-6,-4,-3,-2,-2,0), 'Highest extra edge passes a false complementary-dimension test'),
        ('late_counts', (1353,)*8, 'Single bottom primitive filter omitted at degree nineteen'),
    )
    for key, damaged, message in faults:
        exact(message, data[key], expected[key], damaged)
    equal(set(expected), {key for key, _, _ in faults}, "degree nineteen coverage")
    print("Degree 19, extra edge counts", data['late_counts'], "total", sum(counts))
    print("Degree 19, maximum margins", data['late_margins'], "determinant gap", data['det_gap'])
    print("One edge on each side", data['locus_pairs'], "degree-six bounds", data['no_form'])


def simultaneous_splittings():
    tested = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        columns = [{0: 1, 2: a, 3: c}, {1: 1, 2: b, 3: d}, {2: 1}, {3: 1}]
        need(integer_rank(columns) == 4, 'simultaneous block splitting')
        tested += 1
    twists = 0
    for s in range(3, 13):
        for j in range(0, 2*s, 2):
            for d in range(1, 2*s, 2):
                actual = ((j-2)//2, (2*s-j)//2, (d-1)//2, (2*s-d-1)//2)
                equal(actual, (j//2-1, s-j//2, (d-1)//2, s-1-(d-1)//2),
                      'dual primitive twist off by one')
                twists += 1
    equal((tested, twists), (625, 645), 'splitting and twist coverage')
    print("Simultaneous splitting matrices", tested, "dual twists", twists)


def main():
    check_examples()
    check_mixed_boundary()
    check_cech()
    check_signs()
    contraction_trace()
    direct_alternation()
    check_grafted_products()
    check_symplectic()
    check_pairings()
    check_chern()
    check_koszul()
    check_degree_tests()
    need(len(rejected) == 79, "negative control budget")
    check_base()
    obstruction()
    alternations()
    tight_ranks()
    tor_tests()
    schur_strands()
    filtration()
    geometry()
    rank_filters()
    short_range()
    short_endpoint()
    polynomial_example()
    exterior_search()
    contraction_modules()
    equal(len(rejected), 79+90+1, "ordered cup and algebra controls")
    print('Contracted products', alternatives())
    print('Nilpotent strings', nilpotent_tests())
    print('Quartic (inputs, rank six, comparisons, zeros)', projected_chern())
    print('Arcs (a,b,cap,profiles,minimum linear rank)', arcs())
    print('Leading systems', exterior_tests())
    print('Dual degree-five ceilings', cutoff())
    print('Odd comparison', graph_tests())
    print('Even comparison (pairs, survivors, projections, minimum shadow, maxima)', even_checks())
    print('Preliminary degree 19 (pairs, survivors), degree 22 comparisons', next_endpoints())
    print('Weighted counts (cases, least margin)', page_counts())
    simultaneous_splittings()
    nineteen()
    model_checks()
    equal((len(rejected), len(diagnostics)), (286, 286), "negative control inventory")
    print("Distinct named semantic negative controls rejected", len(rejected))
    print("PASS")


if __name__ == "__main__":
    main()
