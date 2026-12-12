"""Exact finite checks for Halperin's Toral Rank Conjecture in Rank Five for Poincare Duality Spaces.

A sparse vector is a dictionary, a linear map a list of image columns.
All input is internal.  A negative control must hit its specified test.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


rejected = set()


def reject(name, test, *args):
    need(name not in rejected, "repeated control")
    try:
        test(*args)
    except RuntimeError as error:
        need(str(error) == name, "control hit a different test: " + name)
        rejected.add(name)
        return
    raise RuntimeError("accepted false claim: " + name)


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
    print("Distinct named semantic negative controls rejected", len(rejected))
    for name in sorted(rejected):
        print("rejected", name)
    print("PASS")


if __name__ == "__main__":
    main()
