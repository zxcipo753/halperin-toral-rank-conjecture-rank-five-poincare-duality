"""Exact certificates for the rank-five toral rank estimates.

Both routes construct the same canonical report. All witnesses and input
families are local constants. No floating point or optional dependencies.
"""

import collections
import fractions
import hashlib
import itertools
import json
import math
import sys

# Input dual weights for the signed filtration. These are witnesses to inequalities.
WEIGHTS = (
    (
        (210, 0, 0, 210, 0, 210),
        (0, 0, 210, 0, 210, 0),
        (0, 0, 170, 210, 4, 4),
        (0, 210, 170, 67, 4, 0),
        (0, 170, 210, 4, 0, 210),
        (210, 170, 67, 4, 2, 0),
        (170, 210, 4, 0, 210, 210),
        (210, 4, 4, 2, 0, 210),
        (4, 4, 0, 210, 210, 0),
    ),
    (
        (45, 0, 0, 15, 0, 45),
        (0, 45, 15, 5, 45, 4),
        (0, 0, 5, 45, 4, 4),
        (45, 15, 5, 4, 4, 0),
        (0, 5, 45, 4, 0, 45),
        (15, 5, 4, 4, 2, 0),
        (5, 45, 4, 0, 45, 45),
        (45, 4, 4, 2, 0, 45),
        (4, 4, 0, 45, 45, 0),
    ),
    (
        (130, 0, 0, 130, 0, 130),
        (0, 130, 130, 50, 130, 0),
        (0, 0, 50, 130, 0, 5),
        (130, 130, 50, 0, 5, 5),
        (0, 50, 130, 0, 5, 130),
        (130, 50, 0, 5, 34, 0),
        (50, 130, 0, 5, 130, 0),
        (130, 0, 5, 34, 0, 0),
        (0, 5, 5, 130, 0, 0),
        (5, 0, 130, 0, 0, 130),
    ),
)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def control(log, name, original, change, accepts):
    require(name not in log, "repeated control")
    message = "violated " + name

    def validate(item):
        require(accepts(item), message)

    box = [original]
    validate(box[0])
    box[0] = change
    try:
        validate(box[0])
    except ValueError as exc:
        require(
            type(exc) is ValueError and exc.args == (message,) and str(exc) == message,
            "unexpected diagnostic " + name,
        )
    else:
        raise ValueError("mutation escaped " + name)
    box[0] = original
    validate(box[0])
    log[name] = message


def positive(x):
    return x > 0


def nonnegative(x):
    return x >= 0


def zero(x):
    return x == 0


def sign(x):
    return 1 - 2 * (x % 2)


def corrupt(value):
    """Perturb one coefficient, keeping the shape of a nonempty array."""
    if isinstance(value, (tuple, list)):
        parts = list(value)
        if parts:
            parts[-1] = corrupt(parts[-1])
        else:
            parts.append(1)
        return type(value)(parts)
    if isinstance(value, dict):
        changed = dict(value)
        if changed:
            key = next(iter(changed))
            changed[key] = corrupt(changed[key])
        else:
            changed[0] = 1
        return changed
    return value + 1


def exact(log, name, actual, expected):
    control(log, name, actual, corrupt(actual), lambda x: x == expected)


def equal(left, right, message):
    require(left == right, message)


def add_term(v, k, c):
    if c:
        v[k] = v.get(k, 0) + c
        if not v[k]:
            del v[k]


def forward_edges(z):
    return sorted(
        (j, p, j + s + 1, p - s)
        for j in range(len(z))
        for p in range(1, 6)
        for s in range(1, min(p, len(z) - j - 2) + 1)
    )


def reverse_edges(z):
    out = []
    for i, q in itertools.product(range(len(z)), range(6)):
        for j in range(i - 1):
            p = i + q - j - 1
            if p <= 5:
                out.append((j, p, i, q))
    return sorted(out)


def binomial(n, p):
    return sum(1 for unused in itertools.combinations(range(n), p))


def weights(primary, log):
    answer = []
    for z in WEIGHTS:
        d = z[0][0]
        edges = forward_edges(z) if primary else reverse_edges(z)
        title = "d" + str(d)
        control(log, title + "_range", max(max(row) for row in z), d + 1, lambda x, d=d: x <= d)
        require(all(min(row) >= 0 and len(row) == 6 for row in z), "cell range")
        slacks = []
        for j, p, i, q in edges:
            if primary:
                value = sign(j + p) * (z[i][q] - z[j][p])
            elif (i + q) % 2 == 1:
                value = z[i][q] - z[j][p]
            else:
                value = z[j][p] - z[i][q]
            slacks.append(value)
        control(log, title + "_arrow_order", min(slacks), -1, nonnegative)
        expected = sum((6 - s) * (len(z) - s - 1) for s in range(1, 6))
        control(
            log,
            title + "_page_coverage",
            len(edges),
            len(edges) - 1,
            lambda x, expected=expected: x == expected,
        )
        if primary:
            rows = [
                sum(sign(j + p) * math.comb(5, p) * v for p, v in enumerate(row))
                for j, row in enumerate(z)
            ]
        else:
            rows = []
            for j, row in enumerate(z):
                values = [row[sum(bits)] for bits in itertools.product(range(2), repeat=5)]
                rows.append(sum(sign(j + bin(i).count("1")) * v for i, v in enumerate(values)))
        free = (3, 5, 6, 7) if len(z) == 9 else (3, 5, 6)
        control(log, title + "_unspecified_rows", min(rows[j] for j in free), -1, nonnegative)
        control(log, title + "_quartic_row", rows[4], -rows[4], positive)
        if len(z) == 10:
            control(log, "upper_cubic_row", rows[7], -rows[7], positive)
            control(log, "upper_linear_gain", z[6][1] - z[8][0], 0, positive)
        answer.append((d, rows, edges, slacks))
    return answer


def partitions(total, count, cap):
    if count == 0:
        if total == 0:
            yield ()
        return
    for head in range((total + count - 1) // count, min(total, cap) + 1):
        for tail in partitions(total - head, count - 1, head):
            yield (head,) + tail


def capacities(primary, log):
    # Number of surviving independent deletions on a G-dimensional bottom.
    cap = {}
    for g in range(1, 8):
        for r in range(5 * g + 1):
            if primary:
                row = tuple(
                    (g - r // 5) * math.comb(5, p) - math.comb(r % 5, p) for p in range(1, 6)
                )
            else:
                shapes = list(partitions(r, g, 5))
                row = tuple(
                    min(sum(binomial(5, p) - binomial(i, p) for i in shape) for shape in shapes)
                    for p in range(1, 6)
                )
            require(min(row) >= 0, "negative capacity")
            cap[g, r] = row
    for p in range(1, 6):
        loss = min(cap[g, r - 1][p - 1] - cap[g, r][p - 1] for g, r in cap if r > 0)
        control(log, "deletion_monotone_" + str(p), loss, -1, nonnegative)
    control(
        log,
        "linear_relation_count",
        sum(abs(row[0] + r - 5 * g) for (g, r), row in cap.items()),
        1,
        zero,
    )
    return cap


def pairs(primary):
    rows = []
    if primary:
        for m in range(14, 16):
            for a in range(6, m - 7):
                rows.append((8, a, m - a))
            for a in range(7, m - 6):
                rows.append((9, a, m - a))
                if m - a == 7:
                    rows.append((8, a, m - a))
    else:
        for a, b in itertools.product(range(1, 16), repeat=2):
            if a + b > 15:
                continue
            if (a >= 6 and b >= 8) or (a >= 7 and b >= 7):
                rows.append((8, a, b))
            if min(a, b) >= 7:
                rows.append((9, a, b))
    return sorted(rows)


def valid_debit(b, t, x, debit):
    # The least guaranteed rank uses the largest feasible common kernel.
    k0 = x - debit
    return 0 <= debit <= x and 4 * k0 + t <= b and (k0 == x or 4 * (k0 + 1) + t > b)


def grid_primary(L, a, b, cap, metadata):
    results = []
    reserve = 4 if L == 9 or b == 7 else 2
    for g in range(1, a - reserve + 1):
        for v in range(a - reserve - g + 1):
            xmax = min(a - 4, a - reserve - g - v)
            if L == 8 and b == 7:
                xmax = 0
            for x in range(xmax + 1):
                tops = range(1, b - 3) if L == 9 else (0,)
                for t in tops:
                    R = min(5 * t, a + t - 3 - x) if t else 0
                    debit = max(0, x - (b - t) // 4) if t else 0
                    for u in range(b - 3):
                        for r in range(1 + min(5 * (g - 1), b + g + v - 3 - u)):
                            c4 = max(15, 15 * g - 5 * r) + 5 * v - b - g - v + 3 + u + r
                            c = (g, u, 5 * g - r + v, 0, c4, 0, 0, 5 * t - R, x, t)
                            margins = []
                            for z, (d, rows, _, _) in zip(WEIGHTS, metadata):
                                if len(z) != L + 1:
                                    continue
                                score = sum(n * w for n, w in zip(c, rows)) - (a + b) * d
                                for p in range(1, 6):
                                    score += sign(p) * (z[2][p - 1] - z[0][p]) * cap[g, r][p - 1]
                                    if t:
                                        score += (
                                            sign(p) * (z[7][6 - p] - z[9][5 - p]) * cap[t, R][p - 1]
                                        )
                                if t:
                                    score += (z[6][1] - z[8][0]) * debit
                                margins.append(score)
                            results.append(((g, u, v, r, x, t, tuple(margins)), debit))
    return sorted(results)


def grid_independent(L, a, b, cap):
    out = []
    m = a + b
    # Enumerate total even edges and number of degree-one columns first.
    for h, n, t in itertools.product(range(1, a), range(m + 1), range(b + 1)):
        if (L == 9 and not 1 <= t <= b - 4) or (L == 8 and t):
            continue
        if n + 3 > b + h:
            continue
        for g, u, x in itertools.product(range(1, h + 1), range(n + 1), range(a)):
            r = n - u
            v = h - g
            if 5 * g < 5 + r or u + 4 > b:
                continue
            if L == 9:
                if h + x + 4 > a:
                    continue
            elif b == 7:
                if x or h + 4 > a:
                    continue
            elif h + x + 2 > a or x + 4 > a:
                continue
            q = b + h - n - 3
            bottom = 15 * g - min(15 * (g - 1), 5 * r)
            counts = [g, u, 5 * g + v - r, 0, bottom + 5 * v - q, 0, 0, 0, x]
            debit = 0
            if t:
                counts[7] = max(0, 4 * t + 3 + x - a)
                counts.append(t)
                k0 = max(k for k in range(x + 1) if 4 * k + t <= b)
                debit = x - k0
            scores = []
            for z in WEIGHTS:
                if len(z) != len(counts):
                    continue
                cells = [[count * binomial(5, p) for p in range(6)] for count in counts]
                for i, amount in enumerate(cap[g, r]):
                    cells[0][i + 1] -= amount
                    cells[2][i] -= amount
                if t:
                    for i, amount in enumerate(cap[t, 5 * t - counts[7]]):
                        cells[9][4 - i] -= amount
                        cells[7][5 - i] -= amount
                    cells[8][0] -= debit
                    cells[6][1] -= debit
                # The unprescribed row 6 starts at zero and has signed sum
                # zero. Its formal entries may go negative, unlike cell (8,0).
                total = [0, 0]
                for j, row in enumerate(cells):
                    for p, value in enumerate(row):
                        total[(j + p) % 2] += value * z[j][p]
                scores.append(total[0] - total[1] - max(map(max, z)) * m)
            out.append(((g, u, v, r, x, t, tuple(scores)), debit))
    return sorted(out)


def grids(primary, log):
    meta = weights(primary, log)
    cap = capacities(primary, log)
    output = []
    without_debit = []
    gain = WEIGHTS[2][6][1] - WEIGHTS[2][8][0]
    for L, a, b in pairs(primary):
        if primary:
            cases = grid_primary(L, a, b, cap, meta)
        else:
            cases = grid_independent(L, a, b, cap)
        rows = [row for row, _ in cases]
        key = f"L{L}_a{a}_b{b}"
        require(
            rows and all(y[:6] < z[:6] for y, z in zip(rows, rows[1:])),
            "missing or repeated cases " + key,
        )
        if L == 9:
            for row, debit in cases:
                x, t = row[4:6]
                require(valid_debit(b, t, x, debit), "invalid transpose debit " + key)
                if (a, b) == (8, 7) and row[:6] == (1, 0, 0, 0, 3, 3):
                    # Four overdraws the target. One would allow a kernel of dimension two.
                    control(log, "transpose_target", debit, 4, lambda d: valid_debit(7, 3, 3, d))
                    control(log, "transpose_kernel", debit, 1, lambda d: valid_debit(7, 3, 3, d))
            minimum = min(row[-1][0] - gain * debit for row, debit in cases)
            without_debit.append((a, b, minimum))
        margin = min(max(y[-1]) for y in rows)
        control(log, key + "_strict_margin", margin, 0, positive)
        output.append((L, a, b, len(rows), margin, rows))
    expected = [
        (8, 6, 8, 364, 488),
        (8, 6, 9, 451, 103),
        (8, 7, 7, 82, 1554),
        (8, 7, 8, 755, 202),
        (8, 8, 7, 170, 1509),
        (9, 7, 7, 345, 1504),
        (9, 7, 8, 592, 429),
        (9, 8, 7, 855, 229),
    ]
    for i, (d, rows, edges, _) in enumerate(meta):
        sums = (
            (-2100, -3150, -384, 0, 1000, 0, 0, 0, -1066),
            (-150, -96, -384, 0, 340, 0, 0, 0, -241),
            (-1300, -800, -805, 0, 945, 0, 0, 160, -1275, -1175),
        )
        exact(log, f"signed_rows_{d}", tuple(rows), sums[i])
        exact(log, f"arrows_{d}", len(edges), (85, 85, 100)[i])
    exact(log, "extra_debit", gain, 130)
    exact(log, "without_extra_debit", without_debit, [(7, 7, 1374), (7, 8, 299), (8, 7, -31)])
    for row, ref in zip(output, expected):
        exact(log, f"grid_{ref[0]}_{ref[1]}_{ref[2]}", row[:5], ref)
    exact(log, "all_grid_ranges", len(output), len(expected))
    return {"arrows": meta, "capacities": sorted(cap.items()), "counts": output}


def contract(word, rank):
    for j in range(len(word) - 1):
        v = word[j]
        if v < rank and v % 2 == 0 and word[j + 1] == v + 1:
            yield word[:j] + word[j + 2 :]


def wedge_pairs(word, rank):
    for v in range(0, rank, 2):
        if v not in word and v + 1 not in word:
            yield tuple(sorted(word + (v, v + 1)))


def exterior_primary(word, rank):
    # Identify the nondegenerate covectors by the form. Work with 4 times
    # the difference in the contraction identity. A radical factor kills it.
    result = {}
    if max(word) < rank:
        result[word] = 4
    for q in contract(word, rank):
        if max(q) < rank:
            for w in wedge_pairs(q, rank):
                result[w] = result.get(w, 0) - 4
        for r in contract(q, rank):
            for a in wedge_pairs(r, rank):
                for w in wedge_pairs(a, rank):
                    result[w] = result.get(w, 0) + 1
    return sorted((k, v) for k, v in result.items() if v)


def exterior_independent(word, rank):
    # Matrix entry in the exterior basis by intersection of pair deletions.
    if any(j >= rank for j in word):
        return []
    out = []
    for target in itertools.combinations(range(rank), 4):
        value = 4 if target == word else 0
        common = tuple(v for v in target if v in word)
        for tail in itertools.combinations(common, 2):
            old = [v for v in word if v not in tail]
            new = [v for v in target if v not in tail]
            if old[0] // 2 == old[1] // 2 and new[0] // 2 == new[1] // 2:
                value -= 4
        if all((v ^ 1) in word for v in word) and all((v ^ 1) in target for v in target):
            value += 4
        if value:
            out.append((target, value))
    return out


def exterior(primary, log):
    out = []
    for rank in range(2, 9, 2):
        rows = []
        for word in itertools.combinations(range(8), 4):
            if primary:
                differences = exterior_primary(word, rank)
            else:
                differences = exterior_independent(word, rank)
            rows.append((word, differences))
        errors = sum(len(row) for word, row in rows)
        if rank <= 6:
            control(log, "alternating_rank_" + str(rank), errors, 1, zero)
        else:
            witness = sum(abs(v) for w, row in rows if w == (0, 2, 4, 6) for t, v in row)
            control(log, "alternating_eight_failure", witness, 0, positive)
        out.append((rank, rows))
    if primary:
        # Two orders of the vertices and three receiving slots.
        trace = 0
        for order in itertools.permutations(range(2)):
            for j in range(3):
                for perm in itertools.permutations(range(5)):
                    inv = sum(perm[i] > perm[k] for k in range(5) for i in range(k))
                    trace += sign(inv + j + 4 * order[0]) * sign(inv + 3 * j)
    else:
        trace = math.factorial(5) * 2 * sum((-1) ** (4 * j) for j in range(3))
    exact(log, "seven_input_trace", trace, 720)
    exact(log, "rank_eight_defect", errors, 70)
    return {"equation": out, "trace": trace}


def volume(primary, log):
    rows = []
    for word in itertools.combinations(range(8), 4):
        if primary:
            # Transfer complementary dual basis elements back by the inverse form.
            complement = [v for v in range(8) if v not in word]
            normal = sum(v > u for v in word for u in complement)
            moved = [v ^ 1 for v in complement]
            normal += sum(1 for v in complement if v % 2 == 0)
            normal += sum(moved[i] > moved[j] for j in range(4) for i in range(j))
            target = tuple(sorted(moved))
            value = 4 * sign(normal)
            lhs = exterior_primary(word, 8)
        else:
            singles = [v for v in word if (v ^ 1) not in word]
            missing = [v for v in range(8) if v not in word and (v ^ 1) not in word]
            target = tuple(sorted(singles + missing))
            value = 4 * sign(len(missing) // 2)
            lhs = exterior_independent(word, 8)
        require(lhs == [(target, value)], "complementary exterior pairing")
        rows.append((word, target, value))
    control(
        log,
        "hodge_negative_block",
        sum(v < 0 for i, j, v in rows),
        0,
        lambda x: x == math.comb(4, 2) * 4 * 2,
    )
    return rows


def sections(primary, log):
    # Test the ordered inequalities on actual shifted degrees as well as
    # their limiting (smallest-gap) indices.
    margins = []
    for e in (1, 5, 7, 11, 13, 17, 19, 23):
        for D in range(5, 33):
            w = e * (D + 1)
            if D % 2 == 0:
                if primary:
                    f = min(3 * w + e - (2 * w + x) for x in range(0, w, 2 * e))
                    g = min(
                        3 * w + d + e - (3 * w + x)
                        for d in range(0, w, 2 * e)
                        for x in range(0, d + 1, 2 * e)
                    )
                    h = 4 * w - max(3 * w + x for x in range(0, w, 2 * e))
                else:
                    # Write x = Delta - 2ei and d = x + 2ej.
                    f = min(2 * e * (i + 1) for i in range(1 + D // 2))
                    g = min(e * (1 + 2 * j) for j in range(1 + D // 2))
                    h = e
                margins.append((e, D, f, g, h))
            else:
                if primary:
                    f = min(
                        x + y - e * D
                        for x in range(0, w, 2 * e)
                        for y in range(0, w, 2 * e)
                        if x + y >= w
                    )
                    g = min(i + j for i in range(e, w, 2 * e) for j in range(e, w, 2 * e))
                else:
                    f = w - D * e
                    g = e + e
                margins.append((e, D, f, g, w))
    for parity, fields in enumerate(
        (
            ("even_cubic", "even_coordinate", "even_fourth"),
            ("odd_order", "odd_double", "four_variable_dual"),
        )
    ):
        for j, name in enumerate(fields):
            control(
                log, name, min(row[2 + j] for row in margins if row[1] % 2 == parity), 0, positive
            )
    # Also test both endpoints of the rank-seven determinant interval.
    gaps = []
    for D in range(5, 33, 2):
        w = D + 1
        if primary:
            triples = itertools.combinations_with_replacement(range(1, w, 2), 3)
            gaps.append((D, min(sum(t) for t in triples), 7 * w - 3 * w - 4 * w))
        else:
            triples = itertools.combinations_with_replacement(range(0, D, 2), 3)
            gaps.append((D, 3 * D - max(sum(t) for t in triples), w - (4 * w - 3 * w)))
    exact(log, "three_odd_coordinates", min(x for D, x, y in gaps), 3)
    exact(log, "rank_seven_reversal", max(abs(y) for D, x, y in gaps), 0)
    return margins, gaps


def rank_rows(primary, log):
    out = []
    for parity, product, seven in (
        (0, 0, 0),
        (1, 0, 0),
        (0, 1, 0),
        (1, 1, 0),
        (0, 1, 1),
        (1, 1, 1),
    ):
        if primary:
            low = 7 - parity
            other = 7 + (product if parity else seven)
            rows = [(a, b) for a in range(low, 16) for b in range(other, 16 - a)]
        else:
            rows = []
            for m in range(2, 16):
                for a in range(1, m):
                    b = m - a
                    if parity:
                        if a - 2 <= 3 or b - 3 <= 3:
                            continue
                        if product and 2 * (b // 2) <= 6:
                            continue
                    elif min(a - 1, b - 1) <= 5 or (seven and b - 1 <= 6):
                        continue
                    rows.append((a, b))
        out.append((parity, product, seven, sorted(rows)))

    expected = (
        [(7, 7), (7, 8), (8, 7)],
        [(6, 7), (6, 8), (6, 9), (7, 7), (7, 8), (8, 7)],
        [(7, 7), (7, 8), (8, 7)],
        [(6, 8), (6, 9), (7, 8)],
        [(7, 8)],
        [(6, 8), (6, 9), (7, 8)],
    )
    for i, row in enumerate(out):
        exact(log, f"rank_list_{i}", row[-1], expected[i])
    exact(log, "rank_rows", len(out), 6)
    return out


def koszul(primary, log):
    cones = []
    for k in range(1, 6):
        if primary:
            limit = sum(min(math.comb(5, i), math.comb(5, i - k)) for i in range(k, 6))
            if k == 1:
                limit = sum(math.comb(4, i) for i in range(5))
        else:
            monomials = list(itertools.product(range(2), repeat=5))
            if k == 1:
                limit = sum(w[0] for w in monomials)
            else:
                # Maximum number of disjoint source-target pairs, allowing
                # every linear map of the indicated exterior degree.
                pool = list(monomials)
                limit = 0
                for word in monomials:
                    for item in pool:
                        if sum(item) + k == sum(word):
                            pool.remove(item)
                            limit += 1
                            break
        total = 2 * (2**5 - limit)
        control(log, "two_copy_degree_" + str(k), total, 30, lambda x: x >= 32)
        cones.append((k, limit, total))
    if primary:
        even = sum(math.comb(4, j) for j in range(0, 5, 2))
        odd = sum(math.comb(4, j) for j in range(1, 5, 2))
    else:
        images = [w for w in itertools.product(range(2), repeat=5) if w[0] == 0]
        even = sum(1 for w in images if sum(w) % 2 == 0)
        odd = len(images) - even
    control(log, "koszul_exact", 2 * (even + odd), 30, lambda x: x == 2**5)
    return {"regular": (even, odd), "cone_limits": cones}


def dvr(primary, log):
    profiles = []
    for a, b in ((6, 8), (7, 7), (7, 8)):
        if primary:
            P = [1] * (a - max(1, b - a)) + [2] * max(1, b - a)
            Q = [1] * (b - int(a == b)) + [2] * int(a == b)
        else:
            candidates = (
                (x, y)
                for x in itertools.combinations_with_replacement((1, 2), a)
                for y in itertools.combinations_with_replacement((1, 2), b)
                if sum(x) == sum(y) and max(x) == 2
            )
            first, second = min(candidates, key=lambda pair: sum(pair[0]))
            P, Q = list(first), list(second)
        title = f"arc_{a}_{b}"
        control(log, title + "_balance", sum(P) - sum(Q), 1, zero)
        control(log, title + "_gap", max(P) - min(Q), 0, positive)
        control(log, title + "_exponent_cap", max(P + Q), 3, lambda x: x <= 2)
        if a != b:
            control(log, title + "_odd_annihilator", max(Q) - min(Q), 1, zero)
        profiles.append((a, b, P, Q, sum(P), Q.count(1) - P.count(1)))
        exact(log, title + "_linear_count", profiles[-1][-1], 2 * (b - a))
    return profiles


def degree_fifteen(primary, log):
    rows = []
    if primary:
        degs = [(d, j) for d in range(3, 11, 2) for j in range(1, 11, 2) if d + j + 4 <= 10]
    else:
        degs = sorted(
            dict.fromkeys(
                (d, j) for l in range(1, 10, 2) for d in range(3, l, 2) for j in range(1, 10 - l, 2)
            )
        )
    for d, j in degs:
        for k in range(1, 6 if j == 1 else 4):
            if primary:
                low = 29 - 4 * k if d == 3 else 29
                if j == 1:
                    high = math.comb(6 - k, 2) + math.comb(k, 3) - (3 if k == 5 else 0)
                else:
                    high = 15 - k
            else:
                cubics = list(itertools.combinations_with_replacement(range(5), 3))
                lost = 5 * k + 6 - k if d == 3 else 6
                low = len(cubics) - lost
                if j == 1:
                    base = sum(
                        1
                        for i, h in itertools.combinations_with_replacement(range(5), 2)
                        if i >= k and h >= k
                    )
                    triples = sum(
                        1
                        for tri in itertools.combinations(range(k), 3)
                        if k < 5 or 0 not in tri or 1 not in tri
                    )
                    high = base + triples
                else:
                    high = len(list(itertools.combinations_with_replacement(range(5), 2))) - k
            rows.append((d, j, k, low, high))
        gap = min(low - high for i, h, k, low, high in rows if (i, h) == (d, j))
        control(log, f"D15_cubic_{d}_{j}", gap, 0, positive)
    control(log, "D15_missing_bivector", math.comb(5, 2) - (6 + 4 - 1), 0, positive)
    control(log, "D15_six_pairs", binomial(4, 2) + 1 - 6, 0, positive)
    exact(log, "degree_pairs", degs, [(3, 1), (3, 3), (5, 1)])
    exact(
        log,
        "missing_three",
        [high for d, j, k, low, high in rows if (d, j) == (3, 1)],
        [10, 6, 4, 5, 7],
    )
    exact(
        log,
        "cubic_margins",
        [min(r[3] - r[4] for r in rows if r[:2] == pair) for pair in degs],
        [2, 5, 19],
    )
    return rows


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
                pivots[i] = scale(v, fractions.Fraction(1, v[i]))
                break
    return len(pivots)


def size(m):
    return bin(m).count("1")


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def masks(n, k):
    if 0 <= k <= n:
        for c in itertools.combinations(range(n), k):
            yield sum(1 << i for i in c)


def inversions(order):
    return sum(x > y for i, x in enumerate(order) for y in order[i + 1 :])


def orientation(seq, primary):
    if primary:
        return sign(inversions(seq))
    # Parity by cycle decomposition, including nonconsecutive labels.
    perm = dict(zip(sorted(seq), seq))
    require(len(perm) == len(seq), "repeated permutation label")
    cycles = 0
    for x in seq:
        if x in perm:
            cycles += 1
            while x in perm:
                x = perm.pop(x)
    return sign(len(seq) - cycles)


def wedge_sign(a, b, primary):
    if a & b:
        return 0
    if primary:
        return sign(sum(size(b & ((1 << i) - 1)) for i in indices(a)))
    return orientation(tuple(indices(a)) + tuple(indices(b)), False)


def reduce_columns(columns, high, relations=False):
    # Fraction-free pivots. Optional source tracking gives a nullspace basis.
    pivots = {}
    kernel = []
    pivot = max if high else min
    for j, raw in enumerate(columns):
        col = dict(raw)
        source = {j: 1} if relations else None
        while col:
            i = pivot(col)
            if i not in pivots:
                pivots[i] = col, source
                break
            other, pre = pivots[i]
            common = math.gcd(other[i], col[i])
            a, b = other[i] // common, -col[i] // common
            if a != 1:
                col = scale(col, a)
                if relations:
                    source = scale(source, a)
            add(col, other, b)
            if relations:
                add(source, pre, b)
        if not col and relations:
            kernel.append(source)
    return len(pivots), kernel


def irank(columns, high=True):
    return reduce_columns(columns, high)[0]


def transpose(columns, n):
    out = [{} for i in range(n)]
    for i, column in enumerate(columns):
        for j, x in column.items():
            out[j][i] = x
    return out


def supports(primary, log):
    rows = []
    for n in (3, 4, 5):
        for neg in range(1 << n):
            for augmented in (False, True):
                if primary:
                    levels = [
                        [x for x in masks(n, r) if x & neg == neg]
                        for r in range(int(not augmented), n + 1)
                    ]
                    maps = [
                        {
                            v: {
                                v | 1 << i: sign(size(v & ((1 << i) - 1)))
                                for i in range(n)
                                if not v & (1 << i)
                            }
                            for v in layer
                        }
                        for layer in levels
                    ]
                    for prev, nxt in zip(maps, maps[1:]):
                        require(all(not act(nxt, c) for c in prev.values()), "Cech square")
                    ranks = [0] + [rank(cols.values()) for cols in maps]
                else:
                    # Relative simplicial chains, with forbidden faces omitted.
                    levels = [
                        [
                            face
                            for face in itertools.combinations(range(n), r)
                            if all(i in face for i in indices(neg))
                        ]
                        for r in range(int(not augmented), n + 1)
                    ]
                    ranks = [0]
                    for a, b in zip(levels, levels[1:]):
                        cols = [
                            {
                                v[:j] + v[j + 1 :]: sign(j)
                                for j in range(len(v))
                                if v[:j] + v[j + 1 :] in a
                            }
                            for v in b
                        ]
                        ranks.append(irank(cols))
                    ranks.append(0)
                h = [len(x) - ranks[j] - ranks[j + 1] for j, x in enumerate(levels)]
                expected = [0] * len(levels)
                expected[0] = int(not neg and not augmented)
                expected[-1] = int(neg + 1 == 1 << n)
                equal(h, expected, "Laurent support")
                rows.append((n, neg, augmented, h))
        for aug in (False, True):
            name = f"support_{n}_{int(aug)}"
            group = [h for m, j, a, h in rows if m == n and a == aug]
            exact(log, name + "_top", sum(row[-1] for row in group), 1)
            exact(log, name + "_bottom", sum(row[0] for row in group), int(not aug))
            exact(log, name + "_middle", sum(sum(row[1:-1]) for row in group), 0)
    return rows


def degrees(primary, log):
    rows = []
    for powers in itertools.product((1, 2, 3), repeat=5):
        weights = tuple(2 * x for x in powers)
        if primary:
            ext = collections.Counter(sum(weights[i] - 1 for i in indices(m)) for m in range(32))
            box = collections.Counter(
                2 * sum(t) for t in itertools.product(*(range(x) for x in powers))
            )
        else:
            # Multiply the Hilbert polynomials one variable at a time.
            ext, box = {0: 1}, {0: 1}
            for x in powers:
                ext = add(dict(ext), {j + 2 * x - 1: a for j, a in ext.items()})
                box = {
                    d: sum(box.get(d - 2 * j, 0) for j in range(x))
                    for d in range(0, max(box) + 2 * x, 2)
                }
        W = sum(weights)
        for row, top, count in ((ext, W - 5, 32), (box, W - 10, math.prod(powers))):
            equal((max(row), row[top], sum(row.values())), (top, 1, count), "monomial top")
            require(all(row[top - i] == row[i] for i in row), "monomial complement")
        equal(sum(a for j, a in ext.items() if j % 2), 16, "odd exterior half")
        for ell in range(12):
            D = ell + max(ext)
            equal((D, D + 5 - W, (D + 1) % 2), (ell + max(box) + 5, ell, ell % 2), "dual degree")
        rows.append((weights, sorted(ext.items()), sorted(box.items())))
    exact(log, "weight_profiles", len(rows), 243)
    exact(log, "intersection_length", sum(sum(n for j, n in b) for w, e, b in rows), 6**5)
    exact(log, "all_exterior_bases", sum(sum(n for j, n in e) for w, e, b in rows), 243 * 32)
    exact(log, "largest_top", rows[-1][1][-1], (25, 1))
    return rows


def bracketing(seq):
    if len(seq) == 1:
        yield int(seq[0] < 4), int(seq[0] >= 4), 1
        return
    for cut in range(1, len(seq)):
        for d, p, s in bracketing(seq[:cut]):
            for e, q, t in bracketing(seq[cut:]):
                yield d + e, (p + q) % 2, s * t * sign(p * e)


def postfix(n):
    # Enumerate full binary trees by legal stack programs.
    def visit(leaves, depth, code):
        if leaves == n and depth == 1:
            yield code
        if leaves < n:
            yield from visit(leaves + 1, depth + 1, code + (True,))
        if depth >= 2:
            yield from visit(leaves, depth - 1, code + (False,))

    return list(visit(0, 0, ()))


def stack_signs(seq, programs):
    for code in programs:
        stack = []
        values = iter(seq)
        swaps = 0
        for push in code:
            if push:
                i = next(values)
                stack.append((int(i < 4), int(i >= 4)))
            else:
                e, q = stack.pop()
                d, p = stack.pop()
                swaps += p * e
                stack.append((d + e, p + q))
        yield stack[0][0], stack[0][1] % 2, sign(swaps)


def products(primary, log):
    counts = []
    for n in (4, 5, 6):
        programs = None if primary else postfix(n)
        total = 0
        for seq in itertools.permutations(range(n)):
            exp = orientation(seq, primary)
            separated = orientation([x for x in seq if x < 4], primary) * orientation(
                [x for x in seq if x >= 4], primary
            )
            signs = bracketing(seq) if primary else stack_signs(seq, programs)
            for j, p, s in signs:
                equal((j, p, s * separated), (4, n % 2, exp), "connecting sign")
                total += 1
        counts.append(total)
        exact(log, f"all_products_{n}", total, math.factorial(n) * math.comb(2 * n - 2, n - 1) // n)
    exact(log, "all_bracketings", sum(counts), 32040)
    slots = [0] * 6
    positions = [0] * 6
    omitted = 0
    if primary:
        orders = itertools.permutations(range(6))
    else:
        orders = (t[:i] + (5,) + t[i:] for t in itertools.permutations(range(5)) for i in range(6))
    for seq in orders:
        pos = seq.index(5)
        positions[pos] += 1
        if pos < 3:
            require(1 <= sum(i < 4 for i in seq[:3]) <= 2, "scalar trace")
            continue
        require(2 <= sum(i < 4 for i in seq[:3]) <= 3, "intermediate triple")
        s = orientation(seq, primary)
        rest = seq[:pos] + seq[pos + 1 :]
        omitted += s * orientation(rest, primary)
        if primary:
            expanded = seq[3:pos] + seq[:3] + seq[pos + 1 :]
            t = orientation(expanded, True)
        else:
            t = orientation(rest, False) * sign(3 * (pos - 3))
        equal(s, t, "block sign")
        slots[pos] += s * t
    exact(log, "partial_permutations", positions, [120] * 6)
    exact(log, "partial_slots", slots, [0, 0, 0, 120, 120, 120])
    control(log, "moving_triple", sum(slots), omitted, lambda x: x == 360)
    return counts, positions, slots


def traces(primary, log):
    def det(v):
        if primary:
            return sign(inversions(v)) if len(dict.fromkeys(v)) == 6 else 0
        # Multiply basis vectors successively in the exterior algebra.
        mask, c = 0, 1
        for i in v:
            if mask & (1 << i):
                return 0
            c *= sign(size(mask >> i))
            mask |= 1 << i
        return c

    def insert(v, row, col):
        if primary:
            return sum(det(v[:j] + (row,) + v[j + 1 :]) for j, i in enumerate(v) if i == col)
        # The infinitesimal action on each column is a signed cofactor.
        return sum(sign(j) * det((row,) + v[:j] + v[j + 1 :]) for j, i in enumerate(v) if i == col)

    basis = tuple(range(6))
    tests = partial = nonzero = 0
    lists = [basis] + [basis[:i] + (j,) + basis[i + 1 :] for i in basis for j in basis if i != j]
    for row, col in itertools.product(basis, repeat=2):
        for v in lists:
            equal(insert(v, row, col), int(row == col) * det(v), "determinant identity")
            tests += 1
        for omit, r in itertools.product(basis, repeat=2):
            v = basis[:omit] + basis[omit + 1 :]
            lhs = int(row == col) * det(v + (r,))
            if primary:
                internal = int(r == col) * det(v + (row,))
                external = sum(
                    det(v[:j] + (row,) + v[j + 1 :] + (r,)) for j, i in enumerate(v) if i == col
                )
            else:
                external = sum(
                    sign(j) * det((row,) + v[:j] + v[j + 1 :] + (r,))
                    for j, i in enumerate(v)
                    if i == col
                )
                internal = -int(r == col) * det((row,) + v)
            equal(internal + external, lhs, "partial determinant")
            nonzero += int(internal != 0)
            partial += 1
    exact(log, "determinant_tests", tests, 1116)
    exact(log, "elementary_traces", partial, 1296)
    exact(log, "output_actions", nonzero, 36)
    exact(log, "repeated_input", det((0, 1, 2, 3, 4, 4)), 0)
    return tests, partial, nonzero


def frames(primary, log):
    slots = []
    orders = list(itertools.permutations(range(6)))
    odd = [m for m in range(32) if size(m) % 2]
    for insertion in range(-1, 6):
        answer = {}
        leaves = [1, 2, 4, 8, 16]
        if 0 <= insertion < 5:
            leaves[insertion] |= 96
        for seq in orders:
            sg = orientation(seq, primary)
            # For the inserted even pair only the frame vector selected by
            # the first triple can survive, and feedback has positive degree.
            if insertion < 0:
                candidates = odd
            elif 5 in seq[:3]:
                continue
            else:
                candidates = [sum(leaves[i] for i in seq[:3])]
            for label in candidates:
                inputs = leaves + [label | (96 if insertion == 5 else 0)]
                if primary:
                    a, b, c, d, e, f = (inputs[i] for i in seq)
                    if a | b | c != label:
                        continue
                    factor = wedge_sign(a, b, True) * wedge_sign(a | b, c, True)
                    factor *= wedge_sign(d, e, True) * wedge_sign(d | e, f, True)
                    add_term(answer, d | e | f, sg * factor)
                else:
                    words = [
                        tuple(x for i in block for x in indices(inputs[i]))
                        for block in (seq[:3], seq[3:])
                    ]
                    if tuple(sorted(words[0])) != tuple(indices(label)):
                        continue
                    if len(dict.fromkeys(words[1])) != len(words[1]):
                        continue
                    coef = math.prod(orientation(x, False) for x in words)
                    add_term(answer, sum(1 << i for i in words[1]), sg * coef)
        target = 31 if insertion < 0 else 127
        exact(log, f"frame_slot_{insertion + 1}", answer, {target: 360})
        slots.append(answer[target])
    return len(odd), slots


def diagram(primary, order, vertices, arity):
    # Outputs are the last 'vertices' labels. The terminal has no such label.
    n = len(order) - vertices
    blocks = [order[j : j + 3] for j in range(0, 3 * vertices, 3)]
    root = order[-arity:]
    if primary:
        pending = list(reversed(root))
        used, leaves = {}, []
        while pending:
            j = pending.pop()
            if j < n:
                leaves.append(j)
            else:
                require(j not in used, "feedback at root")
                used[j] = True
                pending.extend(reversed(blocks[j - n]))
    else:
        # Collapse completed vertices bottom up, leaving cycles untouched.
        known = {i: (i,) for i in range(n)}
        for _ in range(vertices):
            for j, block in enumerate(blocks):
                if n + j not in known and all(x in known for x in block):
                    known[n + j] = sum((known[x] for x in block), ())
        leaves = [v for i in root for v in known[i]]
    require(len(leaves) == len(dict.fromkeys(leaves)), "repeated leaf")
    if len(leaves) == n:
        return orientation(order, primary) * orientation(leaves, primary), ()
    # Check components not meeting the root by following outbound arrows.
    parent = [order.index(n + i) // 3 for i in range(vertices)]
    groups = {}
    for start in range(vertices):
        path, i = [], start
        while i < vertices and i not in path:
            path.append(i)
            i = parent[i]
        if i < vertices:
            key = min(path[path.index(i) :])
            groups.setdefault(key, []).append(start)
    for group in groups.values():
        count = sum(x < n for v in group for x in blocks[v])
        require(count == 2 * len(group) and 2 <= count <= 2 * vertices, "component leaves")
    missing = tuple(i for i in range(n) if i not in leaves)
    equal(len(missing), 2 * sum(map(len, groups.values())), "disconnected arity")
    return 0, missing


def grafts(primary, log):
    rows = []
    for s in range(1, 6):
        n = 2 * s + 1
        if primary:

            def place(positions, n=n, s=s):
                loc = {j: n + i for i, j in enumerate(positions)}
                it = iter(range(n))
                return tuple(loc[j] if j in loc else next(it) for j in range(3 * s))

            orders = (place(p) for p in itertools.permutations(range(3 * s), s - 1))
        else:
            # Grow the word by inserting the internal labels in numerical order.
            def insert(seq, i, s=s):
                if i == 3 * s:
                    yield seq
                else:
                    for p in range(len(seq) + 1):
                        yield from insert(seq[:p] + (i,) + seq[p:], i + 1)

            orders = insert(tuple(range(n)), n)
        total = trees = 0
        for order in orders:
            sg, missing = diagram(primary, order, s - 1, 3)
            if missing:
                require(len(missing) < n - 1, "top scalar in ternary tree")
            else:
                equal(sg, 1, "grafted permutation sign")
                trees += 1
            total += 1
        exact(log, f"all_slots_{s}", total * math.factorial(n), math.factorial(3 * s))
        exact(log, f"tree_count_{s}", s * trees, total)
        rows.append((s, total, trees))
    gaps = []
    for r in range(5, 101):
        s = (r - 1) // 2
        if primary:
            gap = 1 + math.comb(r, 2) - 2 * (3 * s + 1)
            even = 4 * (3 * s + 2)
            odd = 2 * (4 + 2 * (r + r % 2))
        else:
            gap = 2 * s * s - 5 * s - 1 if r % 2 else s * (2 * s - 3)
            even = 6 * r + 2 if r % 2 else 6 * r - 4
            odd = 4 * r + 8 + 4 * (r % 2)
        equal(gap, sum(range(r)) - 6 * s - 1, "primitive budget")
        equal((even, odd), (12 * s + 8, 8 * s + 16), "higher dimension bounds")
        require((gap <= 0) == (r == 5), "four-form exception")
        gaps.append((r, gap, even, odd))
    exact(log, "unique_exception", [r for r, g, e, o in gaps if g <= 0], [5])
    exact(log, "higher_range", len(gaps), 96)
    return rows, gaps


def symplectic(primary, log):
    rows = []
    tested = 0
    for l in range(1, 7):
        N = 1 << (2 * l)
        if primary:
            lower = [
                {m ^ q: 1 for q in (3 << (2 * i) for i in range(l)) if m & q == q} for m in range(N)
            ]
            raise_map = [
                {m | q: 1 for q in (3 << (2 * i) for i in range(l)) if not m & q} for m in range(N)
            ]
        else:
            # Contract an ordered word against the full alternating matrix.
            lower = []
            for m in range(N):
                w = tuple(indices(m))
                lower.append(
                    {
                        m ^ (1 << w[i]) ^ (1 << w[j]): sign(i + j - 1)
                        for i, j in itertools.combinations(range(len(w)), 2)
                        if w[i] ^ 1 == w[j]
                    }
                )
            raise_map = transpose(lower, N)
        for m in range(N):
            diff = add(act(lower, raise_map[m]), act(raise_map, lower[m]), -1)
            equal(diff, scale({m: 1}, l - size(m)), "symplectic commutator")
            tested += 1
        domain = list(masks(2 * l, 6))
        r = (
            rank(lower[m] for m in domain)
            if primary
            else irank(raise_map[m] for m in masks(2 * l, 4))
        )
        rows.append((2 * l, len(domain), r))
        exact(log, f"sixth_contraction_{l}", r, min(len(domain), math.comb(2 * l, 4)))
    exact(log, "commutator_coverage", tested, 5460)
    exact(log, "primitive_at_middle", lower[1365], {})
    exact(log, "middle_image", rows[-1], (12, 924, 495))
    return tested, rows


def pairings(primary, log):
    # The two-form on the ten products is the wedge pairing with a four-form.
    ranks = []
    pairs = list(itertools.combinations(range(5), 2))
    basis = list(masks(5, 2))
    coeffs = list(masks(5, 4))
    for v in itertools.product((-1, 0, 1), repeat=5):
        if primary:
            form = dict(zip(coeffs, v))
            cols = [
                {
                    i: wedge_sign(p, q, True) * form[p | q]
                    for i, p in enumerate(basis)
                    if not p & q and form[p | q]
                }
                for q in basis
            ]
            r = rank(cols)
        else:
            # Contraction of the volume with the vector indexed by the missing letter.
            vector = [sign(i) * v[coeffs.index(31 ^ (1 << i))] for i in range(5)]
            cols = []
            for p in pairs:
                col = {}
                for h, a in enumerate(vector):
                    if h not in p and a:
                        q = tuple(i for i in range(5) if i not in p and i != h)
                        col[q] = a * orientation((h,) + p + q, False)
                cols.append(col)
            r = irank(cols)
        equal(r, 6 if any(v) else 0, "four-form rank")
        ranks.append(r)
    exact(log, "all_four_forms", len(ranks), 243)
    exact(log, "nonzero_four_forms", ranks.count(6), 242)
    checks = 0
    for i, j in pairs:
        for l in range(5):
            if l in (i, j):
                continue
            if primary:
                r = rank([{l: 1}, {i: 1}, {j: -1}])
            else:
                # Transpose the three coefficients in the primitive basis.
                r = irank(
                    {h: sign(h == 2) for h, k in enumerate((l, i, j)) if k == t} for t in range(5)
                )
            equal(r, 3, "unit row independence")
            checks += 1
    exact(log, "unit_row", checks, 30)
    pair_ranks = []
    for s in range(1, 14):
        row = []
        for j in range(s + 1):
            if primary:
                cols = []
                for u, v in itertools.combinations(range(s), 2):
                    col = {}
                    if u < j:
                        col[u, v] = 1
                    if v < j:
                        col[v, u] = -1
                    cols.append(col)
                r = irank(cols)
            else:
                r = sum(s - u - 1 for u in range(j))
            equal(r, math.comb(s, 2) - math.comb(s - j, 2), "primitive pair rank")
            row.append(r)
            for a, b in ((6, 8), (6, 9), (7, 8)):
                rem = a + b - 1 - r - (b + 1 - s)
                equal(rem, a + s - 2 - r, "projected kernel rank")
                if s == 5 and j >= 4:
                    require(rem < 2 and a < 1 + r, "primitive count at five")
        pair_ranks.append(row)
    exact(log, "ten_tensors", pair_ranks[4][-1], 10)
    exact(log, "four_primitive_residues", pair_ranks[3][-1] + 1, 7)
    exact(log, "one_invisible_primitive", pair_ranks[4][-2], 10)
    candidates = (
        [(a, m - a) for m in range(16) for a in range(m + 1)]
        if primary
        else [(a, b) for a, b in itertools.product(range(16), repeat=2) if a + b < 16]
    )
    odd = [(a, b) for a, b in candidates if a >= 4 and b >= 12 and not b % 2]
    even = [(a, b) for a, b in candidates if a == b and b >= 7]
    exact(log, "pd_odd", odd, [])
    exact(log, "pd_even", even, [(7, 7)])
    exact(log, "pairing_required", min(2 * 11 - a - b for a, b in even), 8)
    exact(log, "unit_hyperbolic", irank([{i: 1} for i in range(6)] + [{10: 1}, {6: 1}]), 8)
    return ranks, checks, pair_ranks, odd, even


def chern_row(x, primary):
    a = [1, 0, 0, 0, 0]
    if primary:
        for d, m in sorted(x.items()):
            for _ in range(abs(m)):
                for j in range(4, 0, -1) if m > 0 else range(1, 5):
                    a[j] -= sign(m < 0) * d * a[j - 1]
    else:
        # Newton recurrence from the power sums of the formal roots.
        powers = [sum(m * (-d) ** j for d, m in x.items()) for j in range(5)]
        for i in range(1, 5):
            numerator = sum(sign(j - 1) * a[i - j] * powers[j] for j in range(1, i + 1))
            require(numerator % i == 0, "nonintegral Chern coefficient")
            a[i] = numerator // i
    return [sum(x.values())] + a[1:]


def projective(primary, log):
    def line(u):
        if primary:
            t = math.prod(u + i for i in range(1, 5))
            require(t % 24 == 0, "Euler divisibility")
            return t // 24
        return math.comb(u + 4, 4) if u >= 0 else math.comb(-u - 1, 4) if u < -4 else 0

    def euler(x, u):
        return sum(m * line(u - d) for d, m in x.items())

    def shift(x, d):
        return {i + d: m for i, m in x.items()}

    if primary:
        w = [{0: 1}]
        for i in range(1, 5):
            w.append(add({0: math.comb(5, i)}, shift(w[-1], -1), -1))
    else:
        w = [{-i: sign(i) * math.comb(5, j - i) for i in range(j + 1)} for j in range(5)]
    f, g = {0: 1, 1: 10, 2: 5}, {0: 5, 1: 10, 2: 1}
    y = add({0: 1, 3: 1}, shift(w[2], 1))
    x = add(dict(f), y, -1)
    by_exterior = add(dict(w[1]), shift(w[3], 1))
    p = {1: -1, 2: -1, 3: -1, 4: 6, 5: 1, 6: 1, 7: 1, 8: 1}
    q = {8 - i: m for i, m in p.items()}
    profiles = [(f, g, y, x), ({0: 1, 4: 12, 8: 1}, {3: 7, 4: 7}, p, q)]
    values = [chern_row(row, primary) for row in (y, x, p, q)]
    target = [
        [8, -12, 62, -180, 315],
        [8, -8, 27, -50, 61],
        [7, -44, 840, -9080, 60640],
        [7, -12, 72, -200, 480],
    ]
    for i, row in enumerate(values):
        control(
            log,
            f"chern_row_{i}",
            row,
            row[:-1] + [row[-1] + 1],
            lambda x, expected=target[i]: x == expected,
        )
    equal(chern_row(by_exterior, primary), values[1], "third exterior class")
    equal(chern_row(w[4], primary), chern_row({1: 1}, primary), "determinant twist")
    twists = []
    for u in range(-18, 19):
        equal(euler(w[4], u), line(u - 1), "Euler determinant")
        equal(euler(by_exterior, u), euler(x, u), "third exterior twist")
        for a, b, c, d in profiles:
            equal(add(dict(c), d), a, "even class")
            equal(euler(a, u), euler(c, u) + euler(d, u), "even Euler")
            equal(euler(b, u), euler(d, u) + euler(c, u + 1), "odd Euler twist")
        twists.append([euler(r, u) for r in (y, x, p, q)])
    exact(log, "Euler_range", len(twists), 37)
    exact(log, "negative_twist", line(-5), 1)
    exact(log, "virtual_minor_gap", 3 * sum(q.values()) + values[3][1], 9)
    return values, twists


def koszul_signs(primary, log):
    wedges, drops = [], []
    for j in range(5):
        if primary:
            drops.append(
                [
                    {m ^ (1 << j): sign(size(m & ((1 << j) - 1)))} if m & (1 << j) else {}
                    for m in range(32)
                ]
            )
            wedges.append(
                [
                    {m | (1 << j): wedge_sign(1 << j, m, True)} if not m & (1 << j) else {}
                    for m in range(32)
                ]
            )
        else:
            words = [tuple(indices(m)) for m in range(32)]
            row = [{m - (1 << j): sign(w.index(j))} if j in w else {} for m, w in enumerate(words)]
            drops.append(row)
            wedges.append(transpose(row, 32))
    count = pair = 0
    for i, j, m in itertools.product(range(5), range(5), range(32)):
        a = add(act(drops[i], wedges[j][m]), act(wedges[j], drops[i][m]))
        equal(a, {m: 1} if i == j else {}, "primitive homotopy")
        equal(add(act(drops[i], drops[j][m]), act(drops[j], drops[i][m])), {}, "Koszul square")
        count += 1
    for i, j, m in itertools.product(range(5), range(32), range(32)):

        def top(c, n, reverse):
            return sum(
                v * wedge_sign(n if reverse else t, t if reverse else n, primary)
                for t, v in c.items()
                if t | n == 31
            )

        equal(
            top(drops[i][j], m, False) + sign(size(j)) * top(drops[i][m], j, True),
            0,
            "pairing sign",
        )
        pair += 1
    q = [act(drops[2], act(drops[1], c)) for c in drops[0]]
    d = [{} for m in range(32)]
    for i, v in enumerate((1, -2, 3, 4, -7)):
        for m in range(32):
            add(d[m], drops[i][m], v)
            equal(add(act(drops[i], q[m]), act(q, drops[i][m])), {}, "higher cross term")
            require(all(size(t) + 4 == size(m) + 1 for t in q[m]), "higher degree")
    cone = [add(dict(c), {32 + i: v for i, v in b.items()}) for c, b in zip(d, q)]
    cone += [{32 + i: v for i, v in c.items()} for c in d]
    require(all(not act(cone, c) for c in cone), "cone square")
    exact(log, "localized_cone", irank(cone, primary), 32)
    exact(
        log,
        "localized_koszul",
        [irank(d[m] for m in range(32) if size(m) % 2 == i) for i in range(2)],
        [8, 8],
    )
    exact(log, "homotopies", count, 800)
    exact(log, "pairing_signs", pair, 5120)
    exact(log, "cone_fiber", 64 - 2 * irank(q), 56)
    exact(log, "three_contractions", [j for j, c in enumerate(q) if c], [7, 15, 23, 31])
    for i, j, r in itertools.product(range(6), range(6), range(4)):
        equal(sign((i + r) * (j + r) + r * (i + j)), sign(r) * sign(i * j), "suspension flip")
    trace = (
        sum(sign(size(m)) * sign(size(m)) for m in range(32))
        if primary
        else sum(math.comb(5, j) * sign(2 * j) for j in range(6))
    )
    exact(log, "signed_trace", trace, 32)
    return count, pair, trace, irank(q)


# Noncommuting words model the ordered Cech cup. Polynomial scalar f is central.
def pol(*words):
    p = {}
    for word in words:
        coef = -1 if word.startswith("-") else 1
        word = word.lstrip("-")
        add_term(p, "f" * word.count("f") + word.replace("f", ""), coef)
    return p


def times(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            add(out, pol(i + j), a * b)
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
            term = times(times(pol(word[:i]), rules.get(char, {})), pol(word[i + 1 :]))
            add(out, term, k)
            if char in odd:
                k = -k
    return out


def recursive_derivative(p, rules, odd):
    def split(word):
        if len(word) < 2:
            return rules.get(word, {})
        left, right = word[:-1], word[-1:]
        first = times(split(left), pol(right))
        return add(first, times(pol(left), split(right)), sign(sum(x in odd for x in left)))

    out = {}
    for word, c in p.items():
        add(out, split(word), c)
    return out


def obstruction(primary, log):
    differentiate = deriv if primary else recursive_derivative
    observations = {}

    def word_test(name, message, observed, expected, corrupted):
        observations[name] = sorted(observed.items())
        equal(observed, expected, message)
        control(log, name, observed, corrupted, lambda x: x == expected)

    # a = alpha, b = B_i, z = lambda(alpha), l = lambda(v), r = lambda(u_i)
    # j = lambda(B_i), g = iota(gamma), h = iota(gamma_i), t = zeta
    rules = {
        "b": pol("fa"),
        "l": pol("z"),
        "r": pol("j", "-fl"),
        "j": pol("fz"),
        "g": pol("za", "-az"),
        "h": pol("ja", "-bz", "-fg"),
        "t": pol("la", "-al", "-g"),
    }
    odd = "bljg"

    def d(p):
        return differentiate(p, rules, odd)

    for char in rules:
        equal(d(d(pol(char))), {}, "inconsistent lift differential")
    word_test(
        "wedge_contraction",
        "wrong second contraction sign",
        d(pol("g")),
        pol("za", "-az"),
        pol("za", "az"),
    )
    word_test(
        "ordered_cup",
        "missing commutator in correction",
        d(pol("la", "-al", "-g")),
        {},
        d(pol("la", "-g")),
    )
    word_test(
        "local_scalar",
        "lambda of the first lift omits the scalar term",
        d(pol("r", "")),
        pol("j", "-fl"),
        pol("j"),
    )
    word_test(
        "gamma_correction",
        "the third obstruction was not closed",
        d(pol("ja", "-bz", "-fg")),
        {},
        d(pol("ja", "-bz")),
    )
    word_test(
        "theta_local",
        "the local coordinate contribution was omitted",
        d(pol("h", "-ra", "-bl", "-ft")),
        {},
        d(pol("h", "-bl", "-ft")),
    )
    word_test(
        "theta_right",
        "the right cup is in the wrong order",
        d(pol("h", "-ra", "-bl", "-ft")),
        {},
        d(pol("h", "-ra", "-lb", "-ft")),
    )
    word_test(
        "theta_zeta",
        "uncancelled scalar homotopy",
        d(pol("h", "-ra", "-bl", "-ft")),
        {},
        d(pol("h", "-ra", "-bl", "ft")),
    )
    # Summed symbols B=sum(g_i B_i), R=sum(g_i l_i), H=sum(g_i iota gamma_i).
    # The other scalar terms vanish by sum(g_i f_i)=0.
    rules.update(q=pol("-B"), R=pol("J"), H=pol("Ja", "-Bz"))
    odd += "BJ"
    theta = pol("H", "-Ra", "-Bl")
    iq = pol("a", "-Ra", "-qz", "H")
    equal(d(theta), {}, "summed theta must be closed")
    equal(d(iq), {}, "contracted square must be closed")
    word_test(
        "last_boundary",
        "the coefficient of the unit was lost",
        sum_vectors(iq, d(pol("ql")), minus(theta)),
        pol("a"),
        sum_vectors(iq, minus(d(pol("ql"))), minus(theta)),
    )
    # Uncontracted exterior cup and lift identities.
    ur = {"b": pol("fa"), "g": pol("aa"), "h": pol("ba", "-fg"), "q": pol("-B"), "H": pol("Ba")}

    def du(p):
        return differentiate(p, ur, "bgB")

    word_test(
        "cup_square",
        "exact square was treated as a zero cochain",
        du(du(pol("h"))),
        {},
        du(pol("ba")),
    )
    word_test(
        "q_cocycle",
        "wrong sign on the corrected two-cochain",
        du(pol("qa", "H")),
        {},
        du(pol("qa", "-H")),
    )
    word_test(
        "syzygy",
        "two scalar differentials fail to compose to zero",
        sum_vectors(pol("ff"), pol("-ff")),
        {},
        pol("ff"),
    )
    shifts = []
    for x in range(2, 28, 2):
        for y in range(1, x, 2):
            if primary:
                fi, gi = y + 1, x + 1 - y
                eta = -1
                v = eta - 1
                ui = y - 1
                gamma = fi + 2 * v
                row = (v, ui, gi + ui, gamma, gi + gamma, gamma - x)
            else:
                row = (-2, y - 1, x, y - 3, x - 2, -2 - (x + 1 - y))
            equal(row[2], x, "lift of first even generator")
            require(row[-1] < -2 and -4 - x < -2, "correction degree")
            shifts.append(row)
    exact(log, "cup_degrees", len(shifts), 91)
    exact(log, "theta_degree", max(x[-1] for x in shifts), -4)
    return observations, shifts


def alternations(primary, log):
    rows = []
    for vertices, terminal in ((1, 2), (1, 3), (2, 1), (1, 4)):
        n = 3 * vertices + terminal
        rooted = loops = vanishing = 0
        for order in itertools.permutations(range(n)):
            value, missing = diagram(primary, order, vertices, terminal)
            if not missing:
                rooted += value
            elif n == 7 and vertices == 1 and missing == (4, 5):
                equal(sorted(order[:3]), [4, 5, 6], "two-section loop")
                loops += (
                    orientation(order, primary)
                    * orientation(order[:3], primary)
                    * orientation(order[3:], primary)
                )
            else:
                index = sum(i < 4 for i in missing)
                require(1 <= index <= 3 or index == 4 and -4 > -10, "scalar residue")
                vanishing += 1
        rows.append((rooted, loops, vanishing))
        exact(
            log,
            f"rooted_{vertices}_{terminal}",
            rooted,
            sign(vertices * (terminal - 1)) * terminal * math.factorial(n - 1),
        )
        exact(
            log,
            f"feedback_{vertices}_{terminal}",
            abs(rooted) + abs(loops) + vanishing,
            math.factorial(n),
        )
    exact(log, "two_sections", rows[-1][:2], (-2880, 144))
    exact(log, "two_section_ratio", rows[-1][0] + 20 * rows[-1][1], 0)
    control(log, "triple_products", abs(rows[-1][0] + 6 * rows[-1][1]), 0, positive)
    exact(log, "five_to_seven", sum(math.factorial(i) for i in range(5, 8)), 5880)
    # Infinitesimal determinant action on a plane and the two triangular blocks.
    cases = 0
    for a, b, c, d in itertools.product(range(-2, 3), repeat=4):
        if primary:
            for x, y in itertools.product(((1, 0), (0, 1)), repeat=2):

                def det(v, w):
                    return v[0] * w[1] - v[1] * w[0]

                def apply(v, a=a, b=b, c=c, d=d):
                    return a * v[0] + b * v[1], c * v[0] + d * v[1]

                equal(det(apply(x), y) + det(x, apply(y)), (a + d) * det(x, y), "plane volume")
            cols = [{0: 1, 2: a, 3: c}, {1: 1, 2: b, 3: d}, {2: 1}, {3: 1}]
            equal(irank([{j: v for j, v in col.items() if v} for col in cols]), 4, "two edge lists")
        else:
            equal(
                (1 + a) * (1 + d) - b * c - 1 - (a * d - b * c),
                a + d,
                "linear determinant coefficient",
            )
            block = ((1, 0, 0, 0), (0, 1, 0, 0), (a, b, 1, 0), (c, d, 0, 1))
            det4 = sum(
                sign(inversions(p)) * math.prod(block[i][j] for i, j in enumerate(p))
                for p in itertools.permutations(range(4))
            )
            equal(det4, 1, "simultaneous splitting")
        eq = ((a, b), (c, -a))
        square = [
            sum(eq[i][k] * eq[k][j] for k in range(2))
            for i, j in itertools.product(range(2), repeat=2)
        ]
        equal(square, [a * a + b * c, 0, 0, a * a + b * c], "trace-free square")
        cases += 1
    exact(log, "plane_and_splitting", cases, 625)
    for u, v in itertools.product(range(1, 9), repeat=2):
        A = [[(i + 2) * (j - 1) + 1 for j in range(v)] for i in range(u)]
        B = [[3 - j + 2 * i for j in range(u)] for i in range(v)]

        def trace(P, Q):
            if primary:
                return sum(sum(P[i][j] * Q[j][i] for j in range(len(Q))) for i in range(len(P)))
            return sum(x * y for row, col in zip(P, zip(*Q)) for x, y in zip(row, col))

        equal(trace(A, B), trace(B, A), "rectangular trace")
    return rows, cases


def descent(primary, log):
    rows = []
    for n in range(1, 6):
        for steps in itertools.product((0, 1), repeat=n - 1):
            if primary:
                cols = [{}] + [{j: 1} if t else {} for j, t in enumerate(steps)]
                null = [i for i, x in enumerate(cols) if not x]
                image = dict.fromkeys(j for c in cols for j in c)
                overlap = sum(i in image for i in null)
                r = irank(cols)
            else:
                # Every nontrivial Jordan string contributes one intersection.
                runs = "".join(str(i) for i in steps).split("0")
                r = sum(len(t) for t in runs)
                overlap = sum(bool(t) for t in runs)
            equal(r == 0, overlap == 0, "nilpotent descent")
            rows.append((n, steps, r, overlap))
    exact(log, "nilpotent_strings", len(rows), 31)
    exact(log, "zero_lowering", sum(r == 0 for n, s, r, o in rows), 5)
    exact(log, "hypersurface_total", 2 * 2 * ((1 + 2) + 5), 32)
    thresholds = []
    for minor in range(1, 9):
        maxima = [
            major
            for major in range(minor, 35 * minor + 1)
            if (32 * (major - minor) <= 30 * (major + minor) if primary else major <= 31 * minor)
        ]
        thresholds.append(max(maxima))
    exact(log, "Euler_threshold", thresholds, [31 * i for i in range(1, 9)])
    return rows, thresholds


def diagonal(actions, primary):
    # Compute the signed flip sectors on the Koszul differences. On the
    # second route reduce in the quotient identifying (j,i) with +/- (i,j).
    n = len(actions[0])
    data = []
    for eps in (1, -1):
        dims, ranks = [], [0]
        previous = {}
        for p in range(6):
            flip = eps * sign(p)
            matrix = {}
            for m in masks(5, p):
                for i, j in itertools.product(range(n), repeat=2):
                    if not primary and (j < i or (i == j and flip == -1)):
                        continue
                    col = {}
                    for a, t in enumerate(indices(m)):
                        rest = m - (1 << t)
                        for u, v, c in ((actions[t][i], j, sign(a)), (i, actions[t][j], -sign(a))):
                            if min(u, v) < 0:
                                continue
                            if not primary and v < u:
                                u, v, c = v, u, -flip * c
                            if primary or u != v or flip < 0:
                                add_term(col, (rest, u, v), c)
                    matrix[m, i, j] = col
            require(all(not act(previous, col) for col in matrix.values()), "diagonal square")
            if primary:

                def project(m, i, j, flip=flip):
                    return add({(m, i, j): 1}, {(m, j, i): flip})

                pc = [project(*key) for key in matrix]
                restricted = [act(matrix, c) for c in pc]
                for (m, i, j), v in zip(matrix, restricted):
                    w = {}
                    for (h, u, t), z in matrix[m, i, j].items():
                        add_term(w, (h, u, t), z)
                        add_term(w, (h, t, u), -flip * z)
                    equal(v, w, "flip commutes with differential")
                dims.append(irank(pc))
                ranks.append(irank(restricted))
            else:
                dims.append(len(matrix))
                ranks.append(rank(matrix.values()))
            previous = matrix
        ranks.append(0)
        data.append(tuple(dims[i] - ranks[i + 1] - ranks[i + 2] for i in range(6)))
    return data


def tor(primary, log):
    rows = []
    for n, active in ((1, 0), (2, 0), (2, 1), (3, 2)):
        # Square-zero variables carrying the bottom to independent socle vectors.
        actions = [[(t + 1 if t < active and i == 0 else -1) for i in range(n)] for t in range(5)]
        dual = [[row.index(i) if i in row else -1 for i in range(n)] for row in actions]
        table = diagonal(actions, primary)
        opposite = diagonal(dual, primary)
        key = f"tor_{n}_{active}"
        for k, eps in enumerate((1, -1)):
            x, y = table[k], table[1 - k]
            exact(log, key + f"_residue_{k}", x, opposite[1 - k][::-1])
            exact(log, key + f"_Euler_{k}", sum(sign(i) * v for i, v in enumerate(x)), 16 * eps * n)
            for d in (6, 8, 12):
                k2 = d * n - (x[0] + y[0]) + x[1] + y[1]
                h = (x[4], x[3] + k2 - x[2], y[1])
                equal(
                    h[0] - h[1] + h[2],
                    (16 * eps - d) * n + y[0] + opposite[1 - k][0],
                    "exterior and symmetric length formula",
                )
        rows.append(table)
    exact(log, "tor_point", rows[0], [(1, 0, 10, 0, 5, 0), (0, 5, 0, 10, 0, 1)])
    # A split strand of the four-term sequence of squares. Enumerate tensor
    # coordinates, including odd diagonals. The independent route uses
    # orbit counts for the graded flip instead of projector matrices.
    strands = []
    for flags, r, eps in itertools.product(range(8), range(1, 4), (1, -1)):

        def sector(indices0, val, flags=flags):
            if primary:
                cols = []
                for i, j in itertools.product(indices0, repeat=2):
                    coeff = val * sign(((flags >> i) & 1) * ((flags >> j) & 1))
                    cols.append(add({(i, j): 1}, {(j, i): coeff}))
                return irank(cols)
            a = len(indices0)
            return math.comb(a, 2) + sum(sign((flags >> i) & 1) == val for i in indices0)

        lost = sector(range(r), -eps)
        full = sector(range(3), eps)
        quotient = sector(range(r, 3), eps)
        equal(lost + full - quotient, 3 * r, "split symmetric/exterior filtration")
        strands.append((flags, r, eps, lost, full, quotient))
    exact(log, "split_square_strands", len(strands), 48)
    return rows, strands


def exterior_derivation(n, images, primary, odd=True):
    cols = [{}]
    for m in range(1, 1 << n):
        col = {}
        if primary:
            for pos, i in enumerate(indices(m)):
                other = m ^ (1 << i)
                for v, c in images.get(i, {}).items():
                    before = m & ((1 << i) - 1)
                    sg = sign(pos * int(odd) + size(before) * size(v))
                    add_term(col, other | v, c * sg * wedge_sign(v, other, True))
        else:
            # Split off the first letter, recurse on its suffix.
            first = m & -m
            tail = m ^ first
            for v, c in images.get(first.bit_length() - 1, {}).items():
                add_term(col, v | tail, c * wedge_sign(v, tail, False))
            for v, c in cols[tail].items():
                add_term(col, v | first, c * sign(odd) * wedge_sign(first, v, False))
        cols.append(col)
    return cols


def check_complex(cols, degrees):
    for j, col in enumerate(cols):
        require(all(degrees[i] == degrees[j] + 1 for i in col), "chain degree")
        require(not act(cols, col), "nonzero differential square")


def dimensions(cols, degrees, primary):
    counts = collections.Counter(degrees)
    by_degree = {}
    for d, c in zip(degrees, cols):
        if c:
            by_degree.setdefault(d, []).append(c)
    for i, block in by_degree.items():
        r = irank(block, primary)
        counts[i] -= r
        counts[i + 1] -= r
    require(min(counts.values()) >= 0, "negative cohomology")
    return [counts[i] for i in range(max(counts) + 1)]


def extension(primary, deg, delta, actions, weights):
    n = len(deg)
    check_complex(delta, deg)
    for j, op in enumerate(actions):
        for i, c in enumerate(op):
            require(all(deg[t] == deg[i] + weights[j] for t in c), "Euler action degree")
            equal(act(delta, c), act(op, delta[i]), "closed Euler action")
            for other in actions[:j]:
                equal(act(other, c), act(op, other[i]), "commuting parameters")
    D0 = dimensions(delta, deg, primary)
    top = max(i for i, x in enumerate(D0) if x)
    dim = 32 * n
    if primary:
        d0, d1, degs = [], [], []
        for m in range(32):
            shift = sum(weights[i] - 1 for i in indices(m))
            for j in range(n):
                degs.append(shift + deg[j])
                d0.append({m * n + k: v for k, v in delta[j].items()})
                col = {}
                for pos, i in enumerate(indices(m)):
                    for k, v in actions[i][j].items():
                        add_term(col, (m ^ (1 << i)) * n + k, v * sign(deg[j] + pos))
                d1.append(col)
        # Rank on vertical homology from the doubled matrix.
        block = [{i + dim: v for i, v in c.items()} for c in d0]
        block.extend(add(dict(a), {i + dim: v for i, v in b.items()}) for a, b in zip(d0, d1))
        page_rank = irank(block) - 2 * irank(d0)
    else:
        degs, d0, d1 = list(deg), list(delta), [{} for j in deg]
        for op, w in zip(actions, weights):
            prev = len(degs)
            for j in range(prev):
                above = {prev + i: v for i, v in d1[j].items()}
                add(above, {j - j % n + i: v for i, v in op[j % n].items()}, sign(degs[j]))
                d1.append(above)
                d0.append({prev + i: v for i, v in d0[j].items()})
                degs.append(degs[j] + w - 1)
        # Rank of im(delta)+d1(ker delta) modulo im(delta).
        r, kernel = reduce_columns(delta, False, True)
        cols = list(d0)
        for m in range(32):
            cols.extend(act(d1, {m * n + i: v for i, v in x.items()}) for x in kernel)
        page_rank = irank(cols, False) - 32 * r
    full = [add(dict(a), b) for a, b in zip(d0, d1)]
    check_complex(full, degs)
    H = dimensions(full, degs, primary)
    D = top + sum(weights) - 5
    equal((max(i for i, x in enumerate(H) if x), H[D]), (D, D0[top]), "Gysin top")
    M, N = sum(D0[::2]), sum(D0[1::2])
    E2 = 32 * (M + N) - 2 * page_rank
    h = sum(H)
    require(h * (M + N) >= 32 * abs(M - N) and 0 < h <= E2 <= 32 * (M + N), "Euler and page bounds")
    return (M, N, top, D0[top], E2, h), H, full


def ext_model(primary, cut, second, twist):
    n = 5 if second is None else 6
    basis = [z for z in range(1 << n) if size(z) <= cut]
    index = {x: i for i, x in enumerate(basis)}
    images = {4: {3: 1}}
    if second is not None:
        images[5] = {second: 1}
    diff = exterior_derivation(n, images, primary)
    d = [{index[y]: c for y, c in diff[x].items() if y in index} for x in basis]
    last = () if second is None else (17 if second == 12 else 12,)
    if twist:
        last += (18,)
    actions = []
    for terms in ((5,), (9,), (6,), (10,), last):
        op = [
            {index[x | y]: wedge_sign(x, y, primary) for y in terms if not x & y and x | y in index}
            for x in basis
        ]
        actions.append(op)
    equal(irank(d + [a[0] for a in actions]) - irank(d), 4 + int(bool(last)), "Euler independence")
    return extension(primary, list(map(size, basis)), d, actions, (2,) * 5)


def examples(primary, log):
    row, H, cols = ext_model(primary, 5, None, False)
    totals = (32 * sum(row[:2]), row[-2], row[-1])
    exact(log, "principal_pages", totals, (768, 488, 440))
    exact(log, "principal_betti", H, [1, 5, 21, 56, 88, 98, 88, 56, 21, 5, 1])

    def mon(*w):
        return {sum(1 << i for i in w): orientation(w, primary)}

    vec = add(add(mon(0, 7, 8), mon(4, 2, 8)), mon(4, 3, 7), -1)
    target = mon(4, 1, 2, 3)
    control(
        log,
        "second_differential",
        act(cols, vec),
        act(cols, add(dict(vec), mon(4, 3, 7), 2)),
        lambda x: x == scale(target, -2),
    )
    base = exterior_derivation(5, {4: {3: 1}}, primary)
    basis2 = list(masks(5, 2))
    if primary:
        cycles = [{x: 1} for x in basis2 if not base[x]]
        equal(len(cycles) + irank(base[x] for x in basis2), 10, "cycle basis")
    else:
        ker = reduce_columns([base[x] for x in basis2], False, True)[1]
        cycles = [{basis2[i]: v for i, v in c.items()} for c in ker]
    killed = [base[x] for x in masks(5, 3)]
    for t in (5, 9, 6, 10):
        for c in cycles:
            killed.append({t | i: v * wedge_sign(t, i, primary) for i, v in c.items() if not i & t})
    exact(log, "surviving_target", irank(killed + [target]) - irank(killed), 1)
    # The twisted extension and the Jordan derivation give the same ranks.
    twist = exterior_derivation(7, {i: {1 | (1 << (i - 1)): 1} for i in range(2, 7)}, primary)
    check_complex(twist, list(map(size, range(128))))
    jordan = exterior_derivation(6, {i: {1 << (i - 1): 1} for i in range(1, 6)}, primary, False)
    jr = [irank((jordan[m] for m in masks(6, q)), primary) for q in range(7)]
    exact(log, "Jordan_ranks", jr, [0, 5, 12, 17, 12, 5, 0])
    equal(irank(twist), sum(jr), "triangular extension")
    exact(log, "triangular_total", 128 - 2 * sum(jr), 26)
    sq = extension(
        primary, [0, 2, 1], [{}, {}, {}], [[{1: 1}, {}, {}]] + [[{}, {}, {}]] * 4, (2,) * 5
    )[0]
    exact(log, "different_annihilators", sq, (2, 1, 2, 1, 64, 64))
    data = [
        ext_model(primary, c, s, t)[0]
        for c, s, t in itertools.product(range(2, 7), (12, 17), (False, True))
    ]
    exact(
        log,
        "truncated_exterior",
        [r[-2:] for r in data],
        [(514, 514)] * 4
        + [(738, 738)] * 2
        + [(666, 666), (642, 642)]
        + [(690, 690)] * 2
        + [(698, 692), (674, 668)]
        + [(658, 646)] * 3
        + [(610, 598)]
        + [(628, 616)] * 3
        + [(580, 568)],
    )
    exact(log, "multiple_tops", sum(r[3] > 1 for r in data), 16)
    # Squarefree polynomial basis, with odd copy modulo t_2 and dv=t_1 t_2.
    even, odd = list(range(32)), [i for i in range(32) if not i & 2]
    indices0 = {m: i + 32 for i, m in enumerate(odd)}
    d = [{} for i in even] + [{m | 3: 1} if not m & 3 else {} for m in odd]
    actions = []
    for t in (1, 2, 4, 8, 16):
        op = [{m | t: 1} if not m & t else {} for m in even]
        op += [{indices0[m | t]: 1} if not m & t and m | t in indices0 else {} for m in odd]
        actions.append(op)
    quotient = extension(
        primary, [2 * size(i) for i in even] + [3 + 2 * size(i) for i in odd], d, actions, (2,) * 5
    )[0]
    exact(log, "polynomial_quotient", quotient, (24, 8, 11, 1, 80, 64))
    return totals, H, jr, sq, data, quotient


def box_strand(E, O, primary):
    # Common multidegree of a monomial, its exterior letters and possibly v.
    # E and O are the allowed masks in the polynomial and square-zero copies.
    def deletion(row, allowed):
        if primary:
            return {
                row ^ (1 << i): sign(j)
                for j, i in enumerate(indices(row))
                if row ^ (1 << i) in allowed
            }
        return {
            x: sign(size(x & ((row ^ x) - 1)))
            for x in allowed
            if x & row == x and size(x) + 1 == size(row)
        }

    def subcomplex(allowed):
        return {m: deletion(m, allowed) for m in allowed}

    left, right = subcomplex(E), subcomplex(O)
    pages = (
        subcomplex([m for m in E if m not in right]),
        subcomplex([m for m in O if m not in left]),
    )
    page = 0
    for mat in pages:
        if primary:
            r = irank(mat.values())
        else:
            r = irank(({j: c[i] for j, c in mat.items() if i in c} for i in mat), False)
        page += len(mat) - 2 * r
    odd_tor = len(O) - 2 * irank(right.values(), primary)
    if primary:
        full = dict(left)
        for m, c in right.items():
            col = {x + 32: -v for x, v in c.items()}
            if m in left:
                col[m] = 1
            full[m + 32] = col
        require(all(not act(full, c) for c in full.values()), "box differential square")
        parts = collections.Counter(size(m) for m in full)
        for q in tuple(parts):
            r = irank(c for m, c in full.items() if size(m) == q)
            parts[q] -= r
            parts[q - 1] -= r
        edge = 0
        if 0 in right and 0 not in left:
            images = [c for m, c in full.items() if size(m) == 2]
            edge = irank(images + [{32: 1}]) - irank(images)
    else:
        # Long exact sequence for the two copies. Compute the map from
        # cycles on the right to the left modulo its boundaries in each length.
        parts = collections.Counter()
        edge = 0
        for q in range(6):
            b = [m for m in E if size(m) == q]
            o = [m for m in O if size(m) == q]
            if not b and not o:
                continue
            incoming = [left[m] for m in E if size(m) == q + 1]
            outgoing = [right[m] for m in o]
            r, kernel = reduce_columns(outgoing, False, True)
            lift = [{o[j]: v for j, v in c.items() if o[j] in left} for c in kernel]
            rank_b = irank(incoming, False)
            loss = irank(incoming + lift, False) - rank_b
            parts[q] += len(b) - irank(left[m] for m in b) - rank_b - loss
            parts[q + 1] += len(o) - r - irank(right[m] for m in O if size(m) == q + 1) - loss
            if q == 0 and 0 in right and 0 not in left:
                # The pure odd bottom dies iff it can be hit while the
                # even component of the same boundary is zero.
                lifts = [({m: 1} if m in left else {}) for m in O if size(m) == 1]
                into_one = [left[m] for m in E if size(m) == 2]
                cond = reduce_columns(into_one + lifts, False, True)[1]
                edge = int(
                    not any(sum(v for j, v in c.items() if j >= len(into_one)) for c in cond)
                )
    require(min(parts.values()) >= 0 and sum(parts.values()) <= page, "box homology")
    return tuple(sorted((j, x) for j, x in parts.items() if x)), page, odd_tor, edge


def box_data(caps, powers, odd, primary, cache):
    def rectangle(bounds):
        return itertools.product(*(range(c + 1) for c in bounds))

    def plus(x, y):
        return tuple(a + b for a, b in zip(x, y))

    even = tuple(rectangle(caps))
    odd_shift = tuple(plus(x, powers) for x in odd)
    left = dict.fromkeys(even)
    right = dict.fromkeys(odd_shift)
    survivors = [(x, 0) for x in left if x not in right] + [(x, 1) for x in right if x not in left]
    bits = [(m, tuple((m >> i) & 1 for i in range(5))) for m in range(32)]
    blocks = {}
    for j, group in enumerate((even, odd_shift)):
        for m, vec in bits:
            for x in group:
                degree = plus(x, vec)
                if degree not in blocks:
                    blocks[degree] = ([], [])
                blocks[degree][j].append(m)
    total, page, odd_tor, edge = [], 0, 0, 0
    for degree, (a, b) in blocks.items():
        key = (tuple(a), tuple(b))
        if key not in cache:
            cache[key] = box_strand(*key, primary)
        parts, length, tor, added = cache[key]
        total.extend((degree, q, count) for q, count in parts)
        page += length
        odd_tor += tor
        edge += added
    h = sum(c for d, q, c in total)
    transferred = (32 + odd_tor - h) // 2
    require(
        0 <= transferred <= 16 and odd_tor >= 32 and h == 32 + odd_tor - 2 * transferred,
        "isotropic cone",
    )
    rows = []
    for weights in ((2,) * 5, (2, 4, 2, 4, 2)):

        def weight(x, weights=weights):
            return sum(a * b for a, b in zip(x, weights))

        hist = collections.Counter(weight(x) - v for x, v in survivors)
        top = max(hist)
        actual = collections.Counter()
        for x, q, count in total:
            actual[weight(x) - q] += count
        equal((max(actual), actual[max(actual)]), (top + sum(weights) - 5, hist[top]), "box top")
        equal(sum(sign(i) * x for i, x in actual.items()), 0, "box balance")
        if primary:
            moment = sum(sign(i) * i * x for i, x in actual.items())
        else:
            moment = sum(sign(q) * c * (2 * sum(x) - q) for x, q, c in total)
        require((moment + h // 2) % 2 == 0, "integral kernel rank")
        a = (moment + h // 2) // 2
        b = h // 2 - a
        M, N = (sum(x for i, x in hist.items() if i % 2 == p) for p in (0, 1))
        nonpd = bool(N) and (top % 2 == 0 or hist[top] > 1 or M != N)
        require(32 <= h <= page and min(a, b) > 0, "box bounds")
        rows.append((top, hist[top], hist[top - 1], a, b, h, page, edge, nonpd, M, N, transferred))
    return rows


def boxes(primary, log):
    profiles = (
        ((1, 1, 1, 2, 2), (1, 1, 1, 0, 0)),
        ((1, 1, 2, 2, 2), (1, 0, 1, 1, 0)),
        ((2, 2, 2, 2, 2), (1, 1, 1, 0, 0)),
        ((2, 2, 2, 2, 2), (2, 1, 0, 0, 0)),
        ((3, 2, 2, 1, 1), (3, 0, 0, 0, 0)),
        ((2, 2, 1, 1, 1), (2, 0, 0, 0, 0)),
    )
    rows, inputs, cache = [], {}, {}
    for caps, powers in profiles:
        corners = tuple(caps[:i] + (caps[i] - 1,) + caps[i + 1 :] for i in range(2))
        for cut in (0, 1, 2, 3, 4, 5, 6, sum(caps) - 1, sum(caps), corners, corners[:1]):

            def keep(x, powers=powers, caps=caps, cut=cut):
                if all(i + j <= h for i, j, h in zip(x, powers, caps)):
                    return True
                if isinstance(cut, int):
                    return sum(x) <= cut
                return any(all(i <= h for i, h in zip(x, b)) for b in cut)

            odd = tuple(x for x in itertools.product(*(range(c + 1) for c in caps)) if keep(x))
            key = caps, powers, odd
            if key not in inputs:
                inputs[key] = box_data(caps, powers, odd, primary, cache)
            rows.extend(inputs[key])
    unique = [x for pair in inputs.values() for x in pair]

    def stats(group):
        return (len(group), sum(r[8] for r in group), sum(r[5] < r[6] for r in group))

    exact(log, "CDGA_runs", stats(rows), (132, 106, 78))
    exact(log, "CDGA_inputs", stats(unique), (126, 102, 76))
    exact(log, "CDGA_mixed", sum(r[10] > 0 for r in rows), 118)
    exact(log, "single_corner", rows[20][5:7], (64, 104))
    exact(log, "even_socle", rows[68][-1], 8)
    exact(log, "box_kernels", rows[68][3:5], (20, 19))
    exact(log, "box_equality", rows[88][3:6], (8, 8, 32))
    exact(log, "one_generator", rows[68][9:11], (189, 1))
    return stats(rows), stats(unique), rows


def contraction_matrix(row, primary):
    if primary:
        return [
            {m ^ p: v * wedge_sign(p, m ^ p, True) for p, v in row if m & p == p} for m in range(32)
        ]
    # Transpose of left exterior multiplication.
    left = [{} for i in range(32)]
    for p, v in row:
        for i in range(32):
            if not i & p:
                left[i][i | p] = v * wedge_sign(p, i, False)
    return transpose(left, 32)


def supports_of(monomials, bound, primary):
    if primary:
        for n in range(1, bound + 1):
            yield from itertools.combinations(monomials, n)
    else:
        for mask in range(1, 1 << len(monomials)):
            if size(mask) <= bound:
                yield tuple(monomials[i] for i in indices(mask))


def straights(primary, log):
    regular = [contraction_matrix(((1 << i, 1),), primary) for i in range(5)]
    hist = collections.Counter()
    short = []
    for q in range(1, 6):
        monomials = [m for m in range(32) if size(m) == q]
        for chosen in supports_of(monomials, len(monomials), primary):
            row = tuple((m, sign(monomials.index(m) + i)) for i, m in enumerate(chosen))
            op = contraction_matrix(row, primary)
            r = irank(op, primary)
            hist[64 - 2 * r] += 1
            if len(row) <= 2:
                for linear in regular:
                    for i, c in enumerate(op):
                        equal(
                            act(linear, c),
                            scale(act(op, linear[i]), sign(q)),
                            "contraction cross term",
                        )
                short.append((row, op, r))
    triples = collections.Counter()
    for (u, p, r), (v, q, s) in itertools.product(short, repeat=2):
        if primary:
            valid = not any(act(q, c) for c in p)
        else:
            # Test the exterior product of the symbols, including cancellations.
            comp = {}
            for a, x in u:
                for b, y in v:
                    add_term(comp, a | b, x * y * wedge_sign(a, b, False))
            valid = not comp
        if valid:
            triples[96 - 2 * (r + s)] += 1
    exact(log, "two_plain", sum(hist.values()), 2109)
    exact(log, "three_plain", sum(triples.values()), 12716)
    exact(log, "two_plain_minimum", (min(hist), hist[32]), (32, 31))
    exact(log, "three_plain_minimum", (min(triples), triples[32]), (32, 15))
    return sorted(hist.items()), sorted(triples.items())


def weighted_modules(primary, log):
    def pencils(limit, bound):
        choices = [m for m in range(limit) if size(m) == 2]
        for trial in supports_of(choices, bound, primary):
            yield tuple((m, 1) for m in trial)
            if len(trial) > 1:
                yield tuple((m, sign(j)) for j, m in enumerate(trial))

    parity_lists = [[i for i in range(32) if size(i) % 2 == r] for r in (0, 1)]
    hist2, hist3 = collections.Counter(), collections.Counter()
    # For two copies every letter can have degree 3, giving pairs of weight 6
    # and a jump of 7. Only the three-copy list uses (3, 3, 3, 3, 7).
    for row in pencils(32, 10):
        op = contraction_matrix(row, primary)
        r, s = [irank((op[i] for i in group), primary) for group in parity_lists]
        hist2[16 - s, 16 - r] += 1
    letters = (3, 3, 3, 3, 7)
    rows = list(pencils(16, 2))
    data = [contraction_matrix(row, primary) for row in rows]
    jumps = [tuple((m | 16, a) for m, a in row) for row in rows]
    linear = [contraction_matrix(((1 << i, 1),), primary) for i in range(5)]
    for row, jump in [(r, 7) for r in rows] + [(r, 14) for r in jumps]:
        require(
            all(sum(letters[i] for i in indices(m)) == jump - 1 for m, a in row), "weighted shift"
        )
        op = contraction_matrix(row, primary)
        for arrow in linear:
            for j, c in enumerate(op):
                equal(act(op, arrow[j]), scale(act(arrow, c), -sign(jump)), "weighted Koszul signs")
    jumps = [contraction_matrix((), primary)] + [contraction_matrix(r, primary) for r in jumps]
    admitted = 0
    # Precompute the kernels of the first arrows, separately in each parity.
    null = []
    for p in data:
        halves = []
        for group in parity_lists:
            r, k = reduce_columns([p[i] for i in group], False, True)
            halves.append((r, [{group[i]: v for i, v in t.items()} for t in k]))
        null.append(halves)
    for i, p in enumerate(data):
        for j, q in enumerate(data):
            if any(act(q, col) for col in p):
                continue
            admitted += 1
            # The middle copy is shifted by seven. The final arrow has
            # input in copy one and output in copy three.
            bounds = [null[i][r][0] + null[j][1 - r][0] for r in (0, 1)]
            for jump in jumps:
                ranks = []
                for r in (0, 1):
                    last = [q[m] for m in parity_lists[1 - r]]
                    if primary:
                        # Full block rank in the indicated source parity.
                        cols = [
                            add({k + 32: v for k, v in p[m].items()}, jump[m])
                            for m in parity_lists[r]
                        ]
                        value = irank(cols + last)
                    else:
                        # Only the map ker(p) -> coker(q) can increase the rank.
                        ext = [act(jump, c) for c in null[i][r][1]]
                        value = null[i][r][0] + irank(last + ext, False)
                    require(value >= bounds[r], "direct arrow rank")
                    ranks.append(value)
                hist3[24 - ranks[1], 24 - ranks[0]] += 1
    exact(log, "short_pencils", len(rows), 36)
    exact(log, "admissible_pairs", admitted, 660)
    exact(log, "weighted_two", sum(hist2.values()), 2036)
    exact(log, "weighted_three", sum(hist3.values()), 24420)
    exact(log, "weighted_two_strata", sorted(hist2.items()), [((10, 10), 1791), ((12, 12), 245)])
    exact(
        log,
        "weighted_three_strata",
        sorted(hist3.items()),
        [((12, 12), 1110), ((14, 14), 5328), ((16, 14), 4650), ((16, 15), 9192), ((16, 16), 4140)],
    )
    return sorted(hist2.items()), sorted(hist3.items())


def boundary(primary, log):
    # Dimension-eight complementary identity with unequal pair weights.
    # All columns are in the dual basis here, so the Pfaffian is visible.
    values = (2, -3, 5, 7)
    pf = math.prod(values)
    residuals = []
    for word in itertools.combinations(range(8), 4):
        if primary:
            lhs = {}

            def push(word, pairs, scalar, lhs=lhs):
                paired = [i ^ 1 for i in word]
                c = scalar * math.prod(sign(i) * values[i // 2] for i in word)
                for choices in itertools.permutations(range(4), pairs):
                    full = [v for j in choices for v in (2 * j, 2 * j + 1)]
                    w = full + paired
                    if len(dict.fromkeys(w)) == 4:
                        add_term(
                            lhs,
                            tuple(sorted(w)),
                            c * sign(inversions(w)) * math.prod(values[j] for j in choices),
                        )

            push(word, 0, 4)
            for a, b in itertools.combinations(range(4), 2):
                i, j = word[a], word[b]
                if i ^ 1 != j:
                    continue
                rest = tuple(x for x in word if x not in (i, j))
                push(rest, 1, -4 * values[i // 2] * sign(a + b - 1))
                if rest[0] ^ 1 == rest[1]:
                    push((), 2, values[i // 2] * values[rest[0] // 2] * sign(a + b - 1))
        else:
            # Expand by occupied pairs. Every output is the dual of the
            # partner monomial after some full pairs have been replaced.
            lhs = {}
            complete = [j for j in range(4) if 2 * j in word and 2 * j + 1 in word]
            singles = [i for i in word if i ^ 1 not in word]
            single_factor = math.prod(values[i // 2] * sign(i) for i in singles)
            old = math.prod(values[i] for i in complete)
            free = [i for i in range(4) if all(j // 2 != i for j in singles)]
            for target in itertools.combinations(free, len(complete)):
                weight = math.prod(values[i] for i in target)
                matched = sum(i in target for i in complete)
                if len(complete) == 0:
                    coefficient = 1
                elif len(complete) == 1:
                    coefficient = matched - 1
                else:
                    coefficient = int(matched == 2) - matched + 1
                dest = [i ^ 1 for i in singles] + [j for i in target for j in (2 * i, 2 * i + 1)]
                add_term(lhs, tuple(sorted(dest)), 4 * single_factor * old * weight * coefficient)
        complement = tuple(i for i in range(8) if i not in word)
        expected = 4 * pf * orientation(word + complement, primary)
        equal(lhs, {complement: expected}, "weighted Pfaffian identity")
        residuals.append((word, complement, lhs[complement]))
    exact(log, "weighted_Pfaffian", pf, -210)
    exact(log, "weighted_complements", len(residuals), 70)
    control(log, "Pfaffian_orientation", residuals[0][-1], -residuals[0][-1], lambda v: v == 4 * pf)
    # A missing bivector gives three independent contractions on trivectors.
    ranks = []
    for i, j in itertools.combinations(range(5), 2):
        if primary:
            cols = []
            for word in itertools.combinations(range(5), 3):
                if i in word and j in word:
                    k = next(x for x in word if x not in (i, j))
                    cols.append({k: orientation((i, j, k), True)})
            ranks.append(rank(cols))
        else:
            ranks.append(sum(1 for z in range(5) if z != i and z != j))
    exact(log, "missing_pair_contractions", ranks, [3] * 10)
    # The unique-edge degree equality is compatible with reversal.
    tests = []
    for D in range(5, 34, 2):
        w = D + 1
        for d in range(1, D, 2):
            for dp in range(1, D, 2):
                if primary:
                    shift = 2 * w + (d - 3) - (dp - 3)
                    rev = 4 * w - shift
                else:
                    rev = 2 * w + dp - d
                    shift = 4 * w - rev
                equal(d - 3, dp - 3 + shift - 2 * w, "complementary twist")
                equal(shift + rev, 4 * w, "determinant reversal")
                require(d + dp > d and 2 * dp > dp, "nonclosed even degrees")
                tests.append((D, d, dp, shift))
    exact(log, "determinant_shifts", len(tests), sum(i * i for i in range(2, 17)))
    return residuals, ranks, tests


def calculate(primary):
    log = {}
    report = {
        "supports": supports(primary, log),
        "signs": products(primary, log),
        "trace": traces(primary, log),
        "frame": frames(primary, log),
        "grafts": grafts(primary, log),
        "symplectic": symplectic(primary, log),
        "pairings": pairings(primary, log),
        "projective": projective(primary, log),
        "Koszul_signs": koszul_signs(primary, log),
        "weights": degrees(primary, log),
        "ordered": obstruction(primary, log),
        "alternations": alternations(primary, log),
        "tor": tor(primary, log),
        "descent": descent(primary, log),
        "forms": exterior(primary, log),
        "hodge": volume(primary, log),
        "degrees": sections(primary, log),
        "ranks": rank_rows(primary, log),
        "signed": grids(primary, log),
        "boundary": boundary(primary, log),
        "degree15": degree_fifteen(primary, log),
        "profiles": dvr(primary, log),
        "koszul": koszul(primary, log),
        "examples": examples(primary, log),
        "CDGA": boxes(primary, log),
        "ordinary_cones": straights(primary, log),
        "weighted_cones": weighted_modules(primary, log),
    }
    require(len(dict.fromkeys(log.values())) == len(log) == 266, "negative control inventory")
    report["controls"] = log
    return report


def main(args):
    if not args:
        report = calculate(True)
        raw = encode(report)
        require(raw == encode(calculate(False)), "canonical disagreement")
    elif args in (["--mode", "primary"], ["--mode", "independent"]):
        report = calculate(args[1] == "primary")
        raw = encode(report)
    else:
        raise ValueError("expected --mode primary or --mode independent")
    print("canonical_bytes", len(raw))
    print("canonical_sha256", hashlib.sha256(raw).hexdigest())
    print("negative_controls", len(report["controls"]))
    print(
        "products",
        sum(report["signs"][0]),
        "partial",
        sum(report["signs"][1]),
        "determinants",
        report["trace"][0],
        "elementary",
        report["trace"][1],
    )
    print("trees", *[r[2] for r in report["grafts"][0]], "higher_ranks", len(report["grafts"][1]))
    print("alternations", *[r[0] for r in report["alternations"][0][:3]])
    print("four_forms", len(report["pairings"][0]), "complements", len(report["hodge"]))
    print("arrows", *[len(row[2]) for row in report["signed"]["arrows"]])
    for L, a, b, count, margin, _ in report["signed"]["counts"]:
        print("grid", L, a, b, count, margin)
    for d, j in ((3, 1), (5, 1), (3, 3)):
        gaps = [a - b for x, y, k, a, b in report["degree15"] if (x, y) == (d, j)]
        print("degree_15", d, j, len(gaps), min(gaps))
    print("CDGA_runs", *report["CDGA"][0], "distinct", *report["CDGA"][1])
    print("PASS")


if __name__ == "__main__":
    main(sys.argv[1:])
