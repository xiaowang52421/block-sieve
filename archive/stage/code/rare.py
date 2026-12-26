"""Exact checks of F2--F7. For small sizes we deliberately use tighter
thresholds, including recovery from several independent hits. Arithmetic is
in small finite fields and residue rings, with no floating-point inverses.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import ceil, isqrt, prod
from random import Random

import numpy as np


def operate(array, mats, modulus, axes):
    res = array.copy()
    for axis in axes:
        v = np.tensordot(mats[axis], res, axes=(1, axis))
        res = np.moveaxis(v % modulus, 0, axis)
    return res


def compose(dims, layers, modulus):
    ans = [np.eye(dim, dtype=np.int64) for dim in dims]
    for mats, _ in layers:
        ans = [p @ m % modulus for p, m in zip(mats, ans)]
    return ans


def work_layer(dims, rng, mod, shear):
    matrices = []
    scores = []
    for d in dims:
        order = list(range(d))
        rng.shuffle(order)
        m = np.eye(d, dtype=np.int64)
        score = np.zeros(d, dtype=np.int64)
        if shear:
            for low, high in zip(order[0::2], order[1::2]):
                m[low, high] = 1
                score[low], score[high] = -1, 1
        else:
            m = m[order, :]
            for i in range(d):
                scale = rng.choice([1, 2, mod-1, mod-2])
                m[i, :] = m[i, :]*scale % mod
        matrices.append(m)
        scores.append(score)
    return matrices, scores if shear else None


def all_scores(dims, scores):
    a = np.zeros(dims, dtype=np.int64)
    for axis, v in enumerate(scores):
        shape = [1]*len(dims)
        shape[axis] = -1
        a += v.reshape(shape)
    return a


def lagrange(points, mod):
    # Row-vector of samples times this matrix recovers monomial coefficients.
    rows = []
    for x in points:
        den, poly = 1, [1]
        for y in points:
            if y == x:
                continue
            den = den*(x-y) % mod
            poly = [(a-b*y) % mod for a, b in zip([0]+poly, poly+[0])]
        rows.append([z*pow(den, -1, mod) % mod for z in poly])
    A = np.array(rows, dtype=np.int64)
    V = np.array([[pow(x, j, mod) for j in range(len(points))]
                  for x in points], dtype=np.int64)
    assert np.array_equal(A @ V.T % mod, np.eye(len(points), dtype=np.int64))
    return A


def scan(y, P, mask, block, mod, reverse):
    # Apply block first and then the others only on the surviving local rows.
    # The transpose performs the complementary axes before the selected block.
    dims = y.shape[:-1]
    tail = [i for i in range(len(dims)) if i not in block]
    axes = list(block)+tail+[len(dims)]
    m = prod(dims[i] for i in block)
    na = tuple(dims[i] for i in tail)
    W = y.shape[-1]
    v = y.transpose(axes).reshape((m,)+na+(W,))
    assert mask.shape == (m,)
    out = np.zeros_like(v)
    inv = np.argsort(axes)
    if reverse:
        values = operate(v[mask], [None]+[P[i].T for i in tail], mod,
                         range(1, len(na)+1))
        out[mask] = values
        out = out.reshape(tuple(dims[i] for i in axes[:-1])+(W,)).transpose(inv)
        return operate(out, [M.T for M in P], mod, block)
    hot = operate(y, P, mod, block).transpose(axes).reshape(v.shape)
    out[mask] = operate(hot[mask], [None]+[P[i] for i in tail], mod,
                        range(1, len(na)+1))
    return out.reshape(tuple(dims[i] for i in axes[:-1])+(W,)).transpose(inv)


def rare_apply(y, P, scores, cap, mod, reverse, stats):
    dims, W = y.shape[:-1], y.shape[-1]
    G = len(dims)
    # Finite settings use threshold floor(sqrt(d-1)), not the proof's large K.
    global_score = all_scores(dims, scores)
    full = np.zeros_like(y)
    for sign in (-1, 1):
        todo = sign*global_score > cap
        expected = int(todo.sum())
        stats["rare_rows"] += expected
        d = 2 if cap >= isqrt(G-1) else 1
        while d <= G and todo.any():
            blocks = [list(range(i, i+d)) for i in range(0, G, d)]
            masks = []
            valid = []
            for block in blocks:
                shape = tuple(dims[i] for i in block)
                score = all_scores(shape, [scores[i] for i in block])
                chosen = sign*score > isqrt(d-1)
                masks.append(chosen.ravel())
                dims2 = [dims[i] if i in block else 1 for i in range(G)]
                valid.append(np.broadcast_to(chosen.reshape(dims2), dims))
            successes = np.stack(valid, axis=-1)
            count = successes.sum(axis=-1)
            # Enforce several successes on the first scales when possible.
            k = min(len(blocks), max(1, (cap+2)//2))
            if d == G:
                k = 1
            selection = todo & (count >= k)
            if not selection.any():
                d *= 2
                continue
            stats["scales_used"] += 1
            stats["max_k"] = max(stats["max_k"], k)
            stats[f"segment_{d}"] += int(selection.sum())
            stats["multi_success"] += int((selection & (count > k)).sum())
            groups = defaultdict(list)
            for ix in zip(*np.nonzero(selection)):
                active = tuple(int(x) for x in np.flatnonzero(successes[ix])[:k])
                groups[active].append(ix)
            padded = ((W+k-1)//k)*k
            temp = np.zeros(dims+(padded,), dtype=np.int64)
            temp[..., :W] = y
            data = temp.reshape(dims+(padded//k, k))
            E = np.array([[pow(i+1, j, mod) for j in range(k)]
                          for i in range(len(blocks))], dtype=np.int64)
            if not reverse:
                coded = data @ E.T % mod
                samples = np.stack([scan(coded[..., j], P, masks[j], block, mod, False)
                                    for j, block in enumerate(blocks)], axis=-1)
                ans = np.zeros_like(data)
                for successful, rows in groups.items():
                    inv = lagrange([i+1 for i in successful], mod)
                    where = tuple(np.array(x) for x in zip(*rows))
                    ans[where] = samples[where][..., list(successful)] @ inv % mod
            else:
                samples = np.zeros(dims+(padded//k, len(blocks)), dtype=np.int64)
                for successful, rows in groups.items():
                    inv = lagrange([i+1 for i in successful], mod)
                    where = tuple(np.array(x) for x in zip(*rows))
                    upd = data[where] @ inv.T % mod
                    for pos, index in enumerate(successful):
                        samples[where+(slice(None), index)] = upd[..., pos]
                coded = np.stack([scan(samples[..., j], P, masks[j], block, mod, True)
                                  for j, block in enumerate(blocks)], axis=-1)
                ans = coded @ E % mod
            full += ans.reshape(dims+(padded,))[..., :W]
            todo &= ~selection
            d *= 2
        assert not todo.any()
    return full % mod


def sparse_forward(x, layers, cap, mod, stats):
    dims = x.shape[:-1]
    y = x.copy()
    answer = np.zeros_like(y)
    for k, (M, score) in enumerate(layers):
        if score is None:
            y = operate(y, M, mod, range(len(dims)))
            continue
        exceptional = np.abs(all_scores(dims, score)) > cap
        prev = np.where(exceptional[..., None], y, 0)
        inside = (y-prev) % mod
        stats["pre_stop_values"] += int(np.count_nonzero(prev))
        R = compose(dims, layers[k:], mod)
        stop = rare_apply(prev, [u.T for u in R], score, cap, mod, True, stats)
        assert np.array_equal(stop, operate(prev, R, mod, range(len(dims))))
        answer += stop
        post = rare_apply(inside, M, score, cap, mod, False, stats)
        stats["post_stop_values"] += int(np.count_nonzero(post))
        F = compose(dims, layers[k+1:], mod)
        after = rare_apply(post, [u.T for u in F], score, cap, mod, True, stats)
        assert np.array_equal(after, operate(post, F, mod, range(len(dims))))
        answer += after
        direct = operate(inside, M, mod, range(len(dims)))
        assert np.array_equal(post, np.where(exceptional[..., None], direct, 0))
        y.fill(0)
        for idx in zip(*np.nonzero(inside.any(axis=-1))):
            moves = []
            for i, a in enumerate(idx):
                for j in np.flatnonzero(M[i][:, a]):
                    if j != a:
                        moves.append((i, j))
            # Only enumerate transitions compatible with normal endpoints.
            for steps in range(min(len(moves), cap)+1):
                for delta in combinations(moves, steps):
                    dest = list(idx)
                    for i, val in delta:
                        dest[i] = val
                    dest = tuple(dest)
                    if not exceptional[dest]:
                        y[dest] += inside[idx]
                        stats["normal_paths"] += 1
        y %= mod
        assert np.array_equal(y, (direct-post) % mod)
    return (answer+y) % mod


def check_scales():
    # Scaled-down deterministic cover. Thresholds are ceil(sqrt(d)),
    # so d=1 never hits. Charge at most this threshold for each cold child.
    count = 0
    for row in product((-1, 0, 1), repeat=8):
        def charge(d):
            threshold = isqrt(d-1)+1
            return sum(threshold for i in range(0, 8, d)
                       if sum(row[i:i+d]) > threshold)

        if sum(row) > 3:
            # The root is hot. Every cold child of a hot parent of size d
            # contributes <= ceil(sqrt(d/2)). All leaves are cold.
            budget = 0
            for d in (8, 4, 2):
                bound = isqrt(d-1)+1
                budget += (charge(d)//bound)*2*(isqrt(d//2-1)+1)
            assert sum(row) <= budget
            assert max(charge(d) for d in (8, 4, 2))*6 >= sum(row)
        count += 1
    return count


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(6623)
    stats = Counter()
    for modulus in (257, 121, 289):
        for dims in ((2,)*4, (2, 3, 2, 3), (2,)*8, (3, 2, 2, 2, 3, 2, 2, 2)):
            for cap in (1, 2, 3, 4):
                layers = [work_layer(dims, rng, modulus, j % 2 == 0)
                          for j in range(7)]
                form = compose(dims, layers, modulus)
                lanes = rng.randrange(3, 10)
                x = np.zeros(dims+(lanes,), dtype=np.int64)
                for _ in range(1+prod(dims)//6):
                    i = tuple(rng.randrange(t) for t in dims)
                    x[i] = [rng.randrange(modulus) for _ in range(lanes)]
                ans = sparse_forward(x, layers, cap, modulus, stats)
                ref = operate(x, form, modulus, range(len(dims)))
                assert np.array_equal(ans, ref)
                stats["programs"] += 1
                stats["entries"] += ans.size
    stats["small_score_words"] = check_scales()
    assert stats["max_k"] > 1 and stats["pre_stop_values"] and stats["post_stop_values"]
    assert stats["segment_1"] and stats["segment_2"] and stats["segment_4"]
    print("PASS sparse paths, selected rows, coding and transposed recovery")
    for k in sorted(stats):
        print(k, stats[k])


if __name__ == "__main__":
    run()

