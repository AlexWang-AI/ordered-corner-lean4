"""Exhaustive small-instance check; Lean supplies the general proof."""
from itertools import combinations, product


def groups_of(labels):
    return [[j for j, label in enumerate(labels) if label == c]
            for c in range(max(labels) + 1)]


def corners(x, y, cols):
    return [(c, d) for c, d in combinations(cols, 2)
            if x[c] and y[c] and not x[d] and y[d]]


def pair_cost(x, y, n):
    cs = corners(x, y, range(n))
    return next(k for k in range(n + 1) if any(
        all(c in cols or d in cols for c, d in cs)
        for cols in combinations(range(n), k)))


def main():
    n = 4
    cases = nonfree = residues = 0
    for labels in product(range(2), repeat=n):
        if labels[0] or 1 not in labels:
            continue
        groups = groups_of(labels)
        rows = []
        for starts in product(*(range(len(group) + 1) for group in groups)):
            row = [0] * n
            for group, start in zip(groups, starts):
                for c in group[start:]:
                    row[c] = 1
            rows.append(tuple(row))
        costs = {(x, y): pair_cost(x, y, n) for x, y in product(rows, repeat=2)}
        for mat in product(rows, repeat=n):
            cases += 1
            k = max(costs[x, y] for x, y in combinations(mat, 2))
            if not k:
                continue
            nonfree += 1
            marks = []
            for row in mat:
                cells = set()
                for group in groups:
                    cells.update([c for c in group if row[c]][:k])
                    cells.update([c for c in group if not row[c]][-k:])
                marks.append(cells)
            for period in range(1, n + 2):
                removed = 0
                for r in range(period):
                    residues += 1
                    anchors = sorted(c for group in groups for j, c in enumerate(group)
                                     if j % period == r)
                    surviving = [row for row, mark in zip(mat, marks)
                                 if mark.isdisjoint(anchors)]
                    removed += len(mat) - len(surviving)
                    assert not any(corners(x, y, anchors)
                                   for x, y in combinations(surviving, 2))
                assert removed <= 2 * k * len(groups) * n
    print(f"PASS: {cases} staircase matrices; {nonfree} with corners; "
          f"{residues} surviving-anchor checks")


if __name__ == "__main__":
    main()
