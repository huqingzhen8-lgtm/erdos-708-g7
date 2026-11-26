"""Finite checks for the two-large-prime reduction in the long-window theorem."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement

PAIRS_NEEDED = (0, 1, 2, 2, 3, 4, 4, 5)
UPPER = tuple(2 * edges - pairs for edges, pairs in enumerate(PAIRS_NEEDED))


def connected(edges, vertices):
    reached = {0}
    for _ in range(vertices):
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    return len(reached) == vertices


def partitions(total, lower=1, upper=7):
    if total == 0:
        yield ()
    for first in range(lower, min(total, upper) + 1):
        for rest in partitions(total - first, first, upper):
            yield (first,) + rest





def can_pair(degrees, capacities, target):
    # A positive capacity for uv guarantees at least that many interval multiples of uv.
    choices = tuple(sorted(capacities.items(), key=lambda item: -item[1]))

    @lru_cache(None)
    def visit(used, left):
        if left == 0:
            return True
        for (u, v), capacity in choices:
            if u == v:
                if used[u] > 1:
                    continue
                remaining = (degrees[u] - used[u]) // 2
            else:
                if used[u] and used[v]:
                    continue
                remaining = min(degrees[u] - used[u], degrees[v] - used[v])
            for amount in range(min(left, capacity, remaining), 0, -1):
                next_used = list(used)
                next_used[u] += amount
                next_used[v] += amount
                if visit(tuple(next_used), left - amount):
                    return True
        return False

    return visit((0,) * len(degrees), target)


def check_multigraphs(edge_count):
    target = PAIRS_NEEDED[edge_count]
    count = 0
    for vertices in range(1, target + 1):
        for small_count in range(1, vertices + 1):
            possible = [(u, v) for u in range(small_count) for v in range(u, vertices)]
            small_pairs = [(u, v) for u in range(small_count) for v in range(u, small_count)]
            for edges in combinations_with_replacement(possible, edge_count):
                degrees = [0] * vertices
                for u, v in edges:
                    degrees[u] += 1
                    degrees[v] += 1
                if not all(degrees) or not connected(edges, vertices):
                    continue
                capacities = Counter(edges)
                for pair in small_pairs:
                    capacities[pair] = max(capacities[pair], 1)
                count += 1
                if not can_pair(degrees, capacities, target):
                    raise AssertionError((edge_count, vertices, small_count, edges))
    return count


if __name__ == "__main__":
    for edges in range(1, 8):
        for split in partitions(edges):
            if sum(UPPER[e] for e in split) > UPPER[edges]:
                raise AssertionError(split)
        print(f"{edges} edges: {check_multigraphs(edges)} connected multigraphs")
