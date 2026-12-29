"""Automorphism groups of the elementary 4-polytopes with at most nine vertices, and the uncrossed sections.

  python3 elementary_types.py          (first; writes the list)
  python3 automorphism_groups.py

For every type P of the list: the order of the group of the face lattice; and for P and its polar the statement
on uncrossed sections with m <= d - 2: every piece of the family FF_0 that still has a section with m <= d - 2
is a (d-2)-fold pyramid over a polygon with at least four vertices, and all its sections are crossed.
"""
from collections import Counter

from elementary_types import read
from polytopes import automorphisms, cross, pieces, polar, relabel, bits, sections, strip_apexes


def uncrossed(P, d):
    """returns (P has a section with m <= d-2, number of pieces that still have one); checks the statement"""
    small = [A for A in sections(P, d) if A[1] <= d - 2]
    if not small:
        return False, 0
    family = [A for A in small if not any(cross(A, B) for B in small)]
    count = 0
    for p, sets in pieces(P, family):
        inside = [A for A in small if A not in family and A[0] & ~p == 0]
        if not inside:
            continue
        count += 1
        Z = relabel(bits(p), sets)
        apexes, n, F = strip_apexes(Z)
        assert apexes == d - 2 and n >= 4 and len(F) == n and all(bin(f).count("1") == 2 for f in F), P
        S = sections(Z, d)
        assert S and all(any(cross(A, B) for B in S) for A in S), P
    return True, count


if __name__ == "__main__":
    orders, have, polygons = Counter(), 0, 0
    for P in read():
        orders[automorphisms(P)] += 1
        for Q in (P, polar(P)):
            a, b = uncrossed(Q, 4)
            have += a
            polygons += b
    print("orders of the groups and number of types:", dict(sorted(orders.items())))
    print("types and polars with a section with m <= 2:", have, " pieces that are pyramids over polygons:", polygons)
    print("no statement failed")
