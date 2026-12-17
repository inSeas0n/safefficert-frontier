"""SF3: View-Typed Partial Borrows, Callee View-Containment & Lifetime Outlives Checker."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from .ir import (
    U64_MASK,
    BorrowMode,
    PartialBorrow,
    PartialBorrowError,
    PartialBorrowQuery,
)


def borrows_compatible(b1: PartialBorrow, b2: PartialBorrow) -> bool:
    """Bit-exact partial-borrow aliasing safety matching Lean `borrowsCompatibleBool`."""
    if b1.mode is BorrowMode.MUT or b2.mode is BorrowMode.MUT:
        return ((b1.view_mask & U64_MASK) & (b2.view_mask & U64_MASK)) == 0
    return True


def view_subset(access_mask: int, declared_view_mask: int) -> bool:
    """Bit-exact callee view containment matching Lean `viewSubsetBool` (`A & ~V_decl == 0`)."""
    a = access_mask & U64_MASK
    v = declared_view_mask & U64_MASK
    return (a & ((~v) & U64_MASK)) == 0


def colliding_fields(mask: int) -> tuple[int, ...]:
    """Return sorted bit indices (0..63) set in a 64-bit collision mask."""
    m = mask & U64_MASK
    return tuple(bit for bit in range(64) if (m >> bit) & 1)


def lifetime_outlives(outer: tuple[int, int], inner: tuple[int, int]) -> bool:
    """Check `'outer: 'inner` lifetime span containment."""
    return outer[0] <= inner[0] and inner[1] <= outer[1]


@dataclass(frozen=True)
class PartialBorrowReceipt:
    name: str
    compatible: bool
    view_contained: bool
    safe: bool
    overlap_fields: tuple[int, ...]
    escaped_fields: tuple[int, ...]


def verify_partial_borrow_query(
    query: PartialBorrowQuery,
    *,
    fail_closed: bool = True,
) -> PartialBorrowReceipt:
    """Verify concurrent partial-borrow compatibility and callee view containment."""
    compat = borrows_compatible(query.b1, query.b2)
    contained = view_subset(query.callee_access_mask, query.b1.view_mask)
    ov_mask = (query.b1.view_mask & query.b2.view_mask) & U64_MASK
    esc_mask = (query.callee_access_mask & ((~query.b1.view_mask) & U64_MASK)) & U64_MASK
    ov_fields = colliding_fields(ov_mask) if not compat else ()
    esc_fields = colliding_fields(esc_mask) if not contained else ()
    safe = compat and contained
    receipt = PartialBorrowReceipt(
        name=query.name,
        compatible=compat,
        view_contained=contained,
        safe=safe,
        overlap_fields=ov_fields,
        escaped_fields=esc_fields,
    )
    if fail_closed and not safe:
        reasons: list[str] = []
        if not compat:
            reasons.append(
                f"overlapping {query.b1.mode.value}/{query.b2.mode.value} borrow on fields "
                f"{list(ov_fields)}"
            )
        if not contained:
            reasons.append(f"callee view escape on undeclared fields {list(esc_fields)}")
        raise PartialBorrowError(f"Partial-borrow violation in {query.name}: {'; '.join(reasons)}")
    return receipt


def check_borrow_graph(
    borrows: Sequence[PartialBorrow],
    callee_accesses: Sequence[tuple[int, int]] = (),
    *,
    fail_closed: bool = True,
) -> tuple[bool, tuple[str, ...]]:
    """Verify pairwise partial-borrow safety across a full active borrow set + callee accesses."""
    errors: list[str] = []
    n = len(borrows)
    for i in range(n):
        for j in range(i + 1, n):
            if not borrows_compatible(borrows[i], borrows[j]):
                ov = colliding_fields(borrows[i].view_mask & borrows[j].view_mask)
                errors.append(
                    f"Pair ({i}:{borrows[i].label or i}, {j}:{borrows[j].label or j}) "
                    f"collides on fields {list(ov)}"
                )
    for borrow_idx, access_mask in callee_accesses:
        if not (0 <= borrow_idx < n):
            errors.append(f"Invalid borrow index {borrow_idx} for callee access")
            continue
        decl = borrows[borrow_idx].view_mask
        if not view_subset(access_mask, decl):
            esc = colliding_fields(access_mask & ((~decl) & U64_MASK))
            errors.append(
                f"Callee on borrow[{borrow_idx}] escapes declared view on fields {list(esc)}"
            )
    ok = len(errors) == 0
    if fail_closed and not ok:
        raise PartialBorrowError("; ".join(errors))
    return ok, tuple(errors)
