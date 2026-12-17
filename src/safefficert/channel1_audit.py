"""Strictly read-only Channel-1 FFI auditor for C headers <-> Python ctypes & Rust unsafe sites.

ZERO writes are ever performed inside audited repositories. All paths are supplied via
explicit function arguments or environment variables (`SAFEFFICERT_CONSTELLATION_ROOT`,
`SAFEFFICERT_KEYMEND_ROOT`) — never hardcoded to machine-local directories.
"""

from __future__ import annotations

import ast
import hashlib
import os
import re
from dataclasses import dataclass
from pathlib import Path

from .ffi_layout import align_up, verify_signature_parity
from .ir import (
    ABIType,
    FFISignature,
    LayoutMismatchError,
    PrimitiveKind,
)

# Relative manifest of settled Constellation C-header <-> Python ctypes bridges.
DEFAULT_CONSTELLATION_PAIRS: tuple[tuple[str, str, str], ...] = (
    ("vistacert-frontier", "csrc/vistacert_core.h", "src/vistacert/native_bridge.py"),
    ("sqlcert-frontier", "csrc/sqlcert_core.h", "src/sqlcert/native_bridge.py"),
    ("datalog-guard-frontier", "csrc/datalog_guard_core.h", "src/datalog_guard/native_bridge.py"),
    ("simdcert-frontier", "csrc/simdcert_avx512.h", "src/simdcert/native_bridge.py"),
    ("chopcert-frontier", "csrc/chopcert_avx512.h", "src/chopcert/native_bridge.py"),
    ("weakmemcert-frontier", "csrc/weakmemcert_core.h", "src/weakmemcert/native_bridge.py"),
    ("typeconfguard-frontier", "csrc/typeconfguard_core.h", "src/typeconfguard/native_bridge.py"),
    ("eqabscert-frontier", "csrc/eqabscert_core.h", "src/eqabscert/native_bridge.py"),
    ("tokencert-frontier", "csrc/tokencert_core.h", "src/tokencert/native_bridge.py"),
    ("probcert-frontier", "csrc/probcert_core.h", "src/probcert/native_bridge.py"),
    ("costcert-frontier", "csrc/costcert_core.h", "src/costcert/native_bridge.py"),
    ("certflow-frontier", "csrc/certflow_kernels.h", "src/certflow/codegen_avx512.py"),
    ("einsumcert-frontier", "csrc/einsumcert_kernels.h", "src/einsumcert/codegen_avx512.py"),
)


@dataclass(frozen=True)
class ParsedField:
    name: str
    size: int
    align: int
    is_signed: bool
    type_repr: str


@dataclass(frozen=True)
class ParsedStruct:
    name: str
    fields: tuple[ParsedField, ...]
    offsets: tuple[int, ...]
    size: int
    align: int
    packed: bool


@dataclass(frozen=True)
class BridgePairReport:
    repo: str
    header_rel: str
    bridge_rel: str
    passed: bool
    structs_checked: int
    functions_checked: int
    static_asserts_checked: int
    struct_details: tuple[dict[str, object], ...]
    mismatches: tuple[str, ...]


@dataclass(frozen=True)
class KeyMendFileSummary:
    rel_path: str
    unsafe_lines: int
    unsafe_blocks: int
    unsafe_fns: int
    unsafe_externs: int
    unsafe_impls: int
    safety_comments: int
    win32_ffi_imports: int


@dataclass(frozen=True)
class KeyMendAuditReport:
    files_scanned: int
    total_unsafe_lines: int
    total_unsafe_blocks: int
    total_unsafe_fns: int
    total_unsafe_externs: int
    total_unsafe_impls: int
    total_safety_comments: int
    total_win32_ffi_imports: int
    read_only_verified: bool
    files: tuple[KeyMendFileSummary, ...]


def _strip_c_comments(text: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", no_block)


def _compute_parsed_layout(
    name: str,
    fields: list[ParsedField],
    *,
    packed: bool = False,
) -> ParsedStruct:
    cur = 0
    max_al = 1
    offs: list[int] = []
    for f in fields:
        al = 1 if packed else max(f.align, 1)
        off = cur if packed else align_up(cur, al)
        offs.append(off)
        cur = off + f.size
        if al > max_al:
            max_al = al
    final_al = 1 if packed else max_al
    final_sz = cur if packed else align_up(cur, final_al)
    return ParsedStruct(
        name=name,
        fields=tuple(fields),
        offsets=tuple(offs),
        size=final_sz,
        align=final_al,
        packed=packed,
    )


_C_SCALAR_MAP: dict[str, tuple[PrimitiveKind, int, int, bool]] = {
    "uint8_t": (PrimitiveKind.U8, 1, 1, False),
    "unsigned char": (PrimitiveKind.U8, 1, 1, False),
    "char": (PrimitiveKind.U8, 1, 1, False),
    "int8_t": (PrimitiveKind.I8, 1, 1, True),
    "signed char": (PrimitiveKind.I8, 1, 1, True),
    "bool": (PrimitiveKind.BOOL, 1, 1, False),
    "_bool": (PrimitiveKind.BOOL, 1, 1, False),
    "uint16_t": (PrimitiveKind.U16, 2, 2, False),
    "unsigned short": (PrimitiveKind.U16, 2, 2, False),
    "int16_t": (PrimitiveKind.I16, 2, 2, True),
    "short": (PrimitiveKind.I16, 2, 2, True),
    "uint32_t": (PrimitiveKind.U32, 4, 4, False),
    "unsigned int": (PrimitiveKind.U32, 4, 4, False),
    "unsigned": (PrimitiveKind.U32, 4, 4, False),
    "int32_t": (PrimitiveKind.I32, 4, 4, True),
    "int": (PrimitiveKind.I32, 4, 4, True),
    "uint64_t": (PrimitiveKind.U64, 8, 8, False),
    "unsigned long long": (PrimitiveKind.U64, 8, 8, False),
    "size_t": (PrimitiveKind.U64, 8, 8, False),
    "uintptr_t": (PrimitiveKind.U64, 8, 8, False),
    "int64_t": (PrimitiveKind.I64, 8, 8, True),
    "long long": (PrimitiveKind.I64, 8, 8, True),
    "ptrdiff_t": (PrimitiveKind.I64, 8, 8, True),
    "intptr_t": (PrimitiveKind.I64, 8, 8, True),
    "float": (PrimitiveKind.F32, 4, 4, True),
    "double": (PrimitiveKind.F64, 8, 8, True),
    "void": (PrimitiveKind.VOID, 0, 1, False),
}


def _resolve_c_type_to_abi(raw_type: str) -> ABIType:
    cleaned = re.sub(r"\b(const|volatile|restrict|struct|enum|extern)\b", " ", raw_type)
    cleaned = " ".join(cleaned.split()).strip()
    if "*" in cleaned or "[" in cleaned:
        return ABIType.scalar("ptr")
    low = cleaned.lower()
    if low in _C_SCALAR_MAP:
        return ABIType(kind=_C_SCALAR_MAP[low][0])
    # Fallback for pointer-sized or opaque enum typedefs (32-bit int in C)
    if low.endswith("_t") or low.endswith("kind"):
        return ABIType.scalar("i32")
    return ABIType.scalar("i32")


def _parse_int_expr(token: str, macros: dict[str, int]) -> int:
    tok = token.strip()
    if tok in macros:
        return macros[tok]
    tok_clean = re.sub(r"[uUlL]+$", "", tok)
    return int(tok_clean, 0)


def parse_c_header(
    header_text: str,
) -> tuple[dict[str, ParsedStruct], dict[str, FFISignature], dict[str, int]]:
    """Parse C typedef structs, static_assert(sizeof(...)), and exported C prototypes."""
    text = _strip_c_comments(header_text)
    macros: dict[str, int] = {}
    for m in re.finditer(
        r"^\s*#\s*define\s+([A-Za-z_]\w*)\s+((?:0x)?[0-9A-Fa-f]+)[uUlL]*\b", text, re.M
    ):
        macros[m.group(1)] = int(m.group(2), 0)

    # Track pragma pack regions
    pack_regions: list[tuple[int, int]] = []
    pack_start: int | None = None
    for pm in re.finditer(r"#\s*pragma\s+pack\s*\(([^)]*)\)", text):
        arg = pm.group(1).replace(" ", "")
        if "1" in arg and "pop" not in arg:
            pack_start = pm.start()
        elif "pop" in arg and pack_start is not None:
            pack_regions.append((pack_start, pm.end()))
            pack_start = None

    def _is_packed_pos(pos: int) -> bool:
        return any(lo <= pos <= hi for lo, hi in pack_regions)

    structs: dict[str, ParsedStruct] = {}
    for sm in re.finditer(
        r"typedef\s+struct(?:\s+[A-Za-z_]\w*)?\s*\{([^}]*)\}\s*([A-Za-z_]\w*)\s*;",
        text,
        re.S,
    ):
        body = sm.group(1)
        sname = sm.group(2)
        packed = _is_packed_pos(sm.start()) or ("__packed__" in body)
        fields: list[ParsedField] = []
        for raw_decl in body.split(";"):
            decl = " ".join(raw_decl.split()).strip()
            if not decl:
                continue
            fm = re.match(
                r"^(.+?)\s+([A-Za-z_]\w*)(?:\s*\[\s*([A-Za-z0-9_xX]+)\s*\])?$",
                decl,
            )
            if not fm:
                continue
            raw_ty, fname, arr_tok = fm.group(1).strip(), fm.group(2).strip(), fm.group(3)
            arr_n = _parse_int_expr(arr_tok, macros) if arr_tok is not None else None
            base_ty_clean = re.sub(r"\b(const|volatile|struct)\b", " ", raw_ty)
            base_ty_clean = " ".join(base_ty_clean.split()).strip()
            if "*" in base_ty_clean:
                b_sz, b_al, b_sgn = 8, 8, False
            elif base_ty_clean in structs:
                nested = structs[base_ty_clean]
                b_sz, b_al, b_sgn = nested.size, nested.align, False
            elif base_ty_clean.lower() in _C_SCALAR_MAP:
                _, b_sz, b_al, b_sgn = _C_SCALAR_MAP[base_ty_clean.lower()]
            else:
                b_sz, b_al, b_sgn = 4, 4, True
            total_sz = b_sz * arr_n if arr_n is not None else b_sz
            type_repr = f"{base_ty_clean}[{arr_n}]" if arr_n is not None else base_ty_clean
            fields.append(
                ParsedField(
                    name=fname,
                    size=total_sz,
                    align=b_al,
                    is_signed=b_sgn,
                    type_repr=type_repr,
                )
            )
        structs[sname] = _compute_parsed_layout(sname, fields, packed=packed)

    # Parse static_assert(sizeof(Name) == N, ...)
    static_asserts: dict[str, int] = {}
    for am in re.finditer(
        r"static_assert\s*\(\s*sizeof\s*\(\s*([A-Za-z_]\w*)\s*\)\s*==\s*([0-9]+)",
        text,
    ):
        static_asserts[am.group(1)] = int(am.group(2))

    # Strip preprocessor directives, struct blocks, and static_asserts before prototype parsing
    proto_text = re.sub(r"^\s*#[^\n]*$", "", text, flags=re.M)
    proto_text = re.sub(
        r"typedef\s+struct(?:\s+[A-Za-z_]\w*)?\s*\{[^}]*\}\s*[A-Za-z_]\w*\s*;",
        "",
        proto_text,
        flags=re.S,
    )
    proto_text = re.sub(r"static_assert\s*\([^;]*\)\s*;", "", proto_text, flags=re.S)
    proto_text = re.sub(r'extern\s+"C"\s*\{', "", proto_text)

    funcs: dict[str, FFISignature] = {}
    proto_re = re.compile(
        r"(?:[A-Z][A-Z0-9_]*_API\s+)?([A-Za-z_][\w\s\*]*?)\s+([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*;",
        re.S,
    )
    for pm in proto_re.finditer(proto_text):
        ret_raw = " ".join(pm.group(1).split()).strip()
        fn_name = pm.group(2).strip()
        params_raw = " ".join(pm.group(3).split()).strip()
        if fn_name in ("if", "for", "while", "switch", "return", "sizeof", "typedef"):
            continue
        if ret_raw.startswith("typedef") or ret_raw.startswith("enum"):
            continue
        ret_abi = _resolve_c_type_to_abi(ret_raw)
        arg_abis: list[ABIType] = []
        if params_raw and params_raw != "void":
            for raw_param in params_raw.split(","):
                p = raw_param.strip()
                if not p:
                    continue
                if "[" in p or "*" in p:
                    arg_abis.append(ABIType.scalar("ptr"))
                    continue
                # Strip trailing parameter identifier if present
                tokens = p.split()
                if len(tokens) >= 2 and re.match(r"^[A-Za-z_]\w*$", tokens[-1]):
                    cand_type = " ".join(tokens[:-1])
                    if cand_type.lower().replace("const ", "").strip() in _C_SCALAR_MAP:
                        p = cand_type
                arg_abis.append(_resolve_c_type_to_abi(p))
        funcs[fn_name] = FFISignature(name=fn_name, argtypes=tuple(arg_abis), restype=ret_abi)

    return structs, funcs, static_asserts


_CTYPES_SCALAR_MAP: dict[str, tuple[PrimitiveKind, int, int, bool]] = {
    "c_uint8": (PrimitiveKind.U8, 1, 1, False),
    "c_ubyte": (PrimitiveKind.U8, 1, 1, False),
    "c_char": (PrimitiveKind.U8, 1, 1, False),
    "c_int8": (PrimitiveKind.I8, 1, 1, True),
    "c_byte": (PrimitiveKind.I8, 1, 1, True),
    "c_bool": (PrimitiveKind.BOOL, 1, 1, False),
    "c_uint16": (PrimitiveKind.U16, 2, 2, False),
    "c_ushort": (PrimitiveKind.U16, 2, 2, False),
    "c_int16": (PrimitiveKind.I16, 2, 2, True),
    "c_short": (PrimitiveKind.I16, 2, 2, True),
    "c_uint32": (PrimitiveKind.U32, 4, 4, False),
    "c_uint": (PrimitiveKind.U32, 4, 4, False),
    "c_int32": (PrimitiveKind.I32, 4, 4, True),
    "c_int": (PrimitiveKind.I32, 4, 4, True),
    "c_uint64": (PrimitiveKind.U64, 8, 8, False),
    "c_ulonglong": (PrimitiveKind.U64, 8, 8, False),
    "c_size_t": (PrimitiveKind.U64, 8, 8, False),
    "c_int64": (PrimitiveKind.I64, 8, 8, True),
    "c_longlong": (PrimitiveKind.I64, 8, 8, True),
    "c_ssize_t": (PrimitiveKind.I64, 8, 8, True),
    "c_float": (PrimitiveKind.F32, 4, 4, True),
    "c_double": (PrimitiveKind.F64, 8, 8, True),
    "c_void_p": (PrimitiveKind.PTR, 8, 8, False),
    "c_char_p": (PrimitiveKind.PTR, 8, 8, False),
}


def _dotted_tail(node: ast.expr) -> str | None:
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return node.attr
    return None


def _eval_int_ast(node: ast.expr, int_env: dict[str, int]) -> int | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return int(node.value)
    if isinstance(node, ast.Name) and node.id in int_env:
        return int_env[node.id]
    if isinstance(node, ast.BinOp):
        lv = _eval_int_ast(node.left, int_env)
        rv = _eval_int_ast(node.right, int_env)
        if lv is not None and rv is not None:
            if isinstance(node.op, ast.Mult):
                return lv * rv
            if isinstance(node.op, ast.Add):
                return lv + rv
    return None


def _resolve_ctypes_field_expr(
    node: ast.expr,
    int_env: dict[str, int],
    expr_env: dict[str, ast.expr],
    structs: dict[str, ParsedStruct],
) -> tuple[int, int, bool, str]:
    if isinstance(node, ast.Name) and node.id in expr_env and node.id not in structs:
        return _resolve_ctypes_field_expr(expr_env[node.id], int_env, expr_env, structs)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
        cnt = _eval_int_ast(node.right, int_env)
        if cnt is not None:
            bsz, bal, bsgn, brepr = _resolve_ctypes_field_expr(
                node.left, int_env, expr_env, structs
            )
            return bsz * cnt, bal, bsgn, f"{brepr}*{cnt}"
        cnt_l = _eval_int_ast(node.left, int_env)
        if cnt_l is not None:
            bsz, bal, bsgn, brepr = _resolve_ctypes_field_expr(
                node.right, int_env, expr_env, structs
            )
            return bsz * cnt_l, bal, bsgn, f"{brepr}*{cnt_l}"
    if isinstance(node, ast.Call):
        fn = _dotted_tail(node.func)
        if fn == "POINTER":
            return 8, 8, False, "POINTER"
    tail = _dotted_tail(node)
    if tail is not None:
        if tail in structs:
            st = structs[tail]
            return st.size, st.align, False, tail
        if tail in _CTYPES_SCALAR_MAP:
            _, sz, al, sgn = _CTYPES_SCALAR_MAP[tail]
            return sz, al, sgn, tail
    return 8, 8, False, "unknown"


def _resolve_ctypes_abi(
    node: ast.expr,
    expr_env: dict[str, ast.expr],
    depth: int = 0,
) -> ABIType:
    if depth > 8:
        return ABIType.scalar("ptr")
    if isinstance(node, ast.Constant) and node.value is None:
        return ABIType.scalar("void")
    if isinstance(node, ast.Name) and node.id in expr_env:
        return _resolve_ctypes_abi(expr_env[node.id], expr_env, depth + 1)
    if isinstance(node, ast.Call):
        fn = _dotted_tail(node.func)
        if fn in ("POINTER", "pointer"):
            return ABIType.scalar("ptr")
    tail = _dotted_tail(node)
    if tail is not None and tail in _CTYPES_SCALAR_MAP:
        return ABIType(kind=_CTYPES_SCALAR_MAP[tail][0])
    return ABIType.scalar("ptr")


def parse_python_ctypes_bridge(
    py_text: str,
) -> tuple[dict[str, ParsedStruct], dict[str, FFISignature]]:
    """Parse Python `ctypes.Structure` layouts and `.argtypes`/`.restype` bindings via AST."""
    tree = ast.parse(py_text)
    int_env: dict[str, int] = {}
    expr_env: dict[str, ast.expr] = {}
    list_env: dict[str, list[ast.expr]] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            tgt = node.targets[0]
            if isinstance(tgt, ast.Name):
                iv = _eval_int_ast(node.value, int_env)
                if iv is not None:
                    int_env[tgt.id] = iv
                elif isinstance(node.value, (ast.List, ast.Tuple)):
                    list_env[tgt.id] = list(node.value.elts)
                else:
                    expr_env[tgt.id] = node.value
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value:
            iv = _eval_int_ast(node.value, int_env)
            if iv is not None:
                int_env[node.target.id] = iv
            elif isinstance(node.value, (ast.List, ast.Tuple)):
                list_env[node.target.id] = list(node.value.elts)
            else:
                expr_env[node.target.id] = node.value

    structs: dict[str, ParsedStruct] = {}
    for node in tree.body:
        if not isinstance(node, ast.ClassDef):
            continue
        is_struct = any(_dotted_tail(base) == "Structure" for base in node.bases)
        if not is_struct:
            continue
        packed = False
        fields: list[ParsedField] = []
        for stmt in node.body:
            if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1:
                t = stmt.targets[0]
                if isinstance(t, ast.Name) and t.id == "_pack_":
                    pv = _eval_int_ast(stmt.value, int_env)
                    if pv == 1:
                        packed = True
                elif (
                    isinstance(t, ast.Name)
                    and t.id == "_fields_"
                    and isinstance(stmt.value, (ast.List, ast.Tuple))
                ):
                    for elt in stmt.value.elts:
                        if isinstance(elt, ast.Tuple) and len(elt.elts) >= 2:
                            fn_node, ft_node = elt.elts[0], elt.elts[1]
                            if isinstance(fn_node, ast.Constant) and isinstance(fn_node.value, str):
                                sz, al, sgn, repr_s = _resolve_ctypes_field_expr(
                                    ft_node, int_env, expr_env, structs
                                )
                                fields.append(
                                    ParsedField(
                                        name=fn_node.value,
                                        size=sz,
                                        align=al,
                                        is_signed=sgn,
                                        type_repr=repr_s,
                                    )
                                )
        structs[node.name] = _compute_parsed_layout(node.name, fields, packed=packed)

    argtypes_map: dict[str, tuple[ABIType, ...]] = {}
    argtypes_aliases: list[tuple[str, str]] = []
    restype_map: dict[str, ABIType] = {}

    def _expand_arg_list(val_node: ast.expr) -> list[ast.expr] | None:
        if isinstance(val_node, (ast.List, ast.Tuple)):
            return list(val_node.elts)
        if isinstance(val_node, ast.Name) and val_node.id in list_env:
            return list_env[val_node.id]
        if isinstance(val_node, ast.BinOp) and isinstance(val_node.op, ast.Mult):
            left_elts = _expand_arg_list(val_node.left)
            right_n = _eval_int_ast(val_node.right, int_env)
            if left_elts is not None and right_n is not None and right_n >= 0:
                return left_elts * right_n
            right_elts = _expand_arg_list(val_node.right)
            left_n = _eval_int_ast(val_node.left, int_env)
            if right_elts is not None and left_n is not None and left_n >= 0:
                return right_elts * left_n
        if isinstance(val_node, ast.BinOp) and isinstance(val_node.op, ast.Add):
            le = _expand_arg_list(val_node.left)
            re_ = _expand_arg_list(val_node.right)
            if le is not None and re_ is not None:
                return le + re_
        return None

    for node in ast.walk(tree):
        if not (isinstance(node, ast.Assign) and len(node.targets) == 1):
            continue
        tgt = node.targets[0]
        if not isinstance(tgt, ast.Attribute):
            continue
        if tgt.attr not in ("argtypes", "restype"):
            continue
        if not isinstance(tgt.value, ast.Attribute):
            continue
        fn_name = tgt.value.attr
        if tgt.attr == "argtypes":
            elts = _expand_arg_list(node.value)
            if elts is not None:
                argtypes_map[fn_name] = tuple(_resolve_ctypes_abi(e, expr_env) for e in elts)
            elif (
                isinstance(node.value, ast.Attribute)
                and node.value.attr == "argtypes"
                and isinstance(node.value.value, ast.Attribute)
            ):
                argtypes_aliases.append((fn_name, node.value.value.attr))
        else:
            restype_map[fn_name] = _resolve_ctypes_abi(node.value, expr_env)

    for dst_fn, src_fn in argtypes_aliases:
        if dst_fn not in argtypes_map and src_fn in argtypes_map:
            argtypes_map[dst_fn] = argtypes_map[src_fn]

    funcs: dict[str, FFISignature] = {}
    for fn_name in sorted(set(argtypes_map) | set(restype_map)):
        funcs[fn_name] = FFISignature(
            name=fn_name,
            argtypes=argtypes_map.get(fn_name, ()),
            restype=restype_map.get(fn_name, ABIType.scalar("i32")),
        )
    return structs, funcs


def _norm_struct_name(name: str) -> str:
    s = name.lower()
    s = re.sub(r"^_c|^_|^dg_", "", s)
    s = re.sub(r"_t$|\d+b$|c$", "", s)
    return re.sub(r"[^a-z0-9]", "", s)


def _pair_structs(
    c_structs: dict[str, ParsedStruct],
    py_structs: dict[str, ParsedStruct],
) -> list[tuple[ParsedStruct, ParsedStruct]]:
    pairs: list[tuple[ParsedStruct, ParsedStruct]] = []
    used_py: set[str] = set()
    for cname, cs in c_structs.items():
        if cname in py_structs:
            pairs.append((cs, py_structs[cname]))
            used_py.add(cname)
            continue
        cn = _norm_struct_name(cname)
        matched: str | None = None
        for pname in py_structs:
            if pname in used_py:
                continue
            if _norm_struct_name(pname) == cn:
                matched = pname
                break
        if matched is None:
            c_fnames = tuple(f.name for f in cs.fields)
            for pname, ps in py_structs.items():
                if pname in used_py:
                    continue
                if tuple(f.name for f in ps.fields) == c_fnames:
                    matched = pname
                    break
        if matched is not None:
            pairs.append((cs, py_structs[matched]))
            used_py.add(matched)
    return pairs


def audit_bridge_pair(
    repo_name: str,
    header_path: Path,
    bridge_path: Path,
    *,
    header_rel: str = "",
    bridge_rel: str = "",
    fail_closed: bool = False,
) -> BridgePairReport:
    """Strictly read-only SF1 audit of one C header <-> Python ctypes bridge pair."""
    header_text = header_path.read_text(encoding="utf-8", errors="replace")
    bridge_text = bridge_path.read_text(encoding="utf-8", errors="replace")

    c_structs, c_funcs, static_asserts = parse_c_header(header_text)
    py_structs, py_funcs = parse_python_ctypes_bridge(bridge_text)

    mismatches: list[str] = []
    struct_details: list[dict[str, object]] = []

    for sname, expected_sz in static_asserts.items():
        if sname in c_structs and c_structs[sname].size != expected_sz:
            mismatches.append(
                f"{repo_name}: static_assert sizeof({sname}) == {expected_sz} "
                f"disagrees with computed {c_structs[sname].size}"
            )

    paired = _pair_structs(c_structs, py_structs)
    if len(c_structs) != len(paired):
        mismatches.append(
            f"{repo_name}: unpaired C structs ({len(paired)}/{len(c_structs)} matched)"
        )

    for cs, ps in paired:
        ok_s = True
        if len(cs.fields) != len(ps.fields):
            ok_s = False
            mismatches.append(
                f"{repo_name}:{cs.name}/{ps.name} field count {len(cs.fields)} != {len(ps.fields)}"
            )
        for idx, (cf, pf, co, po) in enumerate(
            zip(cs.fields, ps.fields, cs.offsets, ps.offsets, strict=False)
        ):
            if (
                co != po
                or cf.size != pf.size
                or cf.align != pf.align
                or cf.is_signed != pf.is_signed
            ):
                ok_s = False
                mismatches.append(
                    f"{repo_name}:{cs.name}[{idx}] ({cf.name}/{pf.name}): "
                    f"C(off={co},sz={cf.size},al={cf.align},sgn={cf.is_signed}) != "
                    f"Py(off={po},sz={pf.size},al={pf.align},sgn={pf.is_signed})"
                )
        if cs.size != ps.size or cs.align != ps.align:
            ok_s = False
            mismatches.append(
                f"{repo_name}:{cs.name}/{ps.name} sizeof/alignof "
                f"C=({cs.size},{cs.align}) != Py=({ps.size},{ps.align})"
            )
        struct_details.append(
            {
                "c_struct": cs.name,
                "py_struct": ps.name,
                "sizeof": cs.size,
                "alignof": cs.align,
                "fields": len(cs.fields),
                "ok": ok_s,
            }
        )

    funcs_checked = 0
    for fn_name, py_sig in py_funcs.items():
        if fn_name not in c_funcs:
            mismatches.append(f"{repo_name}: ctypes binds `{fn_name}` absent from header")
            continue
        funcs_checked += 1
        ok_fn, errs = verify_signature_parity(c_funcs[fn_name], py_sig, fail_closed=False)
        if not ok_fn:
            for e in errs:
                mismatches.append(f"{repo_name}: {e}")

    passed = len(mismatches) == 0
    report = BridgePairReport(
        repo=repo_name,
        header_rel=header_rel or header_path.name,
        bridge_rel=bridge_rel or bridge_path.name,
        passed=passed,
        structs_checked=len(paired),
        functions_checked=funcs_checked,
        static_asserts_checked=len(static_asserts),
        struct_details=tuple(struct_details),
        mismatches=tuple(mismatches),
    )
    if fail_closed and not passed:
        raise LayoutMismatchError("; ".join(mismatches))
    return report


def audit_constellation_readonly(
    constellation_root: Path | None = None,
    pairs: tuple[tuple[str, str, str], ...] = DEFAULT_CONSTELLATION_PAIRS,
) -> tuple[BridgePairReport, ...]:
    """Strictly read-only Channel-1 audit across settled Constellation FFI bridges."""
    root = constellation_root
    if root is None:
        env = os.environ.get("SAFEFFICERT_CONSTELLATION_ROOT")
        if env:
            root = Path(env)
    if root is None or not root.exists():
        raise FileNotFoundError(
            "Constellation root not provided or missing; pass `constellation_root` or set "
            "`SAFEFFICERT_CONSTELLATION_ROOT`."
        )
    reports: list[BridgePairReport] = []
    for repo, hrel, pyrel in pairs:
        hp = root / repo / hrel
        pp = root / repo / pyrel
        if hp.exists() and pp.exists():
            reports.append(
                audit_bridge_pair(
                    repo,
                    hp,
                    pp,
                    header_rel=hrel,
                    bridge_rel=pyrel,
                    fail_closed=False,
                )
            )
    return tuple(reports)


def audit_keymend_rust_readonly(keymend_root: Path | None = None) -> KeyMendAuditReport:
    """Strictly read-only audit of Rust `unsafe` FFI sites in `src/**/*.rs`."""
    root = keymend_root
    if root is None:
        env = os.environ.get("SAFEFFICERT_KEYMEND_ROOT")
        if env:
            root = Path(env)
    if root is None:
        raise FileNotFoundError(
            "KeyMend root not provided; pass `keymend_root` or set `SAFEFFICERT_KEYMEND_ROOT`."
        )
    src_dir = root / "src" if (root / "src").is_dir() else root
    if not src_dir.is_dir():
        raise FileNotFoundError(f"Rust source directory not found: {src_dir}")

    rs_files = sorted(src_dir.rglob("*.rs"))
    before_stats = {f: (f.stat().st_mtime_ns, f.stat().st_size) for f in rs_files}
    summaries: list[KeyMendFileSummary] = []

    for f in rs_files:
        raw = f.read_bytes()
        _ = hashlib.sha256(raw).hexdigest()
        text = raw.decode("utf-8", errors="replace")
        u_lines = 0
        u_blocks = 0
        u_fns = 0
        u_externs = 0
        u_impls = 0
        safety_cmts = 0
        win32_imp = 0
        for line in text.splitlines():
            if "SAFETY:" in line:
                safety_cmts += 1
            if "Win32" in line or 'extern "system"' in line or 'extern "C"' in line:
                win32_imp += 1
            if re.search(r"\bunsafe\b", line):
                u_lines += 1
                stripped = line.strip()
                if stripped.startswith("//"):
                    continue
                if re.search(r"\bunsafe\s+fn\b", line):
                    u_fns += 1
                elif re.search(r"\bunsafe\s+extern\b", line):
                    u_externs += 1
                elif re.search(r"\bunsafe\s+(impl|trait)\b", line):
                    u_impls += 1
                elif re.search(r"\bunsafe\s*\{", line):
                    u_blocks += 1
        summaries.append(
            KeyMendFileSummary(
                rel_path=f.relative_to(root).as_posix(),
                unsafe_lines=u_lines,
                unsafe_blocks=u_blocks,
                unsafe_fns=u_fns,
                unsafe_externs=u_externs,
                unsafe_impls=u_impls,
                safety_comments=safety_cmts,
                win32_ffi_imports=win32_imp,
            )
        )

    after_stats = {f: (f.stat().st_mtime_ns, f.stat().st_size) for f in rs_files}
    read_only_ok = before_stats == after_stats

    return KeyMendAuditReport(
        files_scanned=len(summaries),
        total_unsafe_lines=sum(s.unsafe_lines for s in summaries),
        total_unsafe_blocks=sum(s.unsafe_blocks for s in summaries),
        total_unsafe_fns=sum(s.unsafe_fns for s in summaries),
        total_unsafe_externs=sum(s.unsafe_externs for s in summaries),
        total_unsafe_impls=sum(s.unsafe_impls for s in summaries),
        total_safety_comments=sum(s.safety_comments for s in summaries),
        total_win32_ffi_imports=sum(s.win32_ffi_imports for s in summaries),
        read_only_verified=read_only_ok,
        files=tuple(summaries),
    )
