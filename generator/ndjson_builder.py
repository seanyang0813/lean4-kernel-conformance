"""Zero-dependency Lean 4.36.0 (`lean4export 3.1.0`) NDJSON export builder.

Provides a clean, composable Python API for constructing minimal, self-contained
`lean4export 3.1.0` NDJSON test vectors targeting individual Lean 4 kernel rules,
historical bugs, and deep-recursion stress scenarios.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Iterable, List, Optional, Sequence


META_LINE = json.dumps(
    {
        "meta": {
            "exporter": {"name": "lean4export", "version": "3.1.0"},
            "format": {"version": "3.1.0"},
            "lean": {"githash": "lean4-kernel-conformance", "version": "4.36.0"},
        }
    },
    separators=(",", ":"),
)


@dataclass(frozen=True)
class BasePrelude:
    """Handles for a minimal verified `Eq` + `Nat` prelude."""

    l1: int
    prop: int
    type0: int
    nat_n: int
    nat_c: int
    nat_zero_n: int
    nat_zero_c: int
    nat_succ_n: int
    nat_succ_c: int
    nat_rec_n: int
    eq_n: int
    eq_refl_n: int
    eq_rec_n: int


@dataclass(frozen=True)
class BoolPrelude:
    """Handles for `Bool` (false, true, rec)."""

    bool_n: int
    bool_c: int
    false_n: int
    false_c: int
    true_n: int
    true_c: int
    rec_n: int


@dataclass(frozen=True)
class NatOpsPrelude:
    """Handles for certified `Nat` binary ops (`add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`)."""

    add_n: int
    add_c: int
    sub_n: int
    sub_c: int
    mul_n: int
    mul_c: int
    div_n: int
    div_c: int
    mod_n: int
    mod_c: int
    pred_n: int
    pred_c: int


class ExportBuilder:
    """Constructs valid or intentionally malformed `lean4export 3.1.0` NDJSON streams."""

    def __init__(self, include_meta: bool = True) -> None:
        self.lines: List[str] = [META_LINE] if include_meta else []
        self.next_name: int = 1
        self.next_level: int = 1
        self.next_expr: int = 0
        self._name_cache: dict[tuple[int, str], int] = {}
        self._level_cache: dict[tuple, int] = {}
        self._expr_cache: dict[tuple, int] = {}

    def raw_line(self, obj: dict) -> None:
        self.lines.append(json.dumps(obj, separators=(",", ":")))

    def finish(self) -> str:
        return "\n".join(self.lines) + ("\n" if self.lines else "")

    # ---- Names ----

    def name_str(self, pre: int, s: str) -> int:
        key = (pre, s)
        if key in self._name_cache:
            return self._name_cache[key]
        nid = self.next_name
        self.next_name += 1
        self.raw_line({"in": nid, "str": {"pre": pre, "str": s}})
        self._name_cache[key] = nid
        return nid

    def name_num(self, pre: int, num: int) -> int:
        nid = self.next_name
        self.next_name += 1
        self.raw_line({"in": nid, "num": {"pre": pre, "i": num}})
        return nid

    def name_path(self, *parts: str) -> int:
        cur = 0
        for p in parts:
            cur = self.name_str(cur, p)
        return cur

    # ---- Universe Levels (canonically deduplicated per lean4export 3.1.0) ----

    def level_succ(self, inner: int) -> int:
        key = ("succ", inner)
        if key in self._level_cache:
            return self._level_cache[key]
        lid = self.next_level
        self.next_level += 1
        self.raw_line({"il": lid, "succ": inner})
        self._level_cache[key] = lid
        return lid

    def level_max(self, a: int, b: int) -> int:
        key = ("max", a, b)
        if key in self._level_cache:
            return self._level_cache[key]
        lid = self.next_level
        self.next_level += 1
        self.raw_line({"il": lid, "max": [a, b]})
        self._level_cache[key] = lid
        return lid

    def level_imax(self, a: int, b: int) -> int:
        key = ("imax", a, b)
        if key in self._level_cache:
            return self._level_cache[key]
        lid = self.next_level
        self.next_level += 1
        self.raw_line({"il": lid, "imax": [a, b]})
        self._level_cache[key] = lid
        return lid

    def level_param(self, name_id: int) -> int:
        key = ("param", name_id)
        if key in self._level_cache:
            return self._level_cache[key]
        lid = self.next_level
        self.next_level += 1
        self.raw_line({"il": lid, "param": name_id})
        self._level_cache[key] = lid
        return lid

    # ---- Expressions (canonically hash-consed per lean4export 3.1.0) ----

    def _intern_expr(self, key: tuple, body: dict) -> int:
        if key in self._expr_cache:
            return self._expr_cache[key]
        eid = self.next_expr
        self.next_expr += 1
        rec = {"ie": eid}
        rec.update(body)
        self.raw_line(rec)
        self._expr_cache[key] = eid
        return eid

    def bvar(self, idx: int) -> int:
        return self._intern_expr(("bvar", idx), {"bvar": idx})

    def sort(self, level: int) -> int:
        return self._intern_expr(("sort", level), {"sort": level})

    def cnst(self, name: int, us: Sequence[int] = ()) -> int:
        us_t = tuple(us)
        return self._intern_expr(("const", name, us_t), {"const": {"name": name, "us": list(us_t)}})

    def app(self, fn: int, arg: int) -> int:
        return self._intern_expr(("app", fn, arg), {"app": {"fn": fn, "arg": arg}})

    def apps(self, fn: int, args: Iterable[int]) -> int:
        cur = fn
        for a in args:
            cur = self.app(cur, a)
        return cur

    def lam(self, name: int, ty: int, body: int, bi: str = "default") -> int:
        return self._intern_expr(
            ("lam", name, ty, body, bi),
            {"lam": {"name": name, "type": ty, "body": body, "binderInfo": bi}},
        )

    def forall_e(self, name: int, ty: int, body: int, bi: str = "default") -> int:
        return self._intern_expr(
            ("forallE", name, ty, body, bi),
            {"forallE": {"name": name, "type": ty, "body": body, "binderInfo": bi}},
        )

    def let_e(self, name: int, ty: int, val: int, body: int, non_dep: bool = False) -> int:
        return self._intern_expr(
            ("letE", name, ty, val, body, non_dep),
            {"letE": {"name": name, "type": ty, "value": val, "body": body, "nondep": non_dep}},
        )

    def proj(self, type_name: int, idx: int, struct_expr: int) -> int:
        return self._intern_expr(
            ("proj", type_name, idx, struct_expr),
            {"proj": {"typeName": type_name, "idx": idx, "struct": struct_expr}},
        )

    def nat_lit(self, decimal: str | int) -> int:
        s = str(decimal)
        return self._intern_expr(("natVal", s), {"natVal": s})

    def str_lit(self, text: str) -> int:
        return self._intern_expr(("strVal", text), {"strVal": text})

    def mdata(self, expr: int, data: Optional[dict] = None) -> int:
        d = data or {}
        dkey = json.dumps(d, sort_keys=True, separators=(",", ":"))
        return self._intern_expr(("mdata", expr, dkey), {"mdata": {"data": d, "expr": expr}})

    # ---- Declarations ----

    def add_axiom(
        self, name: int, params: Sequence[int], ty: int, is_unsafe: bool = False
    ) -> None:
        self.raw_line(
            {
                "axiom": {
                    "name": name,
                    "levelParams": list(params),
                    "type": ty,
                    "isUnsafe": is_unsafe,
                }
            }
        )

    def add_def(
        self,
        name: int,
        params: Sequence[int],
        ty: int,
        val: int,
        hints: object = None,
        safety: str = "safe",
        all_names: Optional[Sequence[int]] = None,
    ) -> None:
        if hints is None:
            hints = {"regular": 1}
        self.raw_line(
            {
                "def": {
                    "name": name,
                    "levelParams": list(params),
                    "type": ty,
                    "value": val,
                    "hints": hints,
                    "safety": safety,
                    "all": list(all_names) if all_names is not None else [name],
                }
            }
        )

    def add_thm(self, name: int, params: Sequence[int], ty: int, val: int) -> None:
        self.raw_line(
            {
                "thm": {
                    "name": name,
                    "levelParams": list(params),
                    "type": ty,
                    "value": val,
                    "all": [name],
                }
            }
        )

    def add_opaque(
        self, name: int, params: Sequence[int], ty: int, val: int, is_unsafe: bool = False
    ) -> None:
        self.raw_line(
            {
                "opaque": {
                    "name": name,
                    "levelParams": list(params),
                    "type": ty,
                    "value": val,
                    "isUnsafe": is_unsafe,
                    "all": [name],
                }
            }
        )

    def add_quot(self, name: int, params: Sequence[int], ty: int, kind: str) -> None:
        self.raw_line(
            {
                "quot": {
                    "name": name,
                    "levelParams": list(params),
                    "type": ty,
                    "kind": kind,
                }
            }
        )

    def add_inductive(self, types: list[dict], ctors: list[dict], recs: list[dict]) -> None:
        for t in types:
            t.setdefault("isUnsafe", False)
        for c in ctors:
            c.setdefault("isUnsafe", False)
        for r in recs:
            r.setdefault("isUnsafe", False)
        self.raw_line({"inductive": {"types": types, "ctors": ctors, "recs": recs}})

    # ---- Reusable Standard Preludes ----

    def emit_eq(self) -> tuple[int, int, int, int, int, int]:
        """Emit standard `Eq` inductive (`Prop`, `k=true`). Returns `(l1, prop, type0, eq_n, eq_refl_n, eq_rec_n)`."""
        l1 = self.level_succ(0)
        prop = self.sort(0)
        type0 = self.sort(l1)
        u_n = self.name_str(0, "u")
        u = self.level_param(u_n)
        v_n = self.name_str(0, "u_1")
        v = self.level_param(v_n)
        sort_u = self.sort(u)
        sort_v = self.sort(v)

        alpha_n = self.name_str(0, "alpha")
        a_n = self.name_str(0, "a")
        b_n = self.name_str(0, "b")
        m_n = self.name_str(0, "motive")
        h_n = self.name_str(0, "h")
        t_n = self.name_str(0, "t")

        bv0, bv1, bv2, bv3, bv4 = (self.bvar(i) for i in range(5))

        eq_n = self.name_str(0, "Eq")
        eq_refl_n = self.name_str(eq_n, "refl")
        eq_rec_n = self.name_str(eq_n, "rec")

        eq_u = self.cnst(eq_n, [u])
        eq_refl_u = self.cnst(eq_refl_n, [u])

        eq_ty = self.forall_e(alpha_n, sort_u, self.forall_e(a_n, bv0, self.forall_e(b_n, bv1, prop)))
        refl_ty = self.forall_e(
            alpha_n,
            sort_u,
            self.forall_e(a_n, bv0, self.apps(eq_u, [bv1, bv0, bv0])),
        )
        mot_ty = self.forall_e(
            b_n, bv1, self.forall_e(t_n, self.apps(eq_u, [bv2, bv1, bv0]), sort_v)
        )
        minor_ty = self.apps(bv0, [bv1, self.apps(eq_refl_u, [bv2, bv1])])
        rec_ty = self.forall_e(
            alpha_n,
            sort_u,
            self.forall_e(
                a_n,
                bv0,
                self.forall_e(
                    m_n,
                    mot_ty,
                    self.forall_e(
                        h_n,
                        minor_ty,
                        self.forall_e(
                            b_n,
                            bv3,
                            self.forall_e(
                                t_n,
                                self.apps(eq_u, [bv4, bv3, bv0]),
                                self.apps(bv3, [bv1, bv0]),
                            ),
                        ),
                    ),
                ),
            ),
        )
        rule_rhs = self.lam(
            alpha_n,
            sort_u,
            self.lam(a_n, bv0, self.lam(m_n, mot_ty, self.lam(h_n, minor_ty, bv0))),
        )
        self.add_inductive(
            types=[
                {
                    "name": eq_n,
                    "levelParams": [u_n],
                    "type": eq_ty,
                    "numParams": 2,
                    "numIndices": 1,
                    "all": [eq_n],
                    "ctors": [eq_refl_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": eq_refl_n,
                    "levelParams": [u_n],
                    "type": refl_ty,
                    "induct": eq_n,
                    "cidx": 0,
                    "numParams": 2,
                    "numFields": 0,
                }
            ],
            recs=[
                {
                    "name": eq_rec_n,
                    "levelParams": [v_n, u_n],
                    "type": rec_ty,
                    "all": [eq_n],
                    "numParams": 2,
                    "numIndices": 1,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": eq_refl_n, "nfields": 0, "rhs": rule_rhs}],
                    "k": True,
                }
            ],
        )
        return (l1, prop, type0, eq_n, eq_refl_n, eq_rec_n)

    def emit_eq_and_nat(self) -> BasePrelude:
        """Emit standard `Eq` and `Nat` (`zero`, `succ`, `rec`) inductives."""
        l1, prop, type0, eq_n, eq_refl_n, eq_rec_n = self.emit_eq()
        u_n = self.name_str(0, "u")
        u = self.level_param(u_n)
        sort_u = self.sort(u)

        n_n = self.name_str(0, "n")
        m_n = self.name_str(0, "motive")
        z_n = self.name_str(0, "zero")
        s_n = self.name_str(0, "succ")
        ih_n = self.name_str(0, "ih")
        t_n = self.name_str(0, "t")
        bv0, bv1, bv2, bv3 = (self.bvar(i) for i in range(4))

        nat_n = self.name_str(0, "Nat")
        nat_zero_n = self.name_str(nat_n, "zero")
        nat_succ_n = self.name_str(nat_n, "succ")
        nat_rec_n = self.name_str(nat_n, "rec")

        nat_c = self.cnst(nat_n)
        nat_zero_c = self.cnst(nat_zero_n)
        nat_succ_c = self.cnst(nat_succ_n)
        nat_rec_u = self.cnst(nat_rec_n, [u])

        succ_ty = self.forall_e(n_n, nat_c, nat_c)
        mot_ty = self.forall_e(t_n, nat_c, sort_u)
        minor_z_ty = self.app(bv0, nat_zero_c)
        minor_s_ty = self.forall_e(
            n_n,
            nat_c,
            self.forall_e(ih_n, self.app(bv2, bv0), self.app(bv3, self.app(nat_succ_c, bv1))),
        )
        rec_ty = self.forall_e(
            m_n,
            mot_ty,
            self.forall_e(
                z_n,
                minor_z_ty,
                self.forall_e(
                    s_n, minor_s_ty, self.forall_e(t_n, nat_c, self.app(bv3, bv0))
                ),
            ),
        )
        rule_z_rhs = self.lam(
            m_n, mot_ty, self.lam(z_n, minor_z_ty, self.lam(s_n, minor_s_ty, bv1))
        )
        rule_s_rhs = self.lam(
            m_n,
            mot_ty,
            self.lam(
                z_n,
                minor_z_ty,
                self.lam(
                    s_n,
                    minor_s_ty,
                    self.lam(
                        n_n,
                        nat_c,
                        self.apps(bv1, [bv0, self.apps(nat_rec_u, [bv3, bv2, bv1, bv0])]),
                    ),
                ),
            ),
        )
        self.add_inductive(
            types=[
                {
                    "name": nat_n,
                    "levelParams": [],
                    "type": type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [nat_n],
                    "ctors": [nat_zero_n, nat_succ_n],
                    "numNested": 0,
                    "isRec": True,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": nat_zero_n,
                    "levelParams": [],
                    "type": nat_c,
                    "induct": nat_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                },
                {
                    "name": nat_succ_n,
                    "levelParams": [],
                    "type": succ_ty,
                    "induct": nat_n,
                    "cidx": 1,
                    "numParams": 0,
                    "numFields": 1,
                },
            ],
            recs=[
                {
                    "name": nat_rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [nat_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 2,
                    "rules": [
                        {"ctor": nat_zero_n, "nfields": 0, "rhs": rule_z_rhs},
                        {"ctor": nat_succ_n, "nfields": 1, "rhs": rule_s_rhs},
                    ],
                    "k": False,
                }
            ],
        )
        return BasePrelude(
            l1=l1,
            prop=prop,
            type0=type0,
            nat_n=nat_n,
            nat_c=nat_c,
            nat_zero_n=nat_zero_n,
            nat_zero_c=nat_zero_c,
            nat_succ_n=nat_succ_n,
            nat_succ_c=nat_succ_c,
            nat_rec_n=nat_rec_n,
            eq_n=eq_n,
            eq_refl_n=eq_refl_n,
            eq_rec_n=eq_rec_n,
        )

    def emit_bool(self, p: BasePrelude) -> BoolPrelude:
        """Emit standard `Bool` inductive (`false`, `true`, `rec`)."""
        u_n = self.name_str(0, "u")
        u = self.level_param(u_n)
        sort_u = self.sort(u)
        m_n = self.name_str(0, "motive")
        f_n = self.name_str(0, "false")
        t_n = self.name_str(0, "true")
        x_n = self.name_str(0, "x")
        bv0, bv1, bv2 = self.bvar(0), self.bvar(1), self.bvar(2)

        bool_n = self.name_str(0, "Bool")
        false_n = self.name_str(bool_n, "false")
        true_n = self.name_str(bool_n, "true")
        rec_n = self.name_str(bool_n, "rec")

        bool_c = self.cnst(bool_n)
        false_c = self.cnst(false_n)
        true_c = self.cnst(true_n)

        mot_ty = self.forall_e(x_n, bool_c, sort_u)
        mf_ty = self.app(bv0, false_c)
        mt_ty = self.app(bv1, true_c)
        rec_ty = self.forall_e(
            m_n,
            mot_ty,
            self.forall_e(
                f_n, mf_ty, self.forall_e(t_n, mt_ty, self.forall_e(x_n, bool_c, self.app(bv2, bv0)))
            ),
        )
        # Wait: inside `forall x, motive x`, binders are [motive=3, f=2, t=1, x=0] -> `bv3`!
        bv3 = self.bvar(3)
        rec_ty = self.forall_e(
            m_n,
            mot_ty,
            self.forall_e(
                f_n, mf_ty, self.forall_e(t_n, mt_ty, self.forall_e(x_n, bool_c, self.app(bv3, bv0)))
            ),
        )
        rf = self.lam(m_n, mot_ty, self.lam(f_n, mf_ty, self.lam(t_n, mt_ty, bv1)))
        rt = self.lam(m_n, mot_ty, self.lam(f_n, mf_ty, self.lam(t_n, mt_ty, bv0)))
        self.add_inductive(
            types=[
                {
                    "name": bool_n,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [bool_n],
                    "ctors": [false_n, true_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": false_n,
                    "levelParams": [],
                    "type": bool_c,
                    "induct": bool_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                },
                {
                    "name": true_n,
                    "levelParams": [],
                    "type": bool_c,
                    "induct": bool_n,
                    "cidx": 1,
                    "numParams": 0,
                    "numFields": 0,
                },
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [bool_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 2,
                    "rules": [
                        {"ctor": false_n, "nfields": 0, "rhs": rf},
                        {"ctor": true_n, "nfields": 0, "rhs": rt},
                    ],
                    "k": False,
                }
            ],
        )
        return BoolPrelude(
            bool_n=bool_n,
            bool_c=bool_c,
            false_n=false_n,
            false_c=false_c,
            true_n=true_n,
            true_c=true_c,
            rec_n=rec_n,
        )

    def emit_nat_basic_ops(self, p: BasePrelude) -> NatOpsPrelude:
        """Emit standard `Nat.add`, `Nat.pred`, `Nat.sub`, `Nat.mul` definitions."""
        x_n = self.name_str(0, "x")
        y_n = self.name_str(0, "y")
        ih_n = self.name_str(0, "ih")
        bv0, bv1, bv2, bv3 = (self.bvar(i) for i in range(4))
        nat_rec_1 = self.cnst(p.nat_rec_n, [p.l1])
        bin_ty = self.forall_e(x_n, p.nat_c, self.forall_e(y_n, p.nat_c, p.nat_c))
        un_ty = self.forall_e(x_n, p.nat_c, p.nat_c)
        mot = self.lam(x_n, p.nat_c, p.nat_c)

        # Nat.add a b := Nat.rec (fun _ => Nat) a (fun _ ih => Nat.succ ih) b
        add_n = self.name_str(p.nat_n, "add")
        add_val = self.lam(
            x_n,
            p.nat_c,
            self.lam(
                y_n,
                p.nat_c,
                self.apps(
                    nat_rec_1,
                    [
                        mot,
                        bv1,
                        self.lam(x_n, p.nat_c, self.lam(ih_n, p.nat_c, self.app(p.nat_succ_c, bv0))),
                        bv0,
                    ],
                ),
            ),
        )
        self.add_def(add_n, [], bin_ty, add_val, {"regular": 1})
        add_c = self.cnst(add_n)

        # Nat.pred a := Nat.rec (fun _ => Nat) 0 (fun n _ => n) a
        pred_n = self.name_str(p.nat_n, "pred")
        pred_val = self.lam(
            x_n,
            p.nat_c,
            self.apps(
                nat_rec_1,
                [
                    mot,
                    p.nat_zero_c,
                    self.lam(x_n, p.nat_c, self.lam(ih_n, p.nat_c, bv1)),
                    bv0,
                ],
            ),
        )
        self.add_def(pred_n, [], un_ty, pred_val, {"regular": 1})
        pred_c = self.cnst(pred_n)

        # Nat.sub a b := Nat.rec (fun _ => Nat) a (fun _ ih => Nat.pred ih) b
        sub_n = self.name_str(p.nat_n, "sub")
        sub_val = self.lam(
            x_n,
            p.nat_c,
            self.lam(
                y_n,
                p.nat_c,
                self.apps(
                    nat_rec_1,
                    [
                        mot,
                        bv1,
                        self.lam(x_n, p.nat_c, self.lam(ih_n, p.nat_c, self.app(pred_c, bv0))),
                        bv0,
                    ],
                ),
            ),
        )
        self.add_def(sub_n, [], bin_ty, sub_val, {"regular": 2})
        sub_c = self.cnst(sub_n)

        # Nat.mul a b := Nat.rec (fun _ => Nat) 0 (fun _ ih => Nat.add ih a) b
        mul_n = self.name_str(p.nat_n, "mul")
        mul_val = self.lam(
            x_n,
            p.nat_c,
            self.lam(
                y_n,
                p.nat_c,
                self.apps(
                    nat_rec_1,
                    [
                        mot,
                        p.nat_zero_c,
                        self.lam(
                            x_n, p.nat_c, self.lam(ih_n, p.nat_c, self.apps(add_c, [bv0, bv3]))
                        ),
                        bv0,
                    ],
                ),
            ),
        )
        self.add_def(mul_n, [], bin_ty, mul_val, {"regular": 2})
        mul_c = self.cnst(mul_n)

        # Placeholder div/mod as axioms only if needed; omit unless explicitly emitted
        return NatOpsPrelude(
            add_n=add_n,
            add_c=add_c,
            sub_n=sub_n,
            sub_c=sub_c,
            mul_n=mul_n,
            mul_c=mul_c,
            div_n=0,
            div_c=0,
            mod_n=0,
            mod_c=0,
            pred_n=pred_n,
            pred_c=pred_c,
        )

    def emit_quot_prelude(self, p: BasePrelude) -> dict[str, int]:
        """Emit standard `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` (requires `Eq` already emitted)."""
        u_n = self.name_str(0, "u")
        v_n = self.name_str(0, "v")
        u = self.level_param(u_n)
        v = self.level_param(v_n)
        sort_u = self.sort(u)
        sort_v = self.sort(v)

        a_n = self.name_str(0, "a")
        b_n = self.name_str(0, "b")
        r_n = self.name_str(0, "r")
        f_n = self.name_str(0, "f")
        h_n = self.name_str(0, "h")
        q_n = self.name_str(0, "q")
        x_n = self.name_str(0, "x")
        y_n = self.name_str(0, "y")
        bv0, bv1, bv2, bv3, bv4, bv5 = (self.bvar(i) for i in range(6))

        quot_n = self.name_str(0, "Quot")
        quot_mk_n = self.name_str(quot_n, "mk")
        quot_lift_n = self.name_str(quot_n, "lift")
        quot_ind_n = self.name_str(quot_n, "ind")

        quot_u = self.cnst(quot_n, [u])
        quot_mk_u = self.cnst(quot_mk_n, [u])
        eq_v = self.cnst(p.eq_n, [v])

        # Quot.{u} : (a : Sort u) -> (r : a -> a -> Prop) -> Sort u
        rel_ty = self.forall_e(x_n, bv0, self.forall_e(y_n, bv1, p.prop))
        quot_ty = self.forall_e(a_n, sort_u, self.forall_e(r_n, rel_ty, sort_u))
        self.add_quot(quot_n, [u_n], quot_ty, "type")

        # Quot.mk.{u} : (a : Sort u) -> (r : a -> a -> Prop) -> a -> Quot.{u} a r
        mk_ty = self.forall_e(
            a_n,
            sort_u,
            self.forall_e(
                r_n, rel_ty, self.forall_e(x_n, bv1, self.apps(quot_u, [bv2, bv1]))
            ),
        )
        self.add_quot(quot_mk_n, [u_n], mk_ty, "ctor")

        # Quot.lift.{u, v} : {a : Sort u} -> {r : a -> a -> Prop} -> {b : Sort v} ->
        #   (f : a -> b) -> (forall x y, r x y -> Eq.{v} b (f x) (f y)) -> Quot.{u} a r -> b
        f_ty = self.forall_e(x_n, bv2, bv1)
        h_ty = self.forall_e(
            x_n,
            bv3,
            self.forall_e(
                y_n,
                bv4,
                self.forall_e(
                    h_n,
                    self.apps(bv4, [bv1, bv0]),
                    self.apps(eq_v, [bv4, self.app(bv3, bv2), self.app(bv3, bv1)]),
                ),
            ),
        )
        lift_ty = self.forall_e(
            a_n,
            sort_u,
            self.forall_e(
                r_n,
                rel_ty,
                self.forall_e(
                    b_n,
                    sort_v,
                    self.forall_e(
                        f_n,
                        f_ty,
                        self.forall_e(
                            h_n,
                            h_ty,
                            self.forall_e(q_n, self.apps(quot_u, [bv4, bv3]), bv3),
                        ),
                    ),
                ),
            ),
        )
        self.add_quot(quot_lift_n, [u_n, v_n], lift_ty, "lift")

        # Quot.ind.{u} : {a : Sort u} -> {r : a -> a -> Prop} -> {b : Quot a r -> Prop} ->
        #   (forall x, b (Quot.mk r x)) -> (q : Quot a r) -> b q
        b_ty = self.forall_e(q_n, self.apps(quot_u, [bv1, bv0]), p.prop)
        ind_h_ty = self.forall_e(
            x_n, bv2, self.app(bv1, self.apps(quot_mk_u, [bv3, bv2, bv0]))
        )
        ind_ty = self.forall_e(
            a_n,
            sort_u,
            self.forall_e(
                r_n,
                rel_ty,
                self.forall_e(
                    b_n,
                    b_ty,
                    self.forall_e(
                        h_n,
                        ind_h_ty,
                        self.forall_e(
                            q_n, self.apps(quot_u, [bv3, bv2]), self.app(bv2, bv0)
                        ),
                    ),
                ),
            ),
        )
        self.add_quot(quot_ind_n, [u_n], ind_ty, "ind")

        # Quot.sound.{u} : {a : Sort u} -> {r : a -> a -> Prop} -> {x y : a} ->
        #   r x y -> Eq.{u} (Quot.{u} a r) (Quot.mk.{u} a r x) (Quot.mk.{u} a r y)
        quot_sound_n = self.name_str(quot_n, "sound")
        eq_u = self.cnst(p.eq_n, [u])
        sound_ty = self.forall_e(
            a_n,
            sort_u,
            self.forall_e(
                r_n,
                rel_ty,
                self.forall_e(
                    x_n,
                    bv1,
                    self.forall_e(
                        y_n,
                        bv2,
                        self.forall_e(
                            h_n,
                            self.apps(bv2, [bv1, bv0]),
                            self.apps(
                                eq_u,
                                [
                                    self.apps(quot_u, [bv4, bv3]),
                                    self.apps(quot_mk_u, [bv4, bv3, bv2]),
                                    self.apps(quot_mk_u, [bv4, bv3, bv1]),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.add_axiom(quot_sound_n, [u_n], sound_ty)
        return {
            "quot_n": quot_n,
            "quot_mk_n": quot_mk_n,
            "quot_lift_n": quot_lift_n,
            "quot_ind_n": quot_ind_n,
            "quot_sound_n": quot_sound_n,
        }

    def add_eq_check_thm(
        self, p: BasePrelude, thm_name: str, ty: int, lhs: int, rhs: int, eq_level: Optional[int] = None
    ) -> None:
        """Emit `theorem <thm_name> : Eq ty lhs rhs := Eq.refl ty rhs`."""
        lvl = p.l1 if eq_level is None else eq_level
        eq_c = self.cnst(p.eq_n, [lvl])
        refl_c = self.cnst(p.eq_refl_n, [lvl])
        tn = self.name_str(0, thm_name)
        self.add_thm(tn, [], self.apps(eq_c, [ty, lhs, rhs]), self.apps(refl_c, [ty, rhs]))
