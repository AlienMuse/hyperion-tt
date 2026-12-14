"""Generate the three E1 samples on top of `examples/catlib.ht`.

  examples/yoneda.ht                -- Yoneda at concrete data + a declaration
  examples/product_pullback.ht      -- product and pullback universal properties
  examples/identity_local_square.ht -- the identity local square as a 2-simplex

Run: python tools/gen_e1_samples.py
"""

import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = ROOT / "examples" / "catlib.ht"


YONEDA = r"""
; ============================================================================
; E1 sample: Yoneda at concrete data.
;
; `A` is a category (Segal structure assumed, as in `examples/category.ht`),
; `F` a type-valued presheaf, `x0` a point and `alpha` a natural transformation
; from the representable presheaf at `x0` to `F`.  The two directions and the
; two round trips are applied at these data; the kernel checks every term.
; ============================================================================

(axiom A (U 0))
(axiom sA (is-segal A))
(def C Category (pair A sA))
(axiom x0 A)
(axiom Fe (preSheaf C))
(axiom al (preNat C (representable C x0) Fe))

(def yoneda-eval (app (fst Fe) x0) (yoneda-forward C Fe x0 al))

(def yoneda-round-trip-1
  (path (k) (app (fst Fe) x0)
    (yoneda-forward C Fe x0 (yoneda-backward C Fe x0 yoneda-eval)) yoneda-eval)
  (yoneda-round-trip-forward C Fe x0 yoneda-eval))

(axiom y A)
(axiom u (shom A y x0))

(def yoneda-round-trip-2
  (path (k) (app (fst Fe) y)
    (app (app (fst (yoneda-backward C Fe x0 yoneda-eval)) y) u)
    (app (app (fst al) y) u))
  (yoneda-round-trip-backward C Fe x0 al y u))

; A declaration over the same data; its unfilled field and the explicit
; obligation are written to `yoneda.obligations.json` by `compile`.
(category YC
  (at 1)
  (field carrier (U 0) A)
  (field segal (is-segal carrier) sA)
  (obligation YC_accessible (U 0)))
"""


PRODUCT_PULLBACK = r"""
; ============================================================================
; E1 sample: products and pullbacks, universal property applied at concrete
; data (`Bool`, `Two`).  All laws are pointwise.
; ============================================================================

(def constant-two0 (pi (b Bool) Two) (lam (b) two0))
(def constant-two1 (pi (b Bool) Two) (lam (b) two1))

; product: Bool x Bool, induced map from the projections of a given map.
(def bool-square (prod Bool Bool) (prod-map Bool Bool Bool (lam (b) b) (lam (b) true) true))
(def bool-square-fst
  (path (k) Bool (fst bool-square) true)
  (prod-beta-fst Bool Bool Bool (lam (b) b) (lam (b) true) true))
(def bool-square-snd
  (path (k) Bool (snd bool-square) true)
  (prod-beta-snd Bool Bool Bool (lam (b) b) (lam (b) true) true))
(def bool-square-eta
  (path (k) (prod Bool Bool)
    (prod-map Bool Bool Bool (lam (b) (fst (ann (pair b true) (prod Bool Bool))))
              (lam (b) (snd (ann (pair b true) (prod Bool Bool)))) true)
    (pair true true))
  (prod-eta Bool Bool Bool (lam (b) (ann (pair b true) (prod Bool Bool))) true))

; pullback of the two constant maps Bool -> Two at 0: points are pairs of
; booleans together with a path `0 = 0`.
(def pb-point
  (pb Bool Bool Two constant-two0 constant-two0)
  (pb-map Bool Bool Bool Two constant-two0 constant-two0
          (lam (b) b) (lam (b) true) (lam (b) (plam (k) two0)) true))

(def pb-point-fst
  (path (k) Bool (pb-p1 Bool Bool Two constant-two0 constant-two0 pb-point) true)
  (pb-beta-p1 Bool Bool Bool Two constant-two0 constant-two0
              (lam (b) b) (lam (b) true) (lam (b) (plam (k) two0)) true))

(def pb-point-snd
  (path (k) Bool (pb-p2 Bool Bool Two constant-two0 constant-two0 pb-point) true)
  (pb-beta-p2 Bool Bool Bool Two constant-two0 constant-two0
              (lam (b) b) (lam (b) true) (lam (b) (plam (k) two0)) true))

(def pb-point-commutes
  (path (k) Two
    (constant-two0 (pb-p1 Bool Bool Two constant-two0 constant-two0 pb-point))
    (constant-two0 (pb-p2 Bool Bool Two constant-two0 constant-two0 pb-point)))
  (pb-beta-comm Bool Bool Bool Two constant-two0 constant-two0
                (lam (b) b) (lam (b) true) (lam (b) (plam (k) two0)) true))

(def pb-eta-applied
  (path (k) (pb Bool Bool Two constant-two0 constant-two0)
    (pb-map Bool Bool Bool Two constant-two0 constant-two0
            (lam (z) (pb-p1 Bool Bool Two constant-two0 constant-two0 (pair z (pair true (plam (k) two0)))))
            (lam (z) (pb-p2 Bool Bool Two constant-two0 constant-two0 (pair z (pair true (plam (k) two0)))))
            (lam (z) (pb-comm Bool Bool Two constant-two0 constant-two0 (pair z (pair true (plam (k) two0)))))
            true)
    (pair true (pair true (plam (k) two0))))
  (pb-eta Bool Bool Bool Two constant-two0 constant-two0
          (lam (z) (ann (pair z (pair true (plam (k) two0)))
                        (pb Bool Bool Two constant-two0 constant-two0))) true))
"""


IDENTITY_LOCAL_SQUARE = r"""
; ============================================================================
; E1 sample: the identity local square.
;
; In a Segal type the identity square on an arrow `f` is the 2-simplex
; `(i,j) |-> f(i)`; its composite diagonal is the composite `f` after the
; identity at `y`.  The square commutes by the right unit law, and the E1
; `nat-square` of the identity natural transformation is the same 2-simplex
; with the composite as its diagonal.
; ============================================================================

(axiom A (U 0))
(axiom sA (is-segal A))
(def C Category (pair A sA))
(axiom x A)
(axiom y A)
(axiom f (shom A x y))

(def id-square (shom2 A x y y f (segal-id A y) f) (unit-right-cell A x y f))

(def id-square-composite
  (shom2 A x y y f (segal-id A y) (compose A x y y f (segal-id A y) sA))
  (iscomp A sA x y y f (segal-id A y)))

(def identity-square-commutes
  (path (k) (shom A x y) (compose A x y y f (segal-id A y) sA) f)
  (segal-unit-right A sA x y f))

(def identity-naturality-square
  (shom2 A x y y f (segal-id A y) (compose A x y y f (segal-id A y) sA))
  (nat-square C C (identity-functor C) (identity-functor C) (nat-identity C) x y f))
"""


def write(name: str, body: str) -> None:
    lib = LIB.read_text(encoding="utf-8")
    path = ROOT / "examples" / name
    path.write_text(lib + "\n" + body.strip() + "\n", encoding="utf-8")
    print("wrote", path)


def main() -> None:
    write("yoneda.ht", YONEDA)
    write("product_pullback.ht", PRODUCT_PULLBACK)
    write("identity_local_square.ht", IDENTITY_LOCAL_SQUARE)


if __name__ == "__main__":
    main()
