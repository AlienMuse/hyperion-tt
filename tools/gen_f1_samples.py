"""Generate the F1 samples on top of `examples/toposlib.ht`.

  examples/t01.ht -- geometric morphism and identity localization
  examples/t02.ht -- descent: gluing and uniqueness on {U, V}
  examples/g01.ht -- structure sheaf on `Two` and its compatibility laws
  examples/d01.ht -- local affine atlas with two charts and gluing

Run: python tools/gen_f1_samples.py
"""

import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = ROOT / "examples" / "toposlib.ht"

T01 = r"""
; ============================================================================
; F1 sample T01: the identity localization and the identity geometric
; morphism on an assumed category `C`.  Every law is checked by the kernel:
; the fully-faithful equation uses the two unit laws of E0, and the
; adjunction round trip is reflexivity.
; ============================================================================

(axiom A (U 0))
(axiom sA (is-segal A))
(def C Category (pair A sA))

(def identity-localization
  (lexLocalization C C)
  (pair (identity-functor C)
    (pair (identity-functor C)
      (pair (lam (y) (segal-id A y))
        (pair (lam (x) (segal-id A x))
          (lam (x) (lam (y) (lam (g)
            (concat (shom A x y)
              (compose A x y y g (segal-id A y) sA)
              g
              (compose A x x y (segal-id A x) g sA)
              (segal-unit-right A sA x y g)
              (sym (shom A x y)
                (compose A x x y (segal-id A x) g sA)
                g
                (segal-unit-left A sA x y g)))))))))))

(def identity-geom
  (geomMorphism C C)
  (pair (identity-functor C)
    (pair (identity-functor C)
      (pair (lam (x) (lam (y) (lam (f) f)))
        (pair (lam (x) (lam (y) (lam (g) g)))
          (lam (x) (lam (y) (lam (f) (plam (k) f)))))))))
"""

T02 = r"""
; ============================================================================
; F1 sample T02: descent on the two-open site.
;
; The site `twoSite` has `Bool` sections over every open and identity
; restrictions.  A matching family is a pair `(a, b)` with a path between the
; restrictions; it glues to the diagonal section `(a, a)`, and every matching
; pair is reached from the glued one along the matching path.
; ============================================================================

(def site-sections-zero (app (fst (snd twoSite)) two0) true)
(axiom site-intersection (pi (a Bool) Bool))

(def matching-family
  (descentData Bool Bool Bool (lam (a) a) (lam (b) b))
  (pair true (pair true (plam (k) true))))

(def descent-glue
  (pi (a Bool) (pi (b Bool) (pi (h (path (k) Bool a b))
    (prod Bool Bool))))
  (lam (a) (lam (b) (lam (h) (ann (pair a a) (prod Bool Bool))))))

(def descent-glue-is-matching
  (pi (a Bool) (pi (b Bool) (pi (h (path (k) Bool a b))
    (path (k) Bool (fst (descent-glue a b h)) (snd (descent-glue a b h))))))
  (lam (a) (lam (b) (lam (h) (plam (k) a)))))

(def descent-unique
  (pi (a Bool) (pi (b Bool) (pi (h (path (k) Bool a b))
    (path (k) (prod Bool Bool) (descent-glue a b h) (pair a b)))))
  (lam (a) (lam (b) (lam (h) (plam (k) (pair a (papp h k)))))))
"""

G01 = r"""
; ============================================================================
; F1 sample G01: a structure sheaf on the directed type `Two`, with `Bool`
; sections and identity restrictions.  Both compatibility laws are checked;
; restriction along a composite agrees with the iterated restriction.
; ============================================================================

(axiom A (U 0))
(axiom sA (is-segal A))
(def C Category (pair A sA))

(def bool-structure
  (structureSheaf C)
  (pair (lam (x) Bool)
    (pair (lam (x) (lam (y) (lam (f) (lam (a) a))))
      (pair (lam (x) (lam (a) (plam (k) a)))
        (lam (x) (lam (y) (lam (z) (lam (f) (lam (g) (lam (a)
          (plam (k) a)))))))))))

(axiom x A)
(axiom y A)
(axiom z A)
(axiom f (shom A x y))
(axiom g (shom A y z))

(def structure-restriction
  (path (k) (app (fst bool-structure) z)
    (app (app (app (app (fst (snd bool-structure)) y) z) g)
         (app (app (app (app (fst (snd bool-structure)) x) y) f) true))
    (app (app (app (app (fst (snd bool-structure)) x) z) (compose A x y z f g sA)) true))
  (app (app (app (app (app (app (snd (snd (snd bool-structure))) x) y) z) f) g) true))
"""

D01 = r"""
; ============================================================================
; F1 sample D01: a local affine atlas with two charts.
;
; Charts are derived affines at `Two`; the atlas picks one chart per open and
; carries the gluing path on the overlap.  `derivedScheme` checks the atlas
; and the cocycle; the sample computes both at concrete data.
; ============================================================================

(def two-charts
  (derivedScheme Two
    (lam (i) (derivedAffine Two))
    (lam (i) (lam (j) Bool))
    Bool
    (lam (i) (lam (j) (lam (x) x)))
    (lam (i) (lam (j) (lam (x) x))))
  (pair (lam (i) (pair two0 Bool))
    (lam (i) (lam (j) (lam (x) (plam (k) x))))))

(def chart-at-zero
  (derivedAffine Two)
  (pair two0 Bool))

(def atlas-at-zero
  (derivedAffine Two)
  (app (fst two-charts) two0))

(def atlas-at-zero-is-the-chart
  (path (k) (derivedAffine Two)
    (app (fst two-charts) two0)
    (pair two0 Bool))
  (plam (k) (pair two0 Bool)))

(def gluing-at-zero-one
  (path (k) Bool true true)
  (app (app (app (snd two-charts) two0) two1) true))

(def gluing-at-zero-one-is-refl
  (path (k) Bool true true)
  (plam (k) true))
"""


def write(name: str, body: str) -> None:
    lib = LIB.read_text(encoding="utf-8")
    path = ROOT / "examples" / name
    path.write_text(lib + "\n" + body.strip() + "\n", encoding="utf-8")
    print("wrote", path)


def main() -> None:
    write("t01.ht", T01)
    write("t02.ht", T02)
    write("g01.ht", G01)
    write("d01.ht", D01)


if __name__ == "__main__":
    main()
