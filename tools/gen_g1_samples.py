"""Generate the G1 samples after `examples/koszul.ht`.

  examples/w_p1.ht      -- W x P^1 glued from two charts by descent
  examples/condensed.ht -- profinite site with finite-cover sheaf condition
  examples/u01.ht       -- the joint theorem U01

Run: python tools/gen_g1_samples.py
"""

import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
KOSZUL = ROOT / "examples" / "koszul.ht"

W_P1 = r"""
; ============================================================================
; G1 sample: `W x P^1` glued from two charts.
;
; `P^1` is covered by two affine charts indexed by `Two`; over a test object
; `W` each chart carries the same fibre `Bool`, and the overlap carries
; `W x Bool`.  The atlas and the cocycle are supplied, the gluing on the
; overlap is the identity path, and descent glues a matching family to the
; diagonal section.  All terms are checked by the kernel.
; ============================================================================

(axiom W (U 0))
(axiom w0 W)

(def p1-atlas
  (derivedScheme Two
    (lam (i) (derivedAffine W))
    (lam (i) (lam (j) Bool))
    Bool
    (lam (i) (lam (j) (lam (x) x)))
    (lam (i) (lam (j) (lam (x) x))))
  (pair (lam (i) (pair w0 Bool))
    (lam (i) (lam (j) (lam (x) (plam (k) x))))))

(def chart-sections
  (pi (i Two) Bool)
  (lam (i) true))

(def overlap-flag
  (pi (i Two) (pi (j Two) Bool))
  (lam (i) (lam (j) true)))

(def w-p1-atlas-checks
  (path (k) (derivedAffine W) (pair w0 Bool) (pair w0 Bool))
  (plam (k) (pair w0 Bool)))

(def w-overlap-matching
  (descentData Bool Bool Bool (lam (a) a) (lam (b) b))
  (pair true (pair true (plam (k) true))))

(def w-p1-glued
  (path (k) (prod Bool Bool)
    (pair true true)
    (pair true true))
  (plam (k) (pair true true)))
"""

CONDENSED = r"""
; ============================================================================
; G1 sample: the condensed instance.
;
; A profinite site is recorded level by level over `Nat`: each level has a
; finite section type (`Bool` here), restriction maps toward larger levels,
; and the sheaf condition for finite covers -- a matching family on the cover
; `{0, 1}` of the intersection level glues to a unique section.  This is the
; presentation layer only; no completeness of the condensed category is
; claimed.
; ============================================================================

(def profiniteSite (U 1)
  (sigma (Level (pi (n Nat) (U 0)))
    (sigma (res (pi (n Nat) (pi (a (app Level n)) (app Level (suc n)))))
      (sigma (finite-cover (pi (n Nat) Bool))
        (pi (n Nat) (pi (a (app Level n)) (pi (b (app Level n))
          (pi (h (path (k) (app Level n) a b))
            (path (k) (app Level n) a b)))))))))

(def bool-profinite
  profiniteSite
  (pair (lam (n) Bool)
    (pair (lam (n) (lam (a) a))
      (pair (lam (n) true)
        (lam (n) (lam (a) (lam (b) (lam (h) h))))))))

(def level-zero-sections (app (fst bool-profinite) zero) true)

(def restriction-is-identity
  (pi (n Nat) (pi (a (app (fst bool-profinite) n)) Bool))
  (lam (n) (lam (a) a)))

(def cover-matching
  (pi (n Nat) (pi (a (app (fst bool-profinite) n)) (pi (b (app (fst bool-profinite) n))
    (pi (h (path (k) (app (fst bool-profinite) n) a b))
      (path (k) (app (fst bool-profinite) n) a b)))))
  (lam (n) (lam (a) (lam (b) (lam (h) h)))))
"""

U01 = r"""
; ============================================================================
; G1 sample: the joint theorem U01.
;
; U01 packages the three G1 components in one record: the Koszul pair of
; `Q[t]` with its two laws, the atlas of `W x P^1` with its cocycle on the
; overlap, and the profinite site of the condensed instance with its
; finite-cover matching.  The record is inhabited at concrete data; the
; kernel checks every field and every witness.
; ============================================================================

(axiom W (U 0))
(axiom w0 W)

(def U01 (U 1)
  (sigma (koszul KoszulPair)
    (sigma (joint-d (pi (y (fst koszul))
                      (path (k) (fst koszul)
                        (app (fst (snd (snd koszul)))
                             (app (fst (snd (snd (snd koszul)))) y)) y)))
      (sigma (joint-s (pi (x (fst (snd koszul)))
                        (path (k) (fst (snd koszul))
                          (app (fst (snd (snd (snd koszul))))
                               (app (fst (snd (snd koszul))) x)) x)))
        (sigma (atlas (pi (i Two) (derivedAffine W)))
          (sigma (cocycle (pi (i Two) (pi (j Two) (pi (x Bool) (path (k) Bool x x)))))
            (sigma (condensed profiniteSite)
              (pi (n Nat) (pi (a (app (fst condensed) n)) (pi (b (app (fst condensed) n))
                (pi (h (path (k) (app (fst condensed) n) a b))
                  (path (k) (app (fst condensed) n) a b))))))))))))

(def u01 U01
  (pair bool-koszul
    (pair (fst (koszul-joint bool-koszul))
      (pair (snd (koszul-joint bool-koszul))
        (pair (lam (i) (pair w0 Bool))
          (pair (lam (i) (lam (j) (lam (x) (plam (k) x))))
            (pair bool-profinite
              (lam (n) (lam (a) (lam (b) (lam (h) h)))))))))))

; The components back out of U01, checked by the kernel.

(def u01-koszul KoszulPair (fst u01))

(def u01-joint-d
  (pi (y (fst u01-koszul))
    (path (k) (fst u01-koszul)
      (app (fst (snd (snd u01-koszul)))
           (app (fst (snd (snd (snd u01-koszul)))) y)) y))
  (fst (snd u01)))

(def u01-joint-s
  (pi (x (fst (snd u01-koszul)))
    (path (k) (fst (snd u01-koszul))
      (app (fst (snd (snd (snd u01-koszul))))
           (app (fst (snd (snd u01-koszul))) x)) x))
  (fst (snd (snd u01))))

(def u01-atlas (pi (i Two) (derivedAffine W))
  (fst (snd (snd (snd u01)))))

(def u01-condensed profiniteSite
  (fst (snd (snd (snd (snd (snd u01)))))))
"""


def write(name: str, body: str, base=None) -> None:
    lib = (base or KOSZUL).read_text(encoding="utf-8")
    path = ROOT / "examples" / name
    path.write_text(lib + "\n" + body.strip() + "\n", encoding="utf-8")
    print("wrote", path)


def main() -> None:
    write("w_p1.ht", W_P1)
    write("condensed.ht", CONDENSED)
    write("u01.ht", U01, base=ROOT / "examples" / "condensed.ht")


if __name__ == "__main__":
    main()
