{-# OPTIONS --cubical --safe --guardedness #-}
-- Cross-check X1 (2026-12-12): the statements proved by Hyperion-TT in examples/ua-two-sided.ht,
-- examples/propext.ht and examples/hits.ht, restated with the SAME definitions (Equiv as a pair of a
-- map and "every fibre is contractible") and proved in Cubical Agda 2.8.0 / cubical 0.9.
-- Universe: Hyperion's U0 is `Type` here (Type ℓ-zero).
module Crosscheck where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool.Base using (Bool; true; false; not)

-- The circle as a HIT declared here (the library copy installed on this machine omits Cubical.HITs).
data S¹ : Type where
  base : S¹
  loop : base ≡ base

-- Hyperion's definitions, verbatim in shape (is-contr, fiber, is-equiv, Equiv).
-- Universe-polymorphic: `u e ≡ P` lives one level up (Hyperion has a separate `is-contr1` for U1).
HContr : ∀ {ℓ} → Type ℓ → Type ℓ
HContr A = Σ[ c ∈ A ] (∀ y → c ≡ y)

HFiber : {A B : Type} → (A → B) → B → Type
HFiber {A} {B} f y = Σ[ x ∈ A ] (f x ≡ y)

HIsEquiv : {A B : Type} → (A → B) → Type
HIsEquiv {A} {B} f = ∀ y → HContr (HFiber f y)

HEquiv : Type → Type → Type
HEquiv A B = Σ[ f ∈ (A → B) ] HIsEquiv f

toLib : {A B : Type} → HEquiv A B → A ≃ B
toLib (f , p) = f , record { equiv-proof = p }

fromLib : {A B : Type} → A ≃ B → HEquiv A B
fromLib (f , e) = f , e .equiv-proof

-- X1-a. Univalence: Σ (u : Equiv A B → A ≡ B). ∀ P. isContr (Σ (e : Equiv A B). u e ≡ P)
univalence-stmt :
  (A B : Type) →
  Σ[ u ∈ (HEquiv A B → A ≡ B) ]
    ((P : A ≡ B) → HContr (Σ[ e ∈ HEquiv A B ] (u e ≡ P)))
univalence-stmt A B = u , (λ P → isEq .equiv-proof P)
  where
    u : HEquiv A B → A ≡ B
    u e = ua (toLib e)

    isEq : isEquiv u
    isEq = isoToIsEquiv (iso u (λ P → fromLib (pathToEquiv P))
             (λ P → cong ua (equivEq refl) ∙ ua-pathToEquiv P)   -- the library's isEquiv is a no-eta record
             (λ e → cong fromLib (pathToEquiv-ua (toLib e))))

-- X1-b. propext for propositions (Hyperion: examples/propext.ht, `propext`).
HProp : Type → Type
HProp A = (x y : A) → x ≡ y

propext-stmt :
  (A B : Type) → HProp A → HProp B → (A → B) → (B → A) → A ≡ B
propext-stmt A B hA hB f g = ua (propBiimpl→Equiv hA hB f g)

-- X1-c. Computation on closed data (Hyperion: examples/hits.ht, `winding-is-false`;
--       and transport along `ua not`).
notnot : (b : Bool) → not (not b) ≡ b
notnot true = refl
notnot false = refl

notEquiv : Bool ≃ Bool
notEquiv = isoToEquiv (iso not not notnot notnot)

transport-ua-not-true : transport (ua notEquiv) true ≡ false
transport-ua-not-true = refl

transport-ua-not-false : transport (ua notEquiv) false ≡ true
transport-ua-not-false = refl

code : S¹ → Type
code base = Bool
code (loop i) = ua notEquiv i

winding : Bool
winding = transport (cong code loop) true

winding-is-false : winding ≡ false
winding-is-false = refl

-- X1-d. uaβ as a PATH (what Cubical Agda provides; Hyperion states it with the same endpoints).
uaβ-stmt : {A B : Type} (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
uaβ-stmt = uaβ
