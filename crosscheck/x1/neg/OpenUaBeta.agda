{-# OPTIONS --cubical --safe --guardedness #-}
-- uaBeta as a definitional equality for an arbitrary equivalence e and point x. Hyperion's conversion
-- accepts this (docs/models/UNIVALENCE.md section 6); Cubical Agda provides only a path (uaBeta, by transportRefl).
module OpenUaBeta where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence

bad : {A B : Type} (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
bad e x = refl
