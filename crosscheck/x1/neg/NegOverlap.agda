{-# OPTIONS --cubical --safe --guardedness #-}
-- Hyperion probe 3 (GL.4 gap): two walls on the same face with different values. Expected: rejected.
module NegOverlap where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)

bad : true ≡ false
bad j = hcomp (λ i → λ { (j = i0) → true ; (j = i0) → false }) true
