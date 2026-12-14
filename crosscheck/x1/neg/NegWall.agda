{-# OPTIONS --cubical --safe --guardedness #-}
-- Hyperion probe 2 (GL.4 gap): comp^i Bool [j=0 |-> true, j=1 |-> false] true : Path Bool true false.
-- At j=1 the wall starts at false but the base is true (condition TY.18). Expected: rejected.
module NegWall where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)

bad : true ≡ false
bad j = hcomp (λ i → λ { (j = i0) → true ; (j = i1) → false }) true
