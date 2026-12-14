{-# OPTIONS --cubical --safe --guardedness #-}
-- The old unit test q: hcomp Bool false [i=1 |-> true] : Path Bool false true (a wall that leaves the base).
-- Expected: rejected.
module NegBase where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)

bad : false ≡ true
bad i = hcomp (λ k → λ { (i = i1) → true }) false
