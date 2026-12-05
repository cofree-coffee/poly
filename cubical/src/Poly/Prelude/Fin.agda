module Poly.Prelude.Fin where

--------------------------------------------------------------------------------

open import 1Lab.Prelude

--------------------------------------------------------------------------------

data Fin : Nat → Type where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)
