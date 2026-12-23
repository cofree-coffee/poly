module Poly.Prelude.Fin.Base where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Data.List.Base using (List; _∷_; [])
open import Data.Sum.Base using (_⊎_; inl; inr)

--------------------------------------------------------------------------------

data Fin : Nat → Type where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

splitAt : ∀ m {n} → Fin (m + n) → Fin m ⊎ Fin n
splitAt zero i = inr i
splitAt (suc m) zero = inl zero
splitAt (suc m) (suc i) with splitAt m i
... | inl j = inl (suc j)
... | inr j = inr j

tabulate : ∀ {ℓ} {A : Type ℓ} {n} → (Fin n → A) → List A
tabulate {n = zero} f = []
tabulate {n = suc n} f = f zero ∷ tabulate (λ i → f (suc i))
