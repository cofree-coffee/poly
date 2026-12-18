module Poly.Prelude where

open import 1Lab.Prelude hiding (_+_; _◁_; _∨_; ⟦_⟧) public
open import Data.Sum.Base using (_⊎_; inl; inr)

-- | The dependent eliminator of a sum. 1lab has it only as the backward
-- | direction of '⊎-universal'.
⊎-elim
  : ∀ {a b c} {A : Type a} {B : Type b} {C : A ⊎ B → Type c}
  → ((x : A) → C (inl x))
  → ((y : B) → C (inr y))
  → (x : A ⊎ B) → C x
⊎-elim f g (inl x) = f x
⊎-elim f g (inr y) = g y
