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

-- | The dependent eliminator of a pair whose second part is a sum.
×-⊎-elim
  : ∀ {a b c m} {A : Type a} {B : Type b} {C : Type c} {M : A × (B ⊎ C) → Type m}
  → ((x : A) (y : B) → M (x , inl y))
  → ((x : A) (z : C) → M (x , inr z))
  → (x : A × (B ⊎ C)) → M x
×-⊎-elim f g (x , inl y) = f x y
×-⊎-elim f g (x , inr z) = g x z

-- | The dependent eliminator of a pair whose first part is a sum. Each
-- | case takes the second part first.
⊎-×-elim
  : ∀ {a b c m} {A : Type a} {B : Type b} {C : Type c} {M : (A ⊎ B) × C → Type m}
  → ((z : C) (x : A) → M (inl x , z))
  → ((z : C) (y : B) → M (inr y , z))
  → (x : (A ⊎ B) × C) → M x
⊎-×-elim f g (inl x , z) = f z x
⊎-×-elim f g (inr y , z) = g z y
