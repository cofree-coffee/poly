module Poly.Functor.Set where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Sum.Base using (_⊎_)

--------------------------------------------------------------------------------

-- * Natural transformations and isomorphisms

private variable
  a b c d : Level

infix 4 _↝_ _≃₁_

-- | Natural transformation between functors on Set.
_↝_ : (Type a → Type b) → (Type a → Type c) → Type (lsuc a ⊔ b ⊔ c)
F ↝ G = ∀ {A} → F A → G A

-- | Natural isomorphism.
record _≃₁_ (F : Type a → Type b) (G : Type a → Type c) : Type (lsuc a ⊔ b ⊔ c) where
  constructor _,_
  field
    to : F ↝ G
    from : G ↝ F

≃-refl : {F : Type a → Type b} → F ≃₁ F
≃-refl = id , id

≃-sym : {F : Type a → Type b} {G : Type a → Type c} → F ≃₁ G → G ≃₁ F
≃-sym (to , from) = from , to

≃-trans : {F : Type a → Type b} {G : Type a → Type c} {H : Type a → Type d} → F ≃₁ G → G ≃₁ H → F ≃₁ H
≃-trans (to₁ , from₁) (to₂ , from₂) = (to₂ ∘ to₁) , (from₁ ∘ from₂)

≃-∘₁
  : {F : Type b → Type c} {G H : Type a → Type b}
  → (map : ∀ {A B} → (A → B) → F A → F B)
  → G ≃₁ H → (F ∘ G) ≃₁ (F ∘ H)
≃-∘₁ map (to , from) = map to , map from

≃-∘₂ : {F : Type a → Type b} {G : Type b → Type c} {H : Type b → Type d} → G ≃₁ H → (G ∘ F) ≃₁ (H ∘ F)
≃-∘₂ (to , from) = to , from

-- * Operations

infixl 23 _+₁_
infixl 25 _×₁_

-- | Sum of two functors (aka. coproduct).
_+₁_ : (F G : Type a → Type b) → Type a → Type b
(F +₁ G) A = F A ⊎ G A

-- | Cartesian product of two functors.
_×₁_ : (F G : Type a → Type b) → Type a → Type b
(F ×₁ G) A = F A × G A

-- | Sum of functors.
Sum₁ : (I : Type a) → (I → Type b → Type (a ⊔ c)) → Type b → Type (a ⊔ c)
Sum₁ I F A = Σ[ i ∈ I ] F i A

-- | Product of functors.
Product₁ : (I : Type a) → (I → Type b → Type (a ⊔ c)) → Type b → Type (a ⊔ c)
Product₁ I F A = (i : I) → F i A

infix 2 Sum₁ Product₁
syntax Sum₁ I (λ i → F) = Σ₁[ i ∈ I ] F
syntax Product₁ I (λ i → F) = Π₁[ i ∈ I ] F

-- | Day convolution.
day : (F : Type a → Type b) (G : Type a → Type c) → Type a → Type (lsuc a ⊔ b ⊔ c)
day {a = a} F G A = Σ[ B ∈ Type a ] Σ[ C ∈ Type a ] (B → C → A) × F B × G C

-- | Closure of Day convolution.
exp : (F : Type a → Type b) (G : Type a → Type c) → Type a → Type (lsuc a ⊔ b ⊔ c)
exp F G A = ∀ {B C} → (A → B → C) → F B → G C
