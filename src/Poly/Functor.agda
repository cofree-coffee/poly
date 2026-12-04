{-# OPTIONS --type-in-type #-}
module Poly.Functor where

--------------------------------------------------------------------------------

open import Data.Product using (_,_; Σ-syntax; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Function using (id)
open import Poly.Core
open import Poly.Map
open import Poly.Functor.Set

--------------------------------------------------------------------------------

-- | Interpretation of a Poly as a functor @Set → Set@
⟦_⟧ : ∀ {a b} → Poly → (Set a → Set b)
⟦ P ⟧ X = Σ[ base ∈ P .Base ] (P .Fiber base → X)

mapₚ : ∀{P : Poly} → ∀{A B : Set} → (A → B) → ⟦ P ⟧ A → ⟦ P ⟧ B
mapₚ f (base , fiber) = base , λ x → f (fiber x)

_$'_ : ∀{A B : Set} → (A → B) → A → B
f $' x = f x

ηₚ : ∀ {X : Set} → ∀{P Q : Poly} → P ⇒ Q → ⟦ P ⟧ X → ⟦ Q ⟧ X
ηₚ {X} {P} {Q} f (pbase , pfiber) = f .map-base pbase , λ x → pfiber (f .map-fiber pbase x)

-- | Transform a map between polynomials into a natural
-- | transformation (a polymorphic function).
_⟨$⟩_ : ∀{P Q : Poly} → P ⇒ Q → ⟦ P ⟧ ↝ ⟦ Q ⟧
p⇒q ⟨$⟩ (base , fiber) = map-base p⇒q base , λ q-fib → fiber (map-fiber p⇒q base q-fib)

-- | higher order identity
inert : ∀{A B : Set} → ⟦ monomial ⊤ ⊤ ⟧ (A → B) → A → B
inert (tt , f) a = f tt a

polymap : ∀{P Q : Poly} → ⟦ P ⟧ ↝ ⟦ Q ⟧ → P ⇒ Q
polymap f .map-base p-base = proj₁ (f (p-base , id))
polymap f .map-fiber p-base q-fib = proj₂ (f (p-base , id)) q-fib
