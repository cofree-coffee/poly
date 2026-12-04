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
⟦ P ⟧ X = Σ[ tag ∈ P .Base ] (P .Fiber tag → X)

mapₚ : ∀{P : Poly} → ∀{A B : Set} → (A → B) → ⟦ P ⟧ A → ⟦ P ⟧ B
mapₚ f (tag , args) = tag , λ x → f (args x)

_$'_ : ∀{A B : Set} → (A → B) → A → B
f $' x = f x

ηₚ : ∀ {X : Set} → ∀{P Q : Poly} → P ⇒ Q → ⟦ P ⟧ X → ⟦ Q ⟧ X
ηₚ {X} {P} {Q} f (pbase , pfiber) = f .map-base pbase , λ x → pfiber (f .map-fiber pbase x)

-- | Transform a map between polynomials into a natural
-- | transformation (a polymorphic function).
_⟨$⟩_ : ∀{P Q : Poly} → P ⇒ Q → ⟦ P ⟧ ↝ ⟦ Q ⟧
p⇒q ⟨$⟩ (tag , args) = map-base p⇒q tag , λ qargs → args (map-fiber p⇒q tag qargs)

-- | higher order identity
inert : ∀{A B : Set} → ⟦ monomial ⊤ ⊤ ⟧ (A → B) → A → B
inert (tt , f) a = f tt a

polymap : ∀{P Q : Poly} → ⟦ P ⟧ ↝ ⟦ Q ⟧ → P ⇒ Q
polymap f .map-base ptag = proj₁ (f (ptag , id))
polymap f .map-fiber ptag qargs = proj₂ (f (ptag , id)) qargs
