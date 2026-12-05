module Poly.Functor where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Functor.Set

open _≃₁_

--------------------------------------------------------------------------------

-- | Interpretation of a Poly as a functor @Set → Set@
instance
  ⟦⟧-Poly : ⟦⟧-notation Poly
  ⟦⟧-Poly = brackets (Type → Type) λ P X → Σ[ base ∈ P .Base ] (P .Fiber base → X)

mapₚ : ∀{P : Poly} → ∀{A B : Type} → (A → B) → ⟦ P ⟧ A → ⟦ P ⟧ B
mapₚ f (base , fiber) = base , λ x → f (fiber x)

_$'_ : ∀{A B : Type} → (A → B) → A → B
f $' x = f x

ηₚ : ∀ {X : Type} → ∀{P Q : Poly} → P ⇒ Q → ⟦ P ⟧ X → ⟦ Q ⟧ X
ηₚ {X} {P} {Q} f (pbase , pfiber) = f .map-base pbase , λ x → pfiber (f .map-fiber pbase x)

-- | Transform a map between polynomials into a natural
-- | transformation (a polymorphic function).
_⟨$⟩_ : ∀{P Q : Poly} → P ⇒ Q → ⟦ P ⟧ ↝ ⟦ Q ⟧
p⇒q ⟨$⟩ (base , fiber) = map-base p⇒q base , λ q-fib → fiber (map-fiber p⇒q base q-fib)

-- | higher order identity
inert : ∀{A B : Type} → ⟦ monomial ⊤ ⊤ ⟧ (A → B) → A → B
inert (tt , f) a = f tt a

polymap : ∀{P Q : Poly} → ⟦ P ⟧ ↝ ⟦ Q ⟧ → P ⇒ Q
polymap f .map-base p-base = fst (f (p-base , id))
polymap f .map-fiber p-base q-fib = snd (f (p-base , id)) q-fib

⟦⟧-𝕐 : ⟦ 𝕐 ⟧ ≃₁ id
⟦⟧-𝕐 .to (_ , f) = f tt
⟦⟧-𝕐 .from x = tt , λ _ → x

⟦⟧-𝕐^ : ∀{ T : Type} → ⟦ 𝕐^ T ⟧ ≃₁ (λ X → T → X)
⟦⟧-𝕐^ .to (_ , f) = f
⟦⟧-𝕐^ .from = tt ,_

⟦⟧-constant : ∀{S : Type} → ⟦ constant S ⟧ ≃₁ (λ _ → S)
⟦⟧-constant .to (s , _) = s
⟦⟧-constant .from = _, λ()
