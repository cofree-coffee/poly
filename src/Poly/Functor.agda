module Poly.Functor where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map

--------------------------------------------------------------------------------

infix 4 _↝_

-- | Natural transformation between functors on Set.
_↝_ : ∀ {a b c} → (Type a → Type b) → (Type a → Type c) → Type (lsuc a ⊔ b ⊔ c)
F ↝ G = ∀ {A} → F A → G A

-- | Interpretation of a Poly as a functor @Set → Set@
⟦_⟧ : Poly → (Type → Type)
⟦ P ⟧ X = Σ[ base ∈ P .Base ] (P .Fiber base → X)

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

-- | The functor of the identity polynomial is the identity functor.
⟦⟧-𝕐 : ∀{X : Type} → ⟦ 𝕐 ⟧ X ≃ X
⟦⟧-𝕐 .fst (tt , f) = f tt
⟦⟧-𝕐 .snd = is-iso→is-equiv (iso (λ x → tt , (λ _ → x)) (λ _ → refl) λ { (tt , f) → refl })

-- | The functor of the identity polynomial is equal to the identity functor, as a path.
⟦⟧-𝕐-path : ⟦ 𝕐 ⟧ ≡ id
⟦⟧-𝕐-path = funext λ X → ua ⟦⟧-𝕐

-- | The functor of a representable polynomial is the representable functor.
⟦⟧-𝕐^ : ∀{T X : Type} → ⟦ 𝕐^ T ⟧ X ≃ (T → X)
⟦⟧-𝕐^ .fst (tt , fib) t = fib t
⟦⟧-𝕐^ .snd = is-iso→is-equiv (iso (λ f → tt , f) (λ x → refl) λ x → refl)

-- | The functor of a representable polynomial is the representable functor, as a path.
⟦⟧-𝕐^-path : ∀{T : Type} → ⟦ 𝕐^ T ⟧ ≡ (λ X → T → X)
⟦⟧-𝕐^-path = funext (λ X → ua ⟦⟧-𝕐^)

-- | The functor of a constant polynomial is the constant functor.
⟦⟧-constant : ∀{S X : Type} → ⟦ constant S ⟧ X ≃ S
⟦⟧-constant .fst (base , fib) = base
⟦⟧-constant .snd = is-iso→is-equiv (iso (λ s → s , λ ()) (λ x → refl) λ x → Σ-pathp refl (funext (λ ())))

-- | The functor of a constant polynomial is the constant functor, as a path.
⟦⟧-constant-path : ∀{S : Type} → ⟦ constant S ⟧ ≡ λ _ → S
⟦⟧-constant-path = funext (λ X → ua ⟦⟧-constant)
