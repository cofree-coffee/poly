module Poly.Functor.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Functor

--------------------------------------------------------------------------------

⟦⟧-monomial : ∀{S T : Type} → ⟦ monomial S T ⟧ ≡ (λ X → S × (T → X))
⟦⟧-monomial = refl

-- | mapₚ respects the composition of functions.
mapₚ-∘
  : ∀ {P : Poly} {S X Y : Type} (a : ⟦ P ⟧ S) (g : S → X) (h : X → Y)
  → mapₚ {P = P} h (mapₚ {P = P} g a) ≡ mapₚ {P = P} (h ∘ g) a
mapₚ-∘ a g h = refl

-- | mapₚ of the identity function is the identity.
mapₚ-id : ∀{P : Poly} {A : Type} → (x : ⟦ P ⟧ A) → mapₚ {P = P} id x ≡ x
mapₚ-id x = refl

-- | The natural transformation of a lens commutes with mapₚ.
⟨$⟩-natural
  : ∀ {P Q : Poly} {X Y : Type} (φ : P ⇒ Q) (h : X → Y) (x : ⟦ P ⟧ X)
  → (φ ⟨$⟩ mapₚ {P = P} h x) ≡ mapₚ {P = Q} h (φ ⟨$⟩ x)
⟨$⟩-natural φ h x = refl

-- | The identity lens acts as the identity function.
idₚ-component : ∀{P : Poly} {A : Type} → (x : ⟦ P ⟧ A) → (idₚ {P = P} ⟨$⟩ x ≡ x)
idₚ-component x = refl
