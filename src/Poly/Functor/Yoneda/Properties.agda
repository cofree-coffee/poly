module Poly.Functor.Yoneda.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Functor
open import Poly.Functor.Yoneda.Base

--------------------------------------------------------------------------------

-- | 𝕐^⇒ sends the identity function to the identity lens.
𝕐^⇒-id : ∀ {S : Type} → 𝕐^⇒ (λ (s : S) → s) ≡ idₚ
𝕐^⇒-id = ⇒-path refl refl

-- | 𝕐^⇒ sends a composite of two functions to the composite of their
-- lenses, in the opposite order.
𝕐^⇒-∘
  : ∀ {R S T : Type} (f : R → S) (g : S → T)
  → 𝕐^⇒ g ⨟ₚ 𝕐^⇒ f ≡ 𝕐^⇒ (g ∘ f)
𝕐^⇒-∘ f g = ⇒-path refl refl

-- | The Yoneda equivalence is natural in the polynomial.
yoneda-⟨$⟩
  : ∀ {P Q : Poly} {S : Type} (φ : P ⇒ Q) (a : ⟦ P ⟧ S)
  → yoneda {P = Q} {S = S} .fst (φ ⟨$⟩ a) ≡ yoneda {P = P} {S = S} .fst a ⨟ₚ φ
yoneda-⟨$⟩ φ a = ⇒-path refl refl

-- | The Yoneda equivalence is natural in the set.
yoneda-mapₚ
  : ∀ {P : Poly} {S T : Type} (f : S → T) (a : ⟦ P ⟧ S)
  → yoneda {P = P} {S = T} .fst (mapₚ {P = P} f a) ≡ 𝕐^⇒ f ⨟ₚ yoneda {P = P} {S = S} .fst a
yoneda-mapₚ f a = ⇒-path refl refl
