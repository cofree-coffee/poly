module Poly.Monoidal.Product.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Functor
open import Poly.Monoidal.Product
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

×⇒-id : ∀{P Q : Poly} → idₚ {P = P} ×⇒ idₚ {P = Q} ≡ idₚ
×⇒-id = ⇒-path refl (funext (λ base → funext λ { (inl fib) → refl ; (inr fib) → refl }))

×⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ×⇒ (h ⨟ₚ j) ≡ f ×⇒ h ⨟ₚ g ×⇒ j
×⇒-⨟ₚ f g h j = ⇒-path refl (funext (λ base → funext λ { (inl fib) → refl ; (inr fib) → refl }))

bifunctor-× : Bifunctor _×ₚ_
bifunctor-× .Bifunctor.bimap = _×⇒_
bifunctor-× .Bifunctor.identity = ×⇒-id
bifunctor-× .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ×⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a product of polynomials is the product of their functors, as a path.
×ₚ-⟦⟧-path : ∀{P Q : Poly} → ⟦ P ×ₚ Q ⟧ ≡ λ X → (⟦ P ⟧ X × ⟦ Q ⟧ X)
×ₚ-⟦⟧-path {P = P} {Q = Q} = funext (λ X → ua (×ₚ-⟦⟧ {P = P} {Q = Q}))
