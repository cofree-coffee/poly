module Poly.Monoidal.Coproduct.Properties where

--------------------------------------------------------------------------------

import Poly.Monoidal.Coproduct as Coproduct
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Coproduct hiding (+-unital-r-fwd; +-unital-r-bwd; +-unital-l-fwd; +-unital-l-bwd)
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

+⇒-id : ∀{P Q : Poly} → idₚ {P = P} +⇒ idₚ {P = Q} ≡ idₚ
+⇒-id =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (λ q-base → refl)))
    (funextP (⊎-elim (λ p-base → refl) (λ q-base → refl)))

+⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) +⇒ (h ⨟ₚ j) ≡ f +⇒ h ⨟ₚ g +⇒ j
+⇒-⨟ₚ f g h j =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) λ q-base → refl))
    (funextP (⊎-elim (λ p-base → refl) (λ q-base → refl)))

bifunctor-+ : Bifunctor _+_
bifunctor-+ .Bifunctor.bimap = _+⇒_
bifunctor-+ .Bifunctor.identity = +⇒-id
bifunctor-+ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = +⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a coproduct of polynomials is the coproduct of their functors, as a path.
⟦⟧-+-path : ∀{P Q : Poly} → ⟦ P + Q ⟧ ≡ λ X → (⟦ P ⟧ X ⊎ ⟦ Q ⟧ X)
⟦⟧-+-path = funext λ X → ua ⟦⟧-+

--------------------------------------------------------------------------------
-- Unitors

module _ {P : Poly} where
  private
    +-unital-r-fwd : P + 𝟘 ⇒ P
    +-unital-r-fwd = Coproduct.+-unital-r-fwd

    +-unital-r-bwd : P ⇒ P + 𝟘
    +-unital-r-bwd = Coproduct.+-unital-r-bwd

  +-unital-r-base :
    (x : P .Base ⊎ ⊥)
    → inl (+-unital-r-fwd .map-base x) ≡ x
  +-unital-r-base (inl p-base) = refl

  +-unital-r-fiber :
    (base : P .Base ⊎ ⊥) →
    PathP (λ i → (P + 𝟘) .Fiber (+-unital-r-base base i) → (P + 𝟘) .Fiber base) (λ r-fib → +-unital-r-fwd .map-fiber base r-fib) (λ fiber → fiber)
  +-unital-r-fiber (inl p-base) = refl

  +-unital-r : P + 𝟘 ≅ₚ P
  +-unital-r .fwd = +-unital-r-fwd
  +-unital-r .bwd = +-unital-r-bwd
  +-unital-r .fwd-bwd = ⇒-path (funext +-unital-r-base) (funextP +-unital-r-fiber)
  +-unital-r .bwd-fwd = ⇒-path refl refl

module _ {P : Poly} where
  private
    +-unital-l-fwd : 𝟘 + P ⇒ P
    +-unital-l-fwd = Coproduct.+-unital-l-fwd

    +-unital-l-bwd : P ⇒ 𝟘 + P
    +-unital-l-bwd = Coproduct.+-unital-l-bwd

  +-unital-l-base :
    (x : ⊥ ⊎ P .Base)
    → inr (+-unital-l-fwd .map-base x) ≡ x
  +-unital-l-base (inr p-base) = refl

  +-unital-l-fiber :
    (base : ⊥ ⊎ P .Base) →
    PathP (λ i → (𝟘 + P) .Fiber (+-unital-l-base base i) → (𝟘 + P) .Fiber base) (λ r-fib → +-unital-l-fwd .map-fiber base r-fib) (λ fiber → fiber)
  +-unital-l-fiber (inr p-base) = refl

  +-unital-l : (𝟘 + P) ≅ₚ P
  +-unital-l .fwd = +-unital-l-fwd
  +-unital-l .bwd = +-unital-l-bwd
  +-unital-l .fwd-bwd  = ⇒-path (funext +-unital-l-base) (funextP +-unital-l-fiber)
  +-unital-l .bwd-fwd = ⇒-path refl refl
