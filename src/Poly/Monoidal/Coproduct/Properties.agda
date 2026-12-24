module Poly.Monoidal.Coproduct.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Coproduct.Base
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

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a coproduct of polynomials is the coproduct of their functors, as a path.
⟦⟧-+-path : ∀{P Q : Poly} → ⟦ P + Q ⟧ ≡ λ X → (⟦ P ⟧ X ⊎ ⟦ Q ⟧ X)
⟦⟧-+-path = funext λ X → ua ⟦⟧-+

--------------------------------------------------------------------------------
-- Unitors

module _ {P : Poly} where
  +-unitor-r-base :
    (x : P .Base ⊎ ⊥)
    → inl (+-unitor-r-fwd {P} .map-base x) ≡ x
  +-unitor-r-base (inl p-base) = refl

  +-unitor-r-fiber :
    (base : P .Base ⊎ ⊥) →
    PathP (λ i → (P + 𝟘) .Fiber (+-unitor-r-base base i) → (P + 𝟘) .Fiber base) (λ r-fib → +-unitor-r-fwd {P} .map-fiber base r-fib) (λ fiber → fiber)
  +-unitor-r-fiber (inl p-base) = refl

  +-unitor-r : P + 𝟘 ≅ₚ P
  +-unitor-r .fwd = +-unitor-r-fwd {P}
  +-unitor-r .bwd = +-unitor-r-bwd {P}
  +-unitor-r .fwd-bwd = ⇒-path (funext +-unitor-r-base) (funextP +-unitor-r-fiber)
  +-unitor-r .bwd-fwd = ⇒-path refl refl

module _ {P : Poly} where
  +-unitor-l-base :
    (x : ⊥ ⊎ P .Base)
    → inr (+-unitor-l-fwd {P} .map-base x) ≡ x
  +-unitor-l-base (inr p-base) = refl

  +-unitor-l-fiber :
    (base : ⊥ ⊎ P .Base) →
    PathP (λ i → (𝟘 + P) .Fiber (+-unitor-l-base base i) → (𝟘 + P) .Fiber base) (λ r-fib → +-unitor-l-fwd {P} .map-fiber base r-fib) (λ fiber → fiber)
  +-unitor-l-fiber (inr p-base) = refl

  +-unitor-l : (𝟘 + P) ≅ₚ P
  +-unitor-l .fwd = +-unitor-l-fwd {P}
  +-unitor-l .bwd = +-unitor-l-bwd {P}
  +-unitor-l .fwd-bwd  = ⇒-path (funext +-unitor-l-base) (funextP +-unitor-l-fiber)
  +-unitor-l .bwd-fwd = ⇒-path refl refl
