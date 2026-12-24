module Poly.Monoidal.Tensor.Properties where

--------------------------------------------------------------------------------

open import Algebra.Monoid using (Monoid-on)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Tensor.Base
open import Poly.Prelude

--------------------------------------------------------------------------------

⊗-is-set-poly : ∀{P Q : Poly} → is-set-poly P → is-set-poly Q → is-set-poly (P ⊗ Q)
⊗-is-set-poly P-set Q-set .base-set = ×-is-hlevel 2 (P-set .base-set) (Q-set .base-set)
⊗-is-set-poly P-set Q-set .fiber-set (p-base , q-base) =
  ×-is-hlevel 2 (P-set .fiber-set p-base) (Q-set .fiber-set q-base)

--------------------------------------------------------------------------------
-- Bifunctor

⊗⇒-id : ∀{P Q : Poly} → idₚ {P = P} ⊗⇒ idₚ {P = Q} ≡ idₚ
⊗⇒-id = ⇒-path refl refl

⊗⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ⊗⇒ (h ⨟ₚ j) ≡ f ⊗⇒ h ⨟ₚ g ⊗⇒ j
⊗⇒-⨟ₚ f g h j = ⇒-path refl refl

--------------------------------------------------------------------------------
-- Monoidal structure

⊗-unitor-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊗-unitor-l .fwd ⨟ₚ f ≡ ⊗-second f ⨟ₚ ⊗-unitor-l .fwd
⊗-unitor-l-natural f = ⇒-path refl refl

⊗-unitor-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊗-unitor-r .fwd ⨟ₚ f ≡ ⊗-first f ⨟ₚ ⊗-unitor-r .fwd
⊗-unitor-r-natural f = ⇒-path refl refl

⊗-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ⊗⇒ (g ⊗⇒ h) ⨟ₚ ⊗-assoc .fwd ≡ ⊗-assoc .fwd ⨟ₚ (f ⊗⇒ g) ⊗⇒ h
⊗-assoc-natural f g h = ⇒-path refl refl

⊗-triangle
  : ∀{P Q : Poly}
  → ⊗-second {P = P} (⊗-unitor-l {P = Q} .fwd) ≡ ⊗-assoc .fwd ⨟ₚ ⊗-first (⊗-unitor-r .fwd)
⊗-triangle = ⇒-path refl refl

⊗-pentagon
  : ∀{P Q R S : Poly}
  → ⊗-assoc {P = P} {Q = Q} {R = R ⊗ S} .fwd ⨟ₚ ⊗-assoc .fwd
  ≡ ⊗-second (⊗-assoc .fwd) ⨟ₚ ⊗-assoc .fwd ⨟ₚ ⊗-first (⊗-assoc .fwd)
⊗-pentagon = ⇒-path refl refl

--------------------------------------------------------------------------------
-- Comonoid structure

⊗-left-counit
  : ∀{P : Poly}
  → (f : (p : P .Base) → Monoid-on (P .Fiber p))
  → ⊗-comultiply {P} f ⨟ₚ ⊗-counit f ⊗⇒ idₚ ≡ ⊗-unitor-l .bwd
⊗-left-counit M = ⇒-path refl (funext (λ p-base → funext (λ (tt , f) → Monoid-on.idl (M p-base))))

⊗-right-counit
  : ∀{P : Poly}
  → (f : (p : P .Base) → Monoid-on (P .Fiber p))
  → ⊗-comultiply {P} f ⨟ₚ idₚ ⊗⇒ ⊗-counit f ≡ ⊗-unitor-r .bwd
⊗-right-counit M = ⇒-path refl (funext (λ p-base → funext (λ (f , tt) → Monoid-on.idr (M p-base))))

⊗-coassociativity
  : ∀{P : Poly}
  → (f : (p : P .Base) → Monoid-on (P .Fiber p))
  → ⊗-comultiply {P} f ⨟ₚ idₚ ⊗⇒ ⊗-comultiply f ≡ ⊗-comultiply f ⨟ₚ ⊗-comultiply f ⊗⇒ idₚ ⨟ₚ ⊗-assoc .bwd
⊗-coassociativity M = ⇒-path (funext (λ p-base → refl)) (funext (λ p-base → funext λ x → Monoid-on.associative (M p-base)))

--------------------------------------------------------------------------------
-- Day convolution

-- | The functor of a tensor is a retract of the Day convolution.
-- | The other round trip needs the coend quotient, which 'day' does not have.
⊗-⟦⟧-from-to
  : ∀{P Q : Poly} {X : Type} (x : ⟦ P ⊗ Q ⟧ X)
  → ⊗-⟦⟧-from {P = P} {Q = Q} (⊗-⟦⟧-to {P = P} {Q = Q} x) ≡ x
⊗-⟦⟧-from-to ((p-base , q-base) , f) = refl
