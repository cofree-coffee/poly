module Poly.Data.Void.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Data.Void.Base
open import Poly.Map.Iso
open import Poly.Monoidal.Coproduct
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Extension

void-equiv : ∀{A : Type} → Void A ≃ ⊥
void-equiv .fst = void-elim
void-equiv .snd =
  is-iso→is-equiv
    (iso
      (λ ())
      (λ x → absurd x)
      λ (x , f) → absurd x
    )

void-path : Void ≡ λ X → ⊥
void-path = funext (λ x → ua void-equiv)

--------------------------------------------------------------------------------
-- Initial Object

𝟘-unique : ∀{P : Poly} → (f g : 𝟘 ⇒ P) → f ≡ g
𝟘-unique f g = ⇒-path (funext λ ()) (funextP λ ())

--------------------------------------------------------------------------------

void-left-counit
  : void-comultiply ⨟ₚ void-counit +⇒ idₚ ≡ +-unitor-l .bwd
void-left-counit = ⇒-path refl refl

void-right-counit
  : void-comultiply ⨟ₚ idₚ +⇒ void-counit ≡ +-unitor-r .bwd
void-right-counit = ⇒-path (funext λ ()) (funextP λ ())

void-coassociativity
  : void-comultiply ⨟ₚ idₚ +⇒ void-comultiply
  ≡ void-comultiply ⨟ₚ void-comultiply +⇒ idₚ ⨟ₚ +-assoc .bwd
void-coassociativity = ⇒-path refl refl
