module Poly.Example.Wiring.Basic where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Prelude.Fin
open import Poly
open import Poly.Monoidal.Tensor
open import Poly.Wiring.Diagram

--------------------------------------------------------------------------------

-- | Illustration available here:
-- https://www.youtube.com/live/kPfyHwibgzs?feature=share&t=1213
--
-- ACyᴬᴮ ⊗ Byᴬ ⇒ By¹
ACyᴬᴮ : ∀{A B C : Type} → Poly 
ACyᴬᴮ {A} {B} {C} = monomial (A × C) (A × B)

Byᴬ : ∀{A B : Type} → Poly
Byᴬ {A} {B} = monomial B A

By¹ : ∀{B : Type} → Poly
By¹ {B} = monomial B (Fin 1)

ACyᴬᴮ⊗Byᴬ⇒By¹ : ∀{A B C : Type} → Diagram (ACyᴬᴮ {A = A} {B = B} {C = C} ⊗ Byᴬ) By¹
ACyᴬᴮ⊗Byᴬ⇒By¹ .map-base ((A , C) , B) = B
ACyᴬᴮ⊗Byᴬ⇒By¹ .map-fiber ((A , C) , B) zero = (A , B) , A


-- | ACByᴬᴮᴬ ⇒ By¹
ACByᴬᴮᴬ⇒By¹ : ∀{A B C : Type} → monomial (A × C × B) (A × B × A) ⇒ monomial B (Fin 1)
ACByᴬᴮᴬ⇒By¹ .map-base (A , C , B) = B
ACByᴬᴮᴬ⇒By¹ .map-fiber (A , C , B) zero = A , (B , A)

-- ACyᴬᴮ⊗Byᴬ⇒By¹≡ACByᴬᴮᴬ⇒By¹ : ∀{A B C : Set} → ACyᴬᴮ⊗Byᴬ⇒By¹ ≡ ACByᴬᴮᴬ⇒By¹
-- ACyᴬᴮ⊗Byᴬ⇒By¹≡ACByᴬᴮᴬ⇒By¹ = refl


-- A²y ⊗ yᵃᵃ ⇒ y
--
-- +--+         +--+
-- |  |-A------A|  |
-- |  |-A------A|  |
-- +--+         +--+
--
A²y⊗yᵃᵃ⇒y : ∀{A : Type} → monomial (A × A) (Fin 1) ⇒ monomial (Fin 1) (Fin 1)
A²y⊗yᵃᵃ⇒y .map-base (A₁ , A₂) = zero
A²y⊗yᵃᵃ⇒y .map-fiber (A₁ , A₂) zero = zero
