{-# OPTIONS --type-in-type #-}
module Poly.Example.Wiring.Basic where

--------------------------------------------------------------------------------

open import Data.Fin using (Fin; zero)
open import Data.Product using (_×_; _,_)
open import Poly
open import Poly.Monoidal.Tensor
open import Poly.Wiring.Diagram

--------------------------------------------------------------------------------

-- | Illustration available here:
-- https://www.youtube.com/live/kPfyHwibgzs?feature=share&t=1213
--
-- ACyᴬᴮ ⊗ Byᴬ ⇒ By¹
ACyᴬᴮ : ∀{A B C : Set} → Poly 
ACyᴬᴮ {A} {B} {C} = monomial (A × C) (A × B)

Byᴬ : ∀{A B : Set} → Poly
Byᴬ {A} {B} = monomial B A

By¹ : ∀{B : Set} → Poly
By¹ {B} = monomial B (Fin 1)

ACyᴬᴮ⊗Byᴬ⇒By¹ : ∀{A B C : Set} → Diagram (ACyᴬᴮ {A = A} {B = B} {C = C} ⊗ Byᴬ) By¹
ACyᴬᴮ⊗Byᴬ⇒By¹ .map-base ((A , C) , B) = B
ACyᴬᴮ⊗Byᴬ⇒By¹ .map-fiber ((A , C) , B) zero = (A , B) , A


-- | ACByᴬᴮᴬ ⇒ By¹
ACByᴬᴮᴬ⇒By¹ : ∀{A B C : Set} → monomial (A × C × B) (A × B × A) ⇒ monomial B (Fin 1)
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
A²y⊗yᵃᵃ⇒y : ∀{A : Set} → monomial (A × A) (Fin 1) ⇒ monomial (Fin 1) (Fin 1)
A²y⊗yᵃᵃ⇒y .map-base (A₁ , A₂) = zero
A²y⊗yᵃᵃ⇒y .map-fiber (A₁ , A₂) zero = zero
