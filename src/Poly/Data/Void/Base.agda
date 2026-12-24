module Poly.Data.Void.Base where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Functor
open import Poly.Monoidal.Coproduct
open import Poly.Prelude

--------------------------------------------------------------------------------

Void : Type → Type
Void = ⟦ 𝟘 ⟧

void-elim : ∀{A B : Type} → Void A → B
void-elim ()

--------------------------------------------------------------------------------
-- Comonoid structure

void-counit : 𝟘 ⇒ 𝟘
void-counit .map-base ()
void-counit .map-fiber ()

void-comultiply : 𝟘 ⇒ 𝟘 + 𝟘
void-comultiply = +-split-r
