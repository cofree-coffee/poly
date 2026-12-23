module Poly.Data.Store.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Data.Store.Base
open import Poly.Map.Iso
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Compose.Properties
open import Poly.Prelude

--------------------------------------------------------------------------------

store-left-counit
  : ∀{S : Type}
  → store-comultiply {S} ⨟ₚ store-counit ◁⇒ idₚ ≡ ◁-unit-l .bwd
store-left-counit = ⇒-path refl refl

store-right-counit
  : ∀{S : Type}
  → store-comultiply {S} ⨟ₚ idₚ ◁⇒ store-counit ≡ ◁-unit-r .bwd
store-right-counit = ⇒-path refl refl

store-coassociativity
  : ∀{S : Type}
  → store-comultiply {S} ⨟ₚ idₚ ◁⇒ store-comultiply
  ≡ store-comultiply ⨟ₚ store-comultiply ◁⇒ idₚ ⨟ₚ ◁-assoc .bwd
store-coassociativity = ⇒-path refl refl
