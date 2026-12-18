module Poly.Data.Store.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Data.Store
open import Poly.Map.Iso
open import Poly.Monoidal.Compose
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

store-comonoid : ∀{S : Type} → Comonoid-◁ (S y^ S)
store-comonoid .Comonoid-◁.counit = store-counit
store-comonoid .Comonoid-◁.comultiply = store-comultiply
store-comonoid .Comonoid-◁.left-counit = store-left-counit
store-comonoid .Comonoid-◁.right-counit = store-right-counit
store-comonoid .Comonoid-◁.coassociativity = store-coassociativity
