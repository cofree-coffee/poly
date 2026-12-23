module Poly.Data.Store.Instances where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Monoidal
open import Poly.Data.Store.Base
open import Poly.Data.Store.Properties
open import Poly.Monoidal.Compose
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Comonoid structure

store-comonoid : ∀{S : Type} → Comonoid monoidal-structure-◁ (S y^ S)
store-comonoid .counit = store-counit
store-comonoid .comultiply = store-comultiply
store-comonoid .left-counit = store-left-counit
store-comonoid .right-counit = store-right-counit
store-comonoid .coassociativity = store-coassociativity
