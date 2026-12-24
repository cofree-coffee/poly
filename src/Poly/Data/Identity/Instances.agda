module Poly.Data.Identity.Instances where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Monoidal
open import Poly.Data.Identity.Base
open import Poly.Data.Identity.Properties
open import Poly.Monoidal.Compose
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Comonoid structure

identity-comonoid : Comonoid monoidal-structure-◁ 𝕐
identity-comonoid .counit = identity-counit
identity-comonoid .comultiply = identity-comultiply
identity-comonoid .left-counit = identity-left-counit
identity-comonoid .right-counit = identity-right-counit
identity-comonoid .coassociativity = identity-coassociativity
