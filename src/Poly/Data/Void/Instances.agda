module Poly.Data.Void.Instances where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Monoidal
open import Poly.Data.Void.Base
open import Poly.Data.Void.Properties
open import Poly.Monoidal.Coproduct
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Comonoid structure

void-comonoid : Comonoid monoidal-structure-+ 𝟘
void-comonoid .counit = void-counit
void-comonoid .comultiply = void-comultiply
void-comonoid .left-counit = void-left-counit
void-comonoid .right-counit = void-right-counit
void-comonoid .coassociativity = void-coassociativity
