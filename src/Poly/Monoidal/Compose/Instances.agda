module Poly.Monoidal.Compose.Instances where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Category.Monoidal
open import Poly.Map.Iso
open import Poly.Monoidal.Compose.Base
open import Poly.Monoidal.Compose.Properties
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

bifunctor-◁ : Bifunctor _◁_
bifunctor-◁ .Bifunctor.bimap = _◁⇒_
bifunctor-◁ .Bifunctor.identity = ◁⇒-id
bifunctor-◁ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ◁⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Monoidal structure

monoidal-structure-◁ : MonoidalStructure _◁_ 𝕐
monoidal-structure-◁ .MonoidalStructure.bifunctor = bifunctor-◁
monoidal-structure-◁ .MonoidalStructure.unitor-l = ◁-unit-l
monoidal-structure-◁ .MonoidalStructure.unitor-r = ◁-unit-r
monoidal-structure-◁ .MonoidalStructure.associator = ◁-assoc
monoidal-structure-◁ .MonoidalStructure.unitor-l-natural = ◁-unit-l-natural
monoidal-structure-◁ .MonoidalStructure.unitor-r-natural = ◁-unit-r-natural
monoidal-structure-◁ .MonoidalStructure.associator-natural = ◁-assoc-natural
monoidal-structure-◁ .MonoidalStructure.triangle = ◁-triangle
monoidal-structure-◁ .MonoidalStructure.pentagon = ◁-pentagon
