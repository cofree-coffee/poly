module Poly.Monoidal.Coproduct.Instances where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Monoidal.Coproduct.Base
open import Poly.Monoidal.Coproduct.Properties
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

bifunctor-+ : Bifunctor _+_
bifunctor-+ .Bifunctor.bimap = _+⇒_
bifunctor-+ .Bifunctor.identity = +⇒-id
bifunctor-+ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = +⇒-⨟ₚ f g h j
