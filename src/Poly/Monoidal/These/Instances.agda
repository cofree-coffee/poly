module Poly.Monoidal.These.Instances where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Monoidal.These.Base
open import Poly.Monoidal.These.Properties
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

bifunctor-∨ : Bifunctor _∨_
bifunctor-∨ .Bifunctor.bimap = _∨⇒_
bifunctor-∨ .Bifunctor.identity = ∨⇒-id
bifunctor-∨ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ∨⇒-⨟ₚ f g h j

bifunctor-Ⓥ : Bifunctor _Ⓥ_
bifunctor-Ⓥ .Bifunctor.bimap = _Ⓥ⇒_
bifunctor-Ⓥ .Bifunctor.identity = Ⓥ⇒-id
bifunctor-Ⓥ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = Ⓥ⇒-⨟ₚ f g h j

bifunctor-⊘ : Bifunctor _⊘_
bifunctor-⊘ .Bifunctor.bimap = _⊘⇒_
bifunctor-⊘ .Bifunctor.identity = ⊘⇒-id
bifunctor-⊘ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ⊘⇒-⨟ₚ f g h j

bifunctor-⊛ : Bifunctor _⊛_
bifunctor-⊛ .Bifunctor.bimap = _⊛⇒_
bifunctor-⊛ .Bifunctor.identity = ⊛⇒-id
bifunctor-⊛ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ⊛⇒-⨟ₚ f g h j
