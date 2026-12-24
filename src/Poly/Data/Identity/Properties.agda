module Poly.Data.Identity.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Data.Identity.Base
open import Poly.Map.Iso
open import Poly.Monoidal.Compose
open import Poly.Prelude

--------------------------------------------------------------------------------

identity-left-counit : identity-comultiply ⨟ₚ identity-counit ◁⇒ idₚ ≡ ◁-unitor-l .bwd
identity-left-counit = ⇒-path refl refl

identity-right-counit : identity-comultiply ⨟ₚ idₚ ◁⇒ identity-counit ≡ ◁-unitor-r .bwd
identity-right-counit = ⇒-path refl refl

identity-coassociativity : identity-comultiply ⨟ₚ idₚ ◁⇒ identity-comultiply
  ≡ identity-comultiply ⨟ₚ identity-comultiply ◁⇒ idₚ ⨟ₚ ◁-assoc .bwd
identity-coassociativity = ⇒-path refl refl
