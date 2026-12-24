module Poly.Data.Identity.Base where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly
open import Poly.Functor hiding (idₚ-component)
open import Poly.Monoidal

--------------------------------------------------------------------------------

Identity : Type → Type
Identity = ⟦ 𝕐 ⟧

mkIdentity : ∀{A : Type} → A → Identity A
mkIdentity x = tt , (λ { tt → x })

runIdentity : ∀{A : Type} → Identity A → A
runIdentity (tt , fiber) = fiber tt

idₚ-component : ∀{A : Type} → Identity A → Identity A
idₚ-component x = idₚ {P = 𝕐} ⟨$⟩ x

id-via-Identity : ∀{A : Type} → A → A
id-via-Identity x = runIdentity (mkIdentity x)

id-via-idₚ : ∀{A : Type} → A → A
id-via-idₚ x = runIdentity (idₚ-component (mkIdentity x))

--------------------------------------------------------------------------------
-- Comonoid structure

identity-counit : 𝕐 ⇒ 𝕐
identity-counit .map-base tt = tt
identity-counit .map-fiber tt tt = tt

identity-comultiply : 𝕐 ⇒ 𝕐 ◁ 𝕐
identity-comultiply .map-base tt = tt , λ s → s
identity-comultiply .map-fiber tt (s , s') = s'
