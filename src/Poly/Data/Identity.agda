module Poly.Data.Identity where

--------------------------------------------------------------------------------

open import Poly.Prelude hiding (id)
open import Poly
open import Poly.Functor
open import Poly.Monoidal

--------------------------------------------------------------------------------

identity : ∀{A : Type} → ⟦ 𝕐 ⟧ A → A 
identity (tt , f) = f tt

Identity : Type → Type
Identity = ⟦ 𝕐 ⟧

runIdentity : ∀{A : Type} → Identity A → A
runIdentity (tt , fiber) = fiber tt

id' : ∀{A : Type} → Identity A → Identity A
id' id = idₚ {P = 𝕐} ⟨$⟩ id

id : ∀{A : Type} → A → A
id x = snd (id' (tt , λ _ → x)) tt
