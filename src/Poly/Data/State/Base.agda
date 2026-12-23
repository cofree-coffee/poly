module Poly.Data.State.Base where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Closed.Hom
open import Poly.Data.Store
open import Poly.Functor
open import Poly.Prelude

--------------------------------------------------------------------------------

state : Type → Poly
state S = [ store S , 𝕐 ]

mkState : ∀{S A : Type} → (S → A × S) → ⟦ state S ⟧ A
mkState f .fst .map-base base = tt
mkState f .fst .map-fiber base tt = f base .snd
mkState f .snd (s , tt) = f s .fst

unState : ∀{S A : Type} → ⟦ state S ⟧ A → (S → A × S)
unState f s = (f .snd (s , tt)) , f .fst .map-fiber s tt

get : ∀{S : Type} → ⟦ state S ⟧ S
get = mkState λ s → s , s

put : ∀{S : Type} → S → ⟦ state S ⟧ ⊤
put s = mkState (λ _ → tt , s)
