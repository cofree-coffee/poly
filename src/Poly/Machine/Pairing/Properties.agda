module Poly.Machine.Pairing.Properties where

--------------------------------------------------------------------------------

open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Poly
open import Poly.Machine.Mealy
open import Poly.Machine.Moore
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Poly.Machine.Pairing

--------------------------------------------------------------------------------

-- | One tick of the closed loop.
annihilate-step
  : ∀ {S T A B : Set}
  → (moore : Moore S A B)
  → (mealy : Mealy T B A)
  → (s : S)
  → (t : T)
  → annihilate moore mealy .map-fiber (s , t) tt
  ≡ (moore .map-fiber s (mealy .map-base (t , moore .map-base s)) , mealy .map-fiber (t , moore .map-base s) tt)
annihilate-step moore mealy s t = refl
