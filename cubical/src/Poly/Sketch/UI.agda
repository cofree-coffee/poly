module Poly.Sketch.UI where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.List.Base using (List; _∷_; [])
open import Poly
open import Poly.Store
open import Poly.Machines

--------------------------------------------------------------------------------

private variable
  A B C D S T I J O S₁ I₁ J₁ O₁ S₂ I₂ J₂ O₂ : Type
  P Q R : Poly

--------------------------------------------------------------------------------
-- Redux

mkReduxStore : (S → I → S) →  Moore S I S
(mkReduxStore reducer .map-base) = fst
mkReduxStore reducer .map-fiber (state , tt) = reducer state

data Action : Type where
  Increment : Action
  Decrement : Action

reducer : Nat → Action → Nat
reducer n Increment = suc n
reducer zero Decrement = zero
reducer (suc n) Decrement = n

ReduxStore : Moore Nat Action Nat
ReduxStore = mkReduxStore reducer

reduxStep = process-moore 0 (Increment ∷ Increment ∷ Increment ∷ []) ReduxStore

--------------------------------------------------------------------------------
-- React

Component : Type → Type → Type
Component S A = monomial S S ⇒ monomial S A

renderₚ : S → Component S A → A
renderₚ s component = map-fiber {!!} s {!!}

render : Store S A → A
render component = peek (pos component) component

--------------------------------------------------------------------------------
-- Halogen (cofree)

--------------------------------------------------------------------------------
-- Sums 
