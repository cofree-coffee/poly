module Poly.Data.Vector where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Prelude.Fin
open import Data.List.Base using (List; _∷_; [])
open import Poly
open import Poly.Functor
open import Poly.Data.List hiding (vcons)
--------------------------------------------------------------------------------

vector : Nat → Poly
(vector n) .Base  = Fin 1
(vector n) .Fiber  = λ _ → Fin n

Vector : Nat → Type → Type
Vector n = ⟦ vector n ⟧

length2 : Vector 2 Bool
length2 = zero , λ where
  zero → true
  (suc x) → true

vnil : ∀{A : Type} → Vector 0 A
vnil = zero , λ ()

vcons : ∀{A : Type} → {n : Nat} → A → Vector n A → Vector (suc n) A
vcons a (base , fiber) = base , λ where
  zero → a
  (suc x) → fiber x

vector⇒list : ∀{A : Type} → ∀ (n : Nat) → Vector n A → List A
vector⇒list n (base , fiber) = n , fiber

list⇒vector : ∀{A : Type} → List A → Σ[ n ∈ Nat ] Vector n A
list⇒vector (base , fiber) = base , zero , fiber
