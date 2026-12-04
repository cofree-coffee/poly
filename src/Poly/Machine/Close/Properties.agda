module Poly.Machine.Close.Properties where

--------------------------------------------------------------------------------

open import Data.Product using (_,_)
open import Data.Unit using (⊤; tt)
open import Poly
open import Poly.Machine.Mealy
open import Poly.Machine.Moore
open import Poly.Machine.Pairing
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Poly.Machine.Close

--------------------------------------------------------------------------------

close-eval-fiber
  : ∀ {P Q : Poly}
  → (p : P .Base)
  → (σ : Q ⇒ 𝕐)
  → (f : P ⇒ Q)
  → close-eval {P} {Q} .map-fiber (p , σ , f) tt ≡ close {P} {Q} .map-fiber (p , σ , f) tt
close-eval-fiber p σ f = refl

annihilate-pair-fiber
  : ∀ {S T A B : Set}
  → (moore : Moore S A B)
  → (mealy : Mealy T B A)
  → (s : S)
  → (t : T)
  → pair (moore ⨟ₚ moore-interface) (curry-mealy mealy) .map-fiber (s , t) tt
  ≡ annihilate moore mealy .map-fiber (s , t) tt
annihilate-pair-fiber moore mealy s t = refl
