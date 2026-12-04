{-# OPTIONS --type-in-type #-}
module Poly.Functor.Properties where

--------------------------------------------------------------------------------

open import Function using (Morphism; const; id)
open import Poly.Core
open import Poly.Functor
open import Poly.Functor.Set
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

--------------------------------------------------------------------------------

⟦⟧-monomial : ∀{S T : Set} → ⟦ monomial S T ⟧ ≡ const S ×₁ Morphism T
⟦⟧-monomial = refl
