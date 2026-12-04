{-# OPTIONS --type-in-type #-}
module Poly.Functor.Properties where

--------------------------------------------------------------------------------

open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Function using (Morphism; const; id)
open import Poly.Core
open import Poly.Functor
open import Poly.Functor.Set
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open _≃_

--------------------------------------------------------------------------------

⟦⟧-𝕐 : ⟦ 𝕐 ⟧ ≃ id
⟦⟧-𝕐 .to (_ , f) = f tt
⟦⟧-𝕐 .from x = tt , λ _ → x

⟦⟧-𝕐^ : ∀{ T : Set} → ⟦ 𝕐^ T ⟧ ≃ Morphism T
⟦⟧-𝕐^ .to (_ , f) = f
⟦⟧-𝕐^ .from = tt ,_

⟦⟧-constant : ∀{S : Set} → ⟦ constant S ⟧ ≃ const S
⟦⟧-constant .to (s , _) = s
⟦⟧-constant .from = _, λ()

⟦⟧-monomial : ∀{S T : Set} → ⟦ monomial S T ⟧ ≡ const S ×₁ Morphism T
⟦⟧-monomial = refl
