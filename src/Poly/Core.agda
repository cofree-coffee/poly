{-# OPTIONS --type-in-type #-}
module Poly.Core where

--------------------------------------------------------------------------------

open import Data.Empty using (⊥)
open import Data.Unit using (⊤)

--------------------------------------------------------------------------------

-- A polynomial functor @p : Set → Set@ is any functor that is
-- isomorphic to a coproduct of representables, morphisms between them
-- is a natural transformation; the category is denoted @Poly@.
--
-- * A note on notation 
-- In David Spivak's work we typically see what the following
-- notation, which he calls Standard Form:
--
-- p ≔ Σ[ i ∈ p(1) ] y^p[i]
--
-- where @p(1)@ denotes a @P .Base@ and @p[i]@ denotes the function @P .Fiber i@.
--
-- We prefer the following equivalent form, as it more closely matches
-- agda's sigma syntax, which will be used henceforth:
--
-- p x ≔ Σ[ i ∈ I ] x^aᵢ
--
-- I is thus @P .Base@ and @aᵢ@ is @P .Fiber i@.
record Poly : Set where
  no-eta-equality
  field
    Base : Set
    Fiber : Base → Set

open Poly public

--------------------------------------------------------------------------------

-- | S × Yᵀ
monomial : Set → Set → Poly
(monomial S T) .Base = S
(monomial S T) .Fiber  = λ _ → T

_y^_ = monomial

-- | S × X⁰
constant : Set → Poly
constant S = monomial S ⊥

𝟘 : Poly
𝟘 = constant ⊥

𝟙 : Poly
𝟙 = constant ⊤

-- | The variable Y.
--
-- ⟦ 𝕐 ⟧ = id
𝕐 : Poly
𝕐 = monomial ⊤ ⊤

-- | Power.
𝕐^_ : Set → Poly
𝕐^_ = monomial ⊤
