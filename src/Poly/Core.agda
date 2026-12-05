module Poly.Core where

--------------------------------------------------------------------------------

open import Poly.Prelude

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
record Poly : Type₁ where
  no-eta-equality
  field
    Base : Type
    Fiber : Base → Type

open Poly public

record is-set-poly (P : Poly) : Type where
  no-eta-equality
  field
    base-set : is-set (P .Base)
    fiber-set : (base : P .Base) → is-set (P .Fiber base)

open is-set-poly public

--------------------------------------------------------------------------------

-- | S × Yᵀ
monomial : (S T : Type) → Poly
(monomial S T) .Base = S
(monomial S T) .Fiber = λ _ → T

infix 30 _y^_
_y^_ = monomial

-- | S × X⁰
constant : (S : Type) → Poly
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
infix 30 𝕐^_
𝕐^_ : (T : Type) → Poly
𝕐^_ T = monomial ⊤ T
