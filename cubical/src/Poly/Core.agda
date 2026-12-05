module Poly.Core where

--------------------------------------------------------------------------------

open import Poly.Prelude

--------------------------------------------------------------------------------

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
