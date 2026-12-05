module Poly.Core where

--------------------------------------------------------------------------------

open import 1Lab.Prelude

--------------------------------------------------------------------------------

record Poly : Type₁ where
  no-eta-equality
  field
    Base : Type
    Fiber : Base → Type
    Base-set : is-set Base
    Fiber-set : (base : Base) → is-set (Fiber base)

open Poly public

--------------------------------------------------------------------------------

-- | S × Yᵀ
monomial : (S T : Type) ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level T 2 ⦄ → Poly
(monomial S T) .Base = S
(monomial S T) .Fiber = λ _ → T
(monomial S T) .Base-set = hlevel 2
(monomial S T) .Fiber-set = λ _ → hlevel 2

infix 30 _y^_
_y^_ = monomial

-- | S × X⁰
constant : (S : Type) ⦃ _ : H-Level S 2 ⦄ → Poly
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
𝕐^_ : (T : Type) ⦃ _ : H-Level T 2 ⦄ → Poly
𝕐^_ T = monomial ⊤ T
