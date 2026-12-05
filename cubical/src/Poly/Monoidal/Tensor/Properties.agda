module Poly.Monoidal.Tensor.Properties where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Poly.Core
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

⊗-is-set-poly : ∀{P Q : Poly} → is-set-poly P → is-set-poly Q → is-set-poly (P ⊗ Q)
⊗-is-set-poly P-set Q-set .base-set = ×-is-hlevel 2 (P-set .base-set) (Q-set .base-set)
⊗-is-set-poly P-set Q-set .fiber-set (p-base , q-base) =
  ×-is-hlevel 2 (P-set .fiber-set p-base) (Q-set .fiber-set q-base)
