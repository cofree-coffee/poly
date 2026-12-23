module Poly.Monoidal.Compose.Comonad.Base where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Monoidal
open import Poly.Functor
open import Poly.Monoidal.Compose.Base
open import Poly.Monoidal.Compose.Instances
open import Poly.Prelude

--------------------------------------------------------------------------------

-- class Functor w => Comonad w where
--   extract :: w a -> a
--   duplicate :: w a -> w (w a)
--   extend :: (w a -> b) -> w a -> w b
--
-- See also: Poly.Algebra.Comonoid, Poly.Functor, Notebook.ComonoidToComonad

extract : ∀{P : Poly} {A : Type} → Comonoid monoidal-structure-◁ P → ⟦ P ⟧ A → A
extract C = ⟦⟧-𝕐 .fst ∘ ηₚ (C .counit)

duplicate : ∀{P : Poly} {A : Type} → Comonoid monoidal-structure-◁ P → ⟦ P ⟧ A → ⟦ P ⟧ (⟦ P ⟧ A)
duplicate {P} C = ⟦⟧-◁ {P = P} {Q = P} .fst ∘ ηₚ (C .comultiply)

extend : ∀{P : Poly} {A B : Type} → Comonoid monoidal-structure-◁ P → (⟦ P ⟧ A → B) → ⟦ P ⟧ A → ⟦ P ⟧ B
extend {P} C f = mapₚ {P = P} f ∘ duplicate C
