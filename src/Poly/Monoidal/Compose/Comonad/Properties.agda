module Poly.Monoidal.Compose.Comonad.Properties where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Monoidal
open import Poly.Functor
open import Poly.Monoidal.Compose.Base
open import Poly.Monoidal.Compose.Comonad.Base
open import Poly.Monoidal.Compose.Instances
open import Poly.Monoidal.Compose.Properties
open import Poly.Prelude

--------------------------------------------------------------------------------

-- extract . duplicate      = id
-- fmap extract . duplicate = id
-- duplicate . duplicate    = fmap duplicate . duplicate

extract-duplicate
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → extract C ∘ duplicate C ≡ id {A = ⟦ P ⟧ A}
extract-duplicate {P} C =
  funext λ x →
    ap
      (λ lens → ⟦⟧-𝕐 .fst (⟦⟧-◁ {P = 𝕐} {Q = P} .fst (ηₚ lens x)))
      (C .left-counit)

map-extract-duplicate
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → mapₚ {P = P} (extract C) ∘ duplicate C ≡ id {A = ⟦ P ⟧ A}
map-extract-duplicate {P} C =
  funext λ x →
    ap
      (λ lens → mapₚ {P = P} (⟦⟧-𝕐 .fst) (⟦⟧-◁ {P = P} {Q = 𝕐} .fst (ηₚ lens x)))
      (C .right-counit)

duplicate-duplicate
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → duplicate C ∘ duplicate {A = A} C ≡ mapₚ {P = P} (duplicate C) ∘ duplicate C
duplicate-duplicate {P} C =
  funext λ x →
    sym
      (ap
        (λ lens →
          mapₚ {P = P} (⟦⟧-◁ {P = P} {Q = P} .fst)
            (⟦⟧-◁ {P = P} {Q = P ◁ P} .fst (ηₚ lens x)))
        (C .coassociativity))
