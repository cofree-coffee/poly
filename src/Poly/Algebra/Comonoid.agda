-- | Comonoids on Poly
module Poly.Algebra.Comonoid where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Category.Monoidal
open import Poly.Map.Iso
open import Poly.Prelude

--------------------------------------------------------------------------------

record Comonoid
  {_⊙_ : Poly → Poly → Poly} {Unit : Poly}
  (M : MonoidalStructure _⊙_ Unit)
  (P : Poly)
  : Type where
  no-eta-equality
  open MonoidalStructure M
  open Bifunctor bifunctor

  field
    counit : P ⇒ Unit
    comultiply : P ⇒ P ⊙ P

    left-counit : comultiply ⨟ₚ bimap counit idₚ ≡ unitor-l .bwd
    right-counit : comultiply ⨟ₚ bimap idₚ counit ≡ unitor-r .bwd
    coassociativity : comultiply ⨟ₚ bimap idₚ comultiply ≡ comultiply ⨟ₚ bimap comultiply idₚ ⨟ₚ associator .bwd

open Comonoid public

--------------------------------------------------------------------------------
-- Derived operations

comonoid-fanout
  : ∀{_⊙_ : Poly → Poly → Poly} {Unit : Poly}
    {M : MonoidalStructure _⊙_ Unit} {P Q R : Poly}
  → Comonoid M P
  → P ⇒ Q
  → P ⇒ R
  → P ⇒ Q ⊙ R
comonoid-fanout {M = M} C f g = C .comultiply ⨟ₚ bimap f g
  where
    open MonoidalStructure M
    open Bifunctor bifunctor

-- comonoid-pow : ∀{P : Poly} → (n : ℕ) → (ProposedComonoid P) → P ⇒ pow-◁ n P
-- comonoid-pow {P} zero comonoid = ProposedComonoid.e comonoid
-- comonoid-pow {P} (suc zero) comonoid = ◁-id-intro P
-- comonoid-pow {P} (suc (suc n)) comonoid = (comonoid-pow (suc n) comonoid) ⨟ₚ {!!}
