-- | Comonoids on Poly
module Poly.Algebra.Comonoid where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------

record ProposedComonoid (_⊙_ : Poly → Poly → Poly) (I : Poly) : Type₁ where
  constructor proposedComonoid
  field
    P : Poly
    e : P ⇒ I 
    _⋆_ : P ⇒ P ⊙ P

-- comonoid-pow : ∀{P : Poly} → (n : ℕ) → (ProposedComonoid P) → P ⇒ pow-◁ n P
-- comonoid-pow {P} zero comonoid = ProposedComonoid.e comonoid 
-- comonoid-pow {P} (suc zero) comonoid = ◁-id-intro P
-- comonoid-pow {P} (suc (suc n)) comonoid = (comonoid-pow (suc n) comonoid) ⨟ₚ {!!}
