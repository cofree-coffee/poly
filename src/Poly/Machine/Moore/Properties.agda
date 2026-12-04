module Poly.Machine.Moore.Properties where

--------------------------------------------------------------------------------

open import Poly.Optic.Lens
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Poly.Machine.Moore

--------------------------------------------------------------------------------

Moore≡Lens : ∀{S I O : Set} → Moore S I O ≡ Lens S S O I
Moore≡Lens = refl
