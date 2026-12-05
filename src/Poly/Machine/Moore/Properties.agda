module Poly.Machine.Moore.Properties where

--------------------------------------------------------------------------------

open import Poly.Optic.Lens
open import Poly.Prelude
open import Poly.Machine.Moore

--------------------------------------------------------------------------------

Moore≡Lens : ∀{S I O : Type} → Moore S I O ≡ Lens S S O I
Moore≡Lens = refl
