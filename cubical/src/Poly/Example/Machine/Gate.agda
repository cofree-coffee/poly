module Poly.Example.Machine.Gate where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Data.Fin.Base using (Fin; fzero; fsuc; fin-view; zero; suc)
open import Poly.Core
open import Poly.Map
open import Poly.Machine.Moore
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------
-- Logic Gates

Gate : (I O : Type) ⦃ _ : H-Level I 2 ⦄ ⦃ _ : H-Level O 2 ⦄ → Type
Gate I O = Moore O I O

nand : Fin 2 → Fin 2 → Fin 2
nand a b with fin-view a | fin-view b
... | zero | _ = 1
... | suc _ | zero = 1
... | suc _ | suc _ = 0

-- | NAND
nandₚ : Gate (Fin 2 × Fin 2) (Fin 2)
nandₚ = mds λ (a , b) → nand a b

-- | NOT
not-wire : monomial (Fin 2) (Fin 2 × Fin 2) ⇒ monomial (Fin 2) (Fin 2)
not-wire .map-base s = s
not-wire .map-fiber s x = x , x

notₚ : Gate (Fin 2) (Fin 2)
notₚ = nandₚ ⨟ₚ not-wire

-- | AND
and-wire : monomial (Fin 2) (Fin 2 × Fin 2) ⊗ monomial (Fin 2) (Fin 2 × Fin 2) ⇒ monomial (Fin 2) (Fin 2 × Fin 2)
and-wire .map-base (_ , snd) = snd
and-wire .map-fiber (fst , _) (in-fst , in-snd) = (in-fst , in-snd) , (fst , fst)

andₚ : Moore (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2)
andₚ = uncompute-tensor ⨟ₚ nandₚ ⊗⇒ nandₚ ⨟ₚ and-wire

run = step-moore (1 , 1) ((0 , 0)) andₚ

_ : run ≡ (0 , (0 , 1))
_ = refl
