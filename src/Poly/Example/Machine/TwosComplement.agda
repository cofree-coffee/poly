module Poly.Example.Machine.TwosComplement where

--------------------------------------------------------------------------------

open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin; suc; zero)
open import Data.List using (_∷_; [])
open import Data.Product using (_,_)
open import Poly
open import Poly.Machine.Mealy

--------------------------------------------------------------------------------

-- | A Mealy Machine for converting binary numbers to their 2's
-- | complement.
2s-complement : Mealy (Fin 2) Bool Bool
2s-complement .map-base (zero , i) = i
2s-complement .map-base (suc zero , false) = true
2s-complement .map-base (suc zero , true) = false
2s-complement .map-fiber (zero , false) _ = zero
2s-complement .map-fiber (zero , true) _ = suc zero
2s-complement .map-fiber (suc zero , i) _ = suc zero

-- | The 2s complement of 001 is 111.
--
-- Note we have to reverse our list because we should be running the
-- algorithm from right to left.
run-2s-complement = process-mealy zero (true ∷ false ∷ false ∷ []) 2s-complement
