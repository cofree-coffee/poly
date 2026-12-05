module Poly.Example.Machine.Counter where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Data.Fin.Base using (Fin; fzero)
open import Data.List.Base using (List; _∷_; [])
open import Data.Nat.Base using (Nat; zero; suc; max)
open import Poly.Core
open import Poly.Map
open import Poly.Machine.Moore

--------------------------------------------------------------------------------

-- | A Moore machine that sets its state to the max of the input ands
-- current state.
--
-- ℕy^ℕ ⇒ ℕy^ℕ
--
-- monomial ℕ ℕ ⇒ monomial ℕ ℕ
latch : Moore Nat Nat Nat
map-base latch = id
map-fiber latch = max

run-latch = process-moore 0 (1 ∷ 2 ∷ 2 ∷ 4 ∷ 3 ∷ 1 ∷ []) latch 

-- | Counter takes unchanging input and produces as output the
-- sequence of natural numbers 0, 1, 2, 3, ... .
--
-- ℕy^ℕ ⇒ ℕy
--
-- monomial ℕ ℕ ⇒ monomial ℕ (Fin 1)
counter : Moore Nat (Fin 1) Nat
counter .map-base = id
counter .map-fiber n _ = suc n

run-counter = process-moore' 0 (fzero ∷ fzero ∷ fzero ∷ fzero ∷ []) counter

_ : run-counter ≡ (0 ∷ 1 ∷ 2 ∷ 3 ∷ [] , 4)
_ = refl

_ : run-latch ≡ (4 , 4)
_ = refl
