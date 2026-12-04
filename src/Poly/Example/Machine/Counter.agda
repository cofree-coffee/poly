module Poly.Example.Machine.Counter where

--------------------------------------------------------------------------------

open import Data.Fin using (Fin; zero)
open import Data.List using (_∷_; [])
open import Data.Nat using (_⊔_; ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (id)
open import Poly
open import Poly.Machine.Moore
open import Poly.Monoidal.Product

--------------------------------------------------------------------------------

-- | A Moore machine that sets its state to the max of the input ands
-- current state.
--
-- ℕy^ℕ ⇒ ℕy^ℕ
--
-- monomial ℕ ℕ ⇒ monomial ℕ ℕ
latch : Moore ℕ ℕ ℕ
map-base latch = id
map-fiber latch = _⊔_

run-latch = process-moore 0 (1 ∷ 2 ∷ 2 ∷ 4 ∷ 3 ∷ 1 ∷ []) latch 

-- | Counter takes unchanging input and produces as output the
-- sequence of natural numbers 0, 1, 2, 3, ... .
--
-- ℕy^ℕ ⇒ ℕy
--
-- monomial ℕ ℕ ⇒ monomial ℕ (Fin 1)
counter : Moore ℕ (Fin 1) ℕ
counter .map-base = id
counter .map-fiber n zero =  ℕ.suc n

run-counter = process-moore' 0 (zero ∷ zero ∷ zero ∷ zero ∷ []) counter

-- | A Moore machine that receives a constant input and outputs its
-- state.
--
-- >--1--[ ]--ℕ-->

-- ℕy^ℕ ⇒ ℕy
--
-- monomial ℕ ℕ ⇒ monomial ℕ (Fin 1)
repeater : Moore ℕ (Fin 1) ℕ
repeater .map-base n = n
repeater .map-fiber n zero = n

run-repeater = process-moore' 7 (zero ∷ zero ∷ zero ∷ []) repeater

-- | A Moore machine that receives a natural and outputs Fin 1.
--
-- >--ℕ--[ ]--1-->
--
-- ℕy^ℕ ⇒ y^ℕ
--
-- monomial ℕ ℕ ⇒ monomial (Fin 1) ℕ
const-1 : Moore ℕ ℕ (Fin 1) 
const-1 .map-base n = zero
const-1 .map-fiber n = id

run-const-one = process-moore' 1 (1 ∷ 2 ∷ 3 ∷ []) const-1

-- | The binary categorical product of 'const-1' and 'repeater'.
--
-- >--ℕ+1--[ ]--ℕ-->
--
-- ℕy^ℕ ⇒ ℕy^(ℕ + 1)
--
-- monomial ℕ ℕ ⇒ monomial ℕ (ℕ ⊎ Fin 1)
const-1+repeater' : Moore ℕ (ℕ ⊎ Fin 1) ℕ 
const-1+repeater' .map-base = id
const-1+repeater' .map-fiber n (inj₁ n') = n'
const-1+repeater' .map-fiber n (inj₂ zero) = n

-- | The binary categorical product implemented using more general
-- Poly combinators.
--
-- >--ℕ+1--[ ]--1×ℕ-->
--
-- ℕy^ℕ ⇒ y^ℕ × ℕy 
const-1+repeater : monomial ℕ ℕ ⇒ monomial (Fin 1) ℕ ×ₚ monomial ℕ (Fin 1) 
const-1+repeater = const-1 &&& repeater
-- const-1+repeater .map-base n = zero , n
-- const-1+repeater .map-fiber n (inj₁ n') = n'
-- const-1+repeater .map-fiber n (inj₂ zero) = n

run-const-1+repeater = process-moore' 0 (inj₁ 1 ∷ inj₂ zero ∷ inj₂ zero ∷ inj₁ 3 ∷ inj₂ zero ∷ []) const-1+repeater'
