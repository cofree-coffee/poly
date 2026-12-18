module Poly.Example.Machine.Automaton where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Prelude.Fin
open import Data.List.Base using (List; _∷_; [])
open import Poly
open import Poly.Machine.Moore

--------------------------------------------------------------------------------

-- | Determinisitic Finite State Automata. The output 'Bool'
-- determines the accept states.
--
-- Syˢ ⇒ 2yᵃ
--
--  monomial fin fin ⇒ monomial Bool A
DFSA : Type → Type → Type
DFSA S A = Moore S A Bool

data Alphabet : Type where
  a₀ : Alphabet
  a₁ : Alphabet

-- | A 'DFSA' with 3 states.
--
-- 3y³ ⇒ 2yᵃ
--
-- monomial (Fin 3) (Fin 3) ⇒ monomial Bool Alphabet
3-state-dfsa : DFSA (Fin 3) Alphabet 
3-state-dfsa .map-base = λ where
  zero → false
  (suc zero) → true
  (suc (suc zero)) → false
3-state-dfsa .map-fiber = λ where
  zero a₀ → suc zero
  zero a₁ → suc (suc zero)
  (suc zero) a₀ → suc (suc zero)
  (suc zero) a₁ → suc zero
  (suc (suc zero)) a₀ → zero
  (suc (suc zero)) a₁ → zero

run-3-state-dfsa = process-moore zero (a₀ ∷ a₁ ∷ a₀ ∷ a₁ ∷ a₀ ∷ []) 3-state-dfsa
