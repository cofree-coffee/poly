module Poly.Example.Machine.Turing where

--------------------------------------------------------------------------------

open import Data.Bool using (true; false)
open import Data.Fin using (Fin; zero)
open import Data.Integer using (ℤ)
import Data.Integer as ℤ
open import Data.List using (List; _∷_; [])
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Poly
open import Poly.Machine.Moore
open import Poly.Monoidal.Tensor
open import Relation.Nullary

--------------------------------------------------------------------------------
-- Turing Machines

data V : Set where
  zero : V
  one : V
  blank : V

data M : Set where
  Left : M
  Right : M

Tape : Set → Set
Tape S = monomial S S ⇒ monomial V (V × M) 

-- monomial S S ⇒ monomial (V ⊎ M) V 
Processor : Set → Set
Processor S = Moore S V (V ⊎ M) 

decide : ℤ → ℤ → (ℤ → V) → V → V
decide n c f v with n ℤ.≟ c
... | .true because ofʸ p = v
... | .false because ofⁿ ¬p = f n

-- | The Tape of a Turing machine has states (V^ℤ × ℤ), outputs V, and
-- inputs V x {L,R}, so as a Moore machine it is a lens:
-- 
--   (V^ℤ × ℤ)y^(V^ℤ × ℤ) ⇒ Vy^(V + {L,R})
--
--  monomial ((ℤ → V) × ℤ) ((ℤ → V) × ℤ) ⇒ monomial V (V ⊎ M)
tape : Moore ((ℤ → V) × ℤ) (V ⊎ M) V
tape .map-base (f , z) = f z
tape .map-fiber (f , c) (inj₂ Left) = f , (ℤ.pred c)
tape .map-fiber (f , c) (inj₂ Right) = f , (ℤ.suc c)
tape .map-fiber (f , c) (inj₁ in-v) = (λ n → decide n c f in-v) , c

-- monomial S S ⇒ monomial (V ⊎ M) V
processor
  : ∀ {S : Set}
  → (S → V ⊎ M)
  → (S → V → S)
  → Moore S V (V ⊎ M)
processor nextCommand updateState .map-base = nextCommand
processor nextCommand updateState .map-fiber = updateState

-- turing-wire : ∀{S : Set} → V y^ (V ⊎ M) ⊗ (V ⊎ M) y^ V ⇒ (Fin 1) y^ (Fin 1) 
turing-wire
  : ∀{S : Set}
  → V y^ (V ⊎ M) ⊗ (V ⊎ M) y^ V ⇒ (Fin 1) y^ (Fin 1) 
map-base turing-wire s = zero
map-fiber turing-wire (tape-output , inj₁ processor-output) zero = (inj₁ processor-output) , tape-output
map-fiber turing-wire (tape-output , inj₂ processr-output) zero = (inj₂ processr-output) , tape-output

tape⊗⇒processor
  : ∀ {S : Set}
  → (S → V ⊎ M)
  → (S → V → S)
  → ((ℤ → V) × ℤ) y^ ((ℤ → V) × ℤ) ⊗ S y^ S ⇒ V y^ (V ⊎ M) ⊗ (V ⊎ M) y^ V
tape⊗⇒processor nextCommand updateState =
  tape ⊗⇒ processor nextCommand updateState

turing-machine
  : ∀ {S : Set}
  → (S → V ⊎ M)
  → (S → V → S)
  → Moore ((((ℤ → V) × ℤ) × S)) (Fin 1) (Fin 1)
turing-machine {S} nextCommand updateState =
  uncompute-tensor ⨟ₚ tape⊗⇒processor nextCommand updateState ⨟ₚ turing-wire {S = S}

run-turing-machine : ∀{S : Set} → (S → V ⊎ M) → (S → V → S) → (s : S) → List (Fin 1) × ((((ℤ → V) × ℤ) × S))
run-turing-machine nextCommand updateState initialState =
  process-moore' (((λ _ → blank) , ℤ.+0) , initialState) (zero ∷ zero ∷ []) (turing-machine nextCommand updateState)

-- The 3-state busy beaver
data State : Set where
  a : State
  b : State
  c : State

-- nextCommand : State → V ⊎ M
-- nextCommand a = {!!}
-- nextCommand b = {!!}
-- nextCommand c = {!!}
-- nextCommand halt = {!!}
-- 
-- process : monomial State State ⇒ monomial (V ⊎ M) V
-- process = processor nextCommand {!!}
