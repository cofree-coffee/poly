module Poly.Example.Machine.Turing where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Dec.Base using (Dec; yes; no; _≡?_)
open import Data.Int.Base using (Int; pos; sucℤ; predℤ)
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly.Prelude.Fin
open import Data.List.Base using (List; _∷_; [])
open import Poly
open import Poly.Machine.Moore
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------
-- Turing Machines

data V : Type where
  zero : V
  one : V
  blank : V

data M : Type where
  Left : M
  Right : M

Tape : Type → Type
Tape S = monomial S S ⇒ monomial V (V × M) 

-- monomial S S ⇒ monomial (V ⊎ M) V 
Processor : Type → Type
Processor S = Moore S V (V ⊎ M) 

decide : Int → Int → (Int → V) → V → V
decide n c f v with n ≡? c
... | yes p = v
... | no ¬p = f n

-- | The Tape of a Turing machine has states (V^ℤ × ℤ), outputs V, and
-- inputs V x {L,R}, so as a Moore machine it is a lens:
-- 
--   (V^ℤ × ℤ)y^(V^ℤ × ℤ) ⇒ Vy^(V + {L,R})
--
--  monomial ((ℤ → V) × ℤ) ((ℤ → V) × ℤ) ⇒ monomial V (V ⊎ M)
tape : Moore ((Int → V) × Int) (V ⊎ M) V
tape .map-base (f , z) = f z
tape .map-fiber (f , c) (inr Left) = f , (predℤ c)
tape .map-fiber (f , c) (inr Right) = f , (sucℤ c)
tape .map-fiber (f , c) (inl in-v) = (λ n → decide n c f in-v) , c

-- monomial S S ⇒ monomial (V ⊎ M) V
processor
  : ∀ {S : Type}
  → (S → V ⊎ M)
  → (S → V → S)
  → Moore S V (V ⊎ M)
processor nextCommand updateState .map-base = nextCommand
processor nextCommand updateState .map-fiber = updateState

-- turing-wire : ∀{S : Set} → V y^ (V ⊎ M) ⊗ (V ⊎ M) y^ V ⇒ (Fin 1) y^ (Fin 1) 
turing-wire
  : ∀{S : Type}
  → V y^ (V ⊎ M) ⊗ (V ⊎ M) y^ V ⇒ (Fin 1) y^ (Fin 1) 
turing-wire .map-base s = zero
turing-wire .map-fiber (tape-output , inl processor-output) zero = (inl processor-output) , tape-output
turing-wire .map-fiber (tape-output , inr processr-output) zero = (inr processr-output) , tape-output

tape⊗⇒processor
  : ∀ {S : Type}
  → (S → V ⊎ M)
  → (S → V → S)
  → ((Int → V) × Int) y^ ((Int → V) × Int) ⊗ S y^ S ⇒ V y^ (V ⊎ M) ⊗ (V ⊎ M) y^ V
tape⊗⇒processor nextCommand updateState =
  tape ⊗⇒ processor nextCommand updateState

turing-machine
  : ∀ {S : Type}
  → (S → V ⊎ M)
  → (S → V → S)
  → Moore ((((Int → V) × Int) × S)) (Fin 1) (Fin 1)
turing-machine {S} nextCommand updateState =
  uncompute-tensor ⨟ₚ tape⊗⇒processor nextCommand updateState ⨟ₚ turing-wire {S = S}

run-turing-machine : ∀{S : Type} → (S → V ⊎ M) → (S → V → S) → (s : S) → List (Fin 1) × ((((Int → V) × Int) × S))
run-turing-machine nextCommand updateState initialState =
  process-moore' (((λ _ → blank) , pos 0) , initialState) (zero ∷ zero ∷ []) (turing-machine nextCommand updateState)

-- The 3-state busy beaver
data State : Type where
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
