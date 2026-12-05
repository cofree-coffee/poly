module Poly.Example.Wiring.Fibonacci where

--------------------------------------------------------------------------------

open import Poly.Prelude
import Data.Nat.Base as Nat
open import Poly.Prelude.Fin
open import Data.List.Base using (List; _∷_; [])
open import Poly
open import Poly.Machine.Moore
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

-- | Receives a natural as input and outputs a natural.
-- 
-- ℕy^ℕ ⇒ ℕy^ℕ
--
-- monomial ℕ ℕ ⇒ monomial ℕ ℕ
delay : Moore Nat Nat Nat 
delay = mds id

-- | Receive two ℕ as input and sum them as output.
--
-- ℕy^ℕ ⇒ ℕy^(ℕ × ℕ)
-- monomial ℕ ℕ ⇒ monomial ℕ (ℕ × ℕ)
sum : Moore Nat (Nat × Nat) Nat  
sum = mds λ (x , y) → x Nat.+ y

-- | A wiring diagram describing the construction of a Fibbonaci sequence.
--
-- ℕy^(ℕ×ℕ) ⊗ ℕy^ℕ ⇒ ℕy¹
fib-wire : ∀{A : Type} → monomial A (A × A) ⊗ monomial A A ⇒ monomial A (Fin 1) 
fib-wire .map-base (A , B) = B
fib-wire .map-fiber (A , B) zero = (A , B) , A

-- TODO: Broken due to `no-eta-equality` on Poly
-- | The parallel composition of 'sum' and 'delay'
delay⊗⇒sum : monomial (Nat × Nat) (Nat × Nat) ⇒ monomial Nat (Nat × Nat) ⊗ monomial Nat Nat
delay⊗⇒sum = uncompute-tensor ⨟ₚ sum ⊗⇒ delay

fib-machine : Moore (Nat × Nat) (Fin 1) Nat
fib-machine = delay⊗⇒sum ⨟ₚ fib-wire

run-fib = process-moore' (1 , 1) (zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ []) fib-machine
