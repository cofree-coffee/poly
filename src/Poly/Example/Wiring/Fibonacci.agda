{-# OPTIONS --type-in-type #-}
module Poly.Example.Wiring.Fibonacci where

--------------------------------------------------------------------------------

open import Data.Fin using (Fin; zero)
open import Data.List using (_∷_; [])
open import Data.Nat using (ℕ)
import Data.Nat as ℕ
open import Data.Product using (_×_; _,_)
open import Function using (id)
open import Poly
open import Poly.Machine.Moore
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

-- | Receives a natural as input and outputs a natural.
-- 
-- ℕy^ℕ ⇒ ℕy^ℕ
--
-- monomial ℕ ℕ ⇒ monomial ℕ ℕ
delay : Moore ℕ ℕ ℕ 
delay = mds id

-- | Receive two ℕ as input and sum them as output.
--
-- ℕy^ℕ ⇒ ℕy^(ℕ × ℕ)
-- monomial ℕ ℕ ⇒ monomial ℕ (ℕ × ℕ)
sum : Moore ℕ (ℕ × ℕ) ℕ  
sum = mds λ (x , y) → x ℕ.+ y

-- | A wiring diagram describing the construction of a Fibbonaci sequence.
--
-- ℕy^(ℕ×ℕ) ⊗ ℕy^ℕ ⇒ ℕy¹
fib-wire : ∀{A : Set} → monomial A (A × A) ⊗ monomial A A ⇒ monomial A (Fin 1) 
fib-wire .map-base (A , B) = B
fib-wire .map-fiber (A , B) zero = (A , B) , A

-- TODO: Broken due to `no-eta-equality` on Poly
-- | The parallel composition of 'sum' and 'delay'
delay⊗⇒sum : monomial (ℕ × ℕ) (ℕ × ℕ) ⇒ monomial ℕ (ℕ × ℕ) ⊗ monomial ℕ ℕ
delay⊗⇒sum = uncompute-tensor ⨟ₚ sum ⊗⇒ delay

fib-machine : Moore (ℕ × ℕ) (Fin 1) ℕ
fib-machine = delay⊗⇒sum ⨟ₚ fib-wire

run-fib = process-moore' (1 , 1) (zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ []) fib-machine
