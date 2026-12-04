module Poly.Example.Machine.Factorial where

--------------------------------------------------------------------------------

open import Data.List using (_∷_; []; replicate)
open import Data.Nat using (ℕ; suc; _*_)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Function using (id)
open import Poly
open import Poly.Machine.Mealy
open import Poly.Machine.Moore
open import Poly.Machine.Pairing
open import Poly.Monoidal.Tensor
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

--------------------------------------------------------------------------------
-- Example

counter : Moore ℕ ⊤ ℕ -- monomial ℕ ℕ ⇒ monomial ℕ ⊤
counter .map-base = id
counter .map-fiber n tt = suc n

factorial : Mealy ℕ ℕ ⊤
map-base factorial (x , y) = tt
map-fiber factorial (x , y) tt = x * y

witnessed : ℕ y^ ℕ ⊗ ℕ y^ ℕ ⇒ (ℕ × ⊤) y^ ⊤
witnessed = witness id counter factorial

-- | Three ticks from @(1 , 1)@. The second part of the state is the
-- | factorial of the count.
_ : process-moore' (1 , 1) (replicate 3 tt) (uncompute-tensor ⨟ₚ witnessed)
  ≡ ((1 , tt) ∷ (2 , tt) ∷ (3 , tt) ∷ [] , (4 , 6))
_ = refl
