module Poly.Monoidal.Interchange where

--------------------------------------------------------------------------------

open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Poly
open import Poly.Map.Iso
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

duoidality : ∀{P1 P2 Q1 Q2 : Poly} → (P1 ◁ P2) ⊗ (Q1 ◁ Q2) ⇒ (P1 ⊗ Q1) ◁ (P2 ⊗ Q2)
duoidality .map-base ((p1 , p2) , q1 , q2) = (p1 , q1) , λ { (fst , snd) → p2 fst , q2 snd }
duoidality .map-fiber ((p1 , p2) , q1 , q2) ((i1 , j1) , i2 , j2) = (i1 , i2) , j1 , j2

indep : ∀ {P Q : Poly} → P ⊗ Q ⇒ P ◁ Q
indep {P} {Q} = (◁-unit-r .fwd ⊗⇒ ◁-unit-l .fwd) ⨟ₚ duoidality ⨟ₚ (⊗-unit-r .fwd ◁⇒ ⊗-unit-l .fwd)

⊗-Day-× : ∀{P1 P2 Q1 Q2 : Poly} → (P1 ◁ P2) ×ₚ (Q1 ◁ Q2) ⇒ (P1 ⊗ Q1) ◁ (P2 ×ₚ Q2)
⊗-Day-× .map-base ((p1-base , f) , q1-base , g) = (p1-base , q1-base) , (λ where (p1-fib , q1-fib) → (f p1-fib) , (g q1-fib))
⊗-Day-× .map-fiber ((p1-base , f) , q1-base , g) ((p1-fib , q1-fib) , inj₁ p2-fib) = inj₁ (p1-fib , p2-fib)
⊗-Day-× .map-fiber ((p1-base , f) , q1-base , g) ((p1-fib , q1-fib) , inj₂ q2-fib) = inj₂ (q1-fib , q2-fib)

×-Day-+ : ∀{P1 P2 Q1 Q2 : Poly} → (P1 ◁ P2) ×ₚ (Q1 ◁ Q2) ⇒ (P1 ×ₚ Q1) ◁ (P2 + Q2)
×-Day-+ .map-base ((p1-base , f) , q1-base , g) = (p1-base , q1-base) , λ where
  (inj₁ p1-fib) → inj₁ (f p1-fib)
  (inj₂ q1-fib) → inj₂ (g q1-fib)
×-Day-+ .map-fiber ((p1-base , f) , q1-base , g) (inj₁ p1-fib , p2-fib) = inj₁ (p1-fib , p2-fib)
×-Day-+ .map-fiber ((p1-base , f) , q1-base , g) (inj₂ q1-fib , q2-fib) = inj₂ (q1-fib , q2-fib)
