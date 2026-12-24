module Poly.Monoidal.Interchange where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Map.Iso
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

duoidality : ∀{P1 P2 Q1 Q2 : Poly} → (P1 ◁ P2) ⊗ (Q1 ◁ Q2) ⇒ (P1 ⊗ Q1) ◁ (P2 ⊗ Q2)
duoidality .map-base ((p1 , p2) , q1 , q2) = (p1 , q1) , λ { (fst , snd) → p2 fst , q2 snd }
duoidality .map-fiber ((p1 , p2) , q1 , q2) ((i₁ , j₁) , i₂ , j₂) = (i₁ , i₂) , j₁ , j₂

indep : ∀ {P Q : Poly} → P ⊗ Q ⇒ P ◁ Q
indep {P} {Q} = (◁-unitor-r .bwd ⊗⇒ ◁-unitor-l .bwd) ⨟ₚ duoidality ⨟ₚ (⊗-unitor-r .fwd ◁⇒ ⊗-unitor-l .fwd)

⊗-Day-× : ∀{P1 P2 Q1 Q2 : Poly} → (P1 ◁ P2) ×ₚ (Q1 ◁ Q2) ⇒ (P1 ⊗ Q1) ◁ (P2 ×ₚ Q2)
⊗-Day-× .map-base ((p1-base , f) , q1-base , g) = (p1-base , q1-base) , (λ where (p1-fib , q1-fib) → (f p1-fib) , (g q1-fib))
⊗-Day-× .map-fiber ((p1-base , f) , q1-base , g) ((p1-fib , q1-fib) , inl p2-fib) = inl (p1-fib , p2-fib)
⊗-Day-× .map-fiber ((p1-base , f) , q1-base , g) ((p1-fib , q1-fib) , inr q2-fib) = inr (q1-fib , q2-fib)

×-Day-+ : ∀{P1 P2 Q1 Q2 : Poly} → (P1 ◁ P2) ×ₚ (Q1 ◁ Q2) ⇒ (P1 ×ₚ Q1) ◁ (P2 + Q2)
×-Day-+ .map-base ((p1-base , f) , q1-base , g) = (p1-base , q1-base) , λ where
  (inl p1-fib) → inl (f p1-fib)
  (inr q1-fib) → inr (g q1-fib)
×-Day-+ .map-fiber ((p1-base , f) , q1-base , g) (inl p1-fib , p2-fib) = inl (p1-fib , p2-fib)
×-Day-+ .map-fiber ((p1-base , f) , q1-base , g) (inr q1-fib , q2-fib) = inr (q1-fib , q2-fib)
