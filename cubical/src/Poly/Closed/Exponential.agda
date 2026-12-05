module Poly.Closed.Exponential where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Functor
open import Poly.Functor.Set
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Indexed
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Monoidal.Tensor

open _≃₁_

--------------------------------------------------------------------------------

-- | Adjoint to the cartesian product _×ₚ_.
-- Denoted q^p in the book.
_~>_ : Poly → Poly → Poly
P ~> Q = Product (P .Base) λ p-base → Q ◁ (constant (P .Fiber p-base) + 𝕐)

-- | Adjoint to the parallel product _⊗_.
[_~>_] : Poly → Poly → Poly
[ P ~> Q ] = Product (P .Base) λ p-base → Q ◁ (constant (P .Fiber p-base) ×ₚ 𝕐)

-- | Does the converse hold?
⟦⟧-~> : ∀{P Q : Poly} → exp ⟦ P ⟧ ⟦ Q ⟧ ↝ ⟦ P ~> Q ⟧
⟦⟧-~> f =
  (λ p-base → fst (f (λ x _ → x) (p-base , λ _ → lift tt)) , λ q-fib → inr tt) ,
  λ (p-base , q-fib , tt) → snd (f (λ x _ → x) (p-base , λ x → lift tt)) q-fib

-- | Adjunction _×ₚ Q ⊣ Q ~>_
curry-×ₚ : ∀{P Q R : Poly} → P ×ₚ Q ⇒ R → P ⇒ (Q ~> R)
curry-×ₚ P×Q⇒R .map-base p-base q-base = P×Q⇒R .map-base (p-base , q-base) , λ r-fib →
  case P×Q⇒R .map-fiber (p-base , q-base) r-fib of λ where
    (inl p-fib) → inr tt
    (inr q-fib) → inl q-fib
curry-×ₚ P×Q⇒R .map-fiber p-base (q-base , r-fib , f) with P×Q⇒R .map-fiber (p-base , q-base) r-fib
... | inl p-fib = p-fib
... | inr _ = absurd f

uncurry-×ₚ : ∀{P Q R : Poly} → P ⇒ (Q ~> R) → P ×ₚ Q ⇒ R
uncurry-×ₚ P⇒Q~>R .map-base (p-base , q-base) = fst (P⇒Q~>R .map-base p-base q-base)
uncurry-×ₚ {P} {Q} P⇒Q~>R .map-fiber (p-base , q-base) r-fib =
  go (snd (P⇒Q~>R .map-base p-base q-base) r-fib) (λ x → P⇒Q~>R .map-fiber p-base (q-base , r-fib , x))
  where
    go : (s : Q .Fiber q-base ⊎ ⊤)
       → ((constant (Q .Fiber q-base) + 𝕐) .Fiber s → P .Fiber p-base)
       → P .Fiber p-base ⊎ Q .Fiber q-base
    go (inl q-fib) _ = inr q-fib
    go (inr tt) f = inl (f tt)

apply-×ₚ : ∀{P Q : Poly} → (P ~> Q) ×ₚ P ⇒ Q
apply-×ₚ = uncurry-×ₚ idₚ

curry-⊗ : ∀{P Q R : Poly} → P ⊗ Q ⇒ R → P ⇒ [ Q ~> R ]
curry-⊗ P⊗Q⇒R .map-base p-base q-base = P⊗Q⇒R .map-base (p-base , q-base) , λ r-fib →
  snd (P⊗Q⇒R .map-fiber (p-base , q-base) r-fib) , tt
curry-⊗ P⊗Q⇒R .map-fiber p-base (q-base , r-fib , inr tt) =
  fst (P⊗Q⇒R .map-fiber (p-base , q-base) r-fib)

uncurry-⊗ : ∀{P Q R : Poly} → P ⇒ [ Q ~> R ] → P ⊗ Q ⇒ R
uncurry-⊗ P⇒[Q~>R] .map-base (p-base , q-base) = fst (P⇒[Q~>R] .map-base p-base q-base)
uncurry-⊗ P⇒[Q~>R] .map-fiber (p-base , q-base) r-fib =
  P⇒[Q~>R] .map-fiber p-base (q-base , r-fib , inr tt) , fst (snd (P⇒[Q~>R] .map-base p-base q-base) r-fib)

apply-⊗ : ∀{P Q : Poly} → [ P ~> Q ] ⊗ P ⇒ Q
apply-⊗ = uncurry-⊗ idₚ
