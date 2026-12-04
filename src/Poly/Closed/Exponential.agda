module Poly.Closed.Exponential where

--------------------------------------------------------------------------------

open import Data.Empty using (⊥-elim)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (case_of_)
open import Level using (lift)
open import Poly
open import Poly.Functor
open import Poly.Functor.Set
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Indexed
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Monoidal.Tensor

open _≃_

--------------------------------------------------------------------------------

-- | Adjoint to the cartesian product _×ₚ_.
-- Denoted q^p in the book.
_~>_ : Poly → Poly → Poly
P ~> Q = Product (P .Base) λ p-base → Q ◁ (constant (P .Fiber p-base) + 𝕐)

-- | Adjoint to the parallel product _⊗_.
[_~>_] : Poly → Poly → Poly
[ P ~> Q ] = Product (P .Base) λ p-base → Q ◁ (constant (P .Fiber p-base) ×ₚ 𝕐)

-- | Does the converse hold?
⟦⟧-~> : ∀{P Q : Poly} → ∀{a b} → exp {a = a} {b = b} ⟦ P ⟧ ⟦ Q ⟧ ↝ ⟦ P ~> Q ⟧ 
⟦⟧-~> f =
  (λ p-base → proj₁ (f (λ x _ → x) (p-base , λ _ → lift tt)) , λ q-fib → inj₂ tt) ,
  λ (p-base , q-fib , tt) → proj₂ (f (λ x _ → x) (p-base , λ x → lift tt)) q-fib

-- | Adjunction _×ₚ Q ⊣ Q ~>_
curry-×ₚ : ∀{P Q R : Poly} → P ×ₚ Q ⇒ R → P ⇒ (Q ~> R)
curry-×ₚ P×Q⇒R .map-base p-base q-base = P×Q⇒R .map-base (p-base , q-base) , λ r-fib →
  case P×Q⇒R .map-fiber (p-base , q-base) r-fib of λ where
    (inj₁ p-fib) → inj₂ tt
    (inj₂ q-fib) → inj₁ q-fib
curry-×ₚ P×Q⇒R .map-fiber p-base (q-base , r-fib , f) with P×Q⇒R .map-fiber (p-base , q-base) r-fib
... | inj₁ p-fib = p-fib
... | inj₂ _ = ⊥-elim f

uncurry-×ₚ : ∀{P Q R : Poly} → P ⇒ (Q ~> R) → P ×ₚ Q ⇒ R
uncurry-×ₚ P⇒Q~>R .map-base (p-base , q-base) = proj₁ (P⇒Q~>R .map-base p-base q-base)
uncurry-×ₚ P⇒Q~>R .map-fiber (p-base , q-base) r-fib
    with proj₂ (P⇒Q~>R .map-base p-base q-base) r-fib | (λ x → P⇒Q~>R .map-fiber p-base (q-base , r-fib , x))
... | inj₁ q-fib | _ = inj₂ q-fib
... | inj₂ tt    | f = inj₁ (f tt)

apply-×ₚ : ∀{P Q : Poly} → (P ~> Q) ×ₚ P ⇒ Q
apply-×ₚ = uncurry-×ₚ idₚ

curry-⊗ : ∀{P Q R : Poly} → P ⊗ Q ⇒ R → P ⇒ [ Q ~> R ]
curry-⊗ P⊗Q⇒R .map-base p-base q-base = P⊗Q⇒R .map-base (p-base , q-base) , λ r-fib →
  proj₂ (P⊗Q⇒R .map-fiber (p-base , q-base) r-fib) , tt
curry-⊗ P⊗Q⇒R .map-fiber p-base (q-base , r-fib , inj₂ tt) =
  proj₁ (P⊗Q⇒R .map-fiber (p-base , q-base) r-fib)

uncurry-⊗ : ∀{P Q R : Poly} → P ⇒ [ Q ~> R ] → P ⊗ Q ⇒ R
uncurry-⊗ P⇒[Q~>R] .map-base (p-base , q-base) = proj₁ (P⇒[Q~>R] .map-base p-base q-base)
uncurry-⊗ P⇒[Q~>R] .map-fiber (p-base , q-base) r-fib =
  P⇒[Q~>R] .map-fiber p-base (q-base , r-fib , inj₂ tt) , proj₁ (proj₂ (P⇒[Q~>R] .map-base p-base q-base) r-fib)

apply-⊗ : ∀{P Q : Poly} → [ P ~> Q ] ⊗ P ⇒ Q
apply-⊗ = uncurry-⊗ idₚ
