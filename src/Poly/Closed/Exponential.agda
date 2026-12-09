module Poly.Closed.Exponential where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Functor
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Indexed
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

-- | Adjoint to the cartesian product _×ₚ_.
-- Denoted q^p in the book.
_~>_ : Poly → Poly → Poly
P ~> Q = Product (P .Base) λ p-base → Q ◁ (constant (P .Fiber p-base) + 𝕐)

-- | Adjoint to the parallel product _⊗_.
[_~>_] : Poly → Poly → Poly
[ P ~> Q ] = Product (P .Base) λ p-base → Q ◁ (constant (P .Fiber p-base) ×ₚ 𝕐)

-- | Closure of Day convolution.
exp : ∀ {a b c} (F : Type a → Type b) (G : Type a → Type c) → Type a → Type (lsuc a ⊔ b ⊔ c)
exp F G A = ∀ {B C} → (A → B → C) → F B → G C

-- | The closure of Day convolution on two polynomial functors maps into the
-- functor of the tensor hom.
⟦⟧-[~>]-to : ∀{P Q : Poly} {X : Type} → exp ⟦ P ⟧ ⟦ Q ⟧ X → ⟦ [ P ~> Q ] ⟧ X
⟦⟧-[~>]-to run .fst p-base = run _,_ (p-base , id) .fst , (λ q-fib → run _,_ (p-base , id) .snd q-fib .snd , tt )
⟦⟧-[~>]-to run .snd (p-base , q-fib , unit-dir) = run _,_ (p-base , id) .snd q-fib .fst

-- | The functor of the tensor hom maps back to the closure of Day convolution.
⟦⟧-[~>]-from : ∀{P Q : Poly} {X : Type} → ⟦ [ P ~> Q ] ⟧ X → exp ⟦ P ⟧ ⟦ Q ⟧ X
⟦⟧-[~>]-from (bases , fib) combine (p-base , p-fib→b) .fst = bases p-base .fst
⟦⟧-[~>]-from (bases , fib) combine (p-base , p-fib→b) .snd q-fib =
  combine
    (fib (p-base , (q-fib , inr tt)))
    (p-fib→b (bases p-base .snd q-fib .fst))

-- | The functor of the tensor hom is a retract of the closure of Day
-- convolution. The other round trip needs naturality in B and C, which 'exp'
-- does not state.
⟦⟧-[~>]-to-from
  : ∀{P Q : Poly} {X : Type} (x : ⟦ [ P ~> Q ] ⟧ X)
  → ⟦⟧-[~>]-to {P = P} {Q = Q} (⟦⟧-[~>]-from {P = P} {Q = Q} x) ≡ x
⟦⟧-[~>]-to-from (bases , fib) = Σ-pathp refl (funext (λ { (p-base , q-fib , inr tt) → refl }))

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
