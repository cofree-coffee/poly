module Poly.Monoidal.Tensor.Base where

--------------------------------------------------------------------------------

open import Algebra.Monoid using (Monoid-on)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Prelude

--------------------------------------------------------------------------------

-- | P ⊗ Q
-- Also called the Parallel Product of two Polynomials
--
-- P ⊗ Q ≔ ∑[ i ∈ P .Base × Q .Base ] y^(aᵢ × bⱼ)
infixr 25 _⊗_
_⊗_ : Poly → Poly → Poly
(P ⊗ Q) .Base  = Base P × Base Q
(P ⊗ Q) .Fiber (p-base , q-base) = Fiber P p-base × Fiber Q q-base

--------------------------------------------------------------------------------
-- Functorial action

infixr 45 _⊗⇒_
_⊗⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊗ R ⇒ Q ⊗ Z
(p⇒q ⊗⇒ r⇒z) .map-base (p-base , r-base) = p⇒q .map-base p-base , r⇒z .map-base r-base
(p⇒q ⊗⇒ r⇒z) .map-fiber (p-base , r-base) (q-fib , z-fib) = (p⇒q .map-fiber p-base q-fib) , (r⇒z .map-fiber r-base z-fib)

⊗-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊗ R ⇒ Q ⊗ Z
⊗-bimap = _⊗⇒_

⊗-first : ∀{P Q R : Poly} → P ⇒ R → P ⊗ Q ⇒ R ⊗ Q
⊗-first f = f ⊗⇒ idₚ

⊗-second : ∀{P Q R : Poly} → Q ⇒ R → P ⊗ Q ⇒ P ⊗ R
⊗-second g = idₚ ⊗⇒ g

--------------------------------------------------------------------------------
-- Symmetry

⊗-swap : ∀{P Q : Poly} → P ⊗ Q ⇒ Q ⊗ P
⊗-swap .map-base (p-base , q-base) = q-base , p-base
⊗-swap .map-fiber base (q-fib , p-fib) = p-fib , q-fib

--------------------------------------------------------------------------------
-- Unitors and associator

⊗-unitor-l : ∀{P : Poly} → 𝕐 ⊗ P ≅ₚ P
⊗-unitor-l .fwd .map-base (tt , p-base) = p-base
⊗-unitor-l .fwd .map-fiber (tt , p-base) p-fib = tt , p-fib
⊗-unitor-l .bwd .map-base p-base = tt , p-base
⊗-unitor-l .bwd .map-fiber p-base (tt , p-fib) = p-fib
⊗-unitor-l .fwd-bwd = ⇒-path refl refl
⊗-unitor-l .bwd-fwd = ⇒-path refl refl

⊗-unitor-r : ∀{P : Poly} → P ⊗ 𝕐 ≅ₚ P
⊗-unitor-r .fwd = ⊗-swap ⨟ₚ ⊗-unitor-l .fwd
⊗-unitor-r .bwd = ⊗-unitor-l .bwd ⨟ₚ ⊗-swap
⊗-unitor-r .fwd-bwd = ⇒-path refl refl
⊗-unitor-r .bwd-fwd = ⇒-path refl refl

⊗-assoc : ∀{P Q R : Poly} → P ⊗ (Q ⊗ R) ≅ₚ (P ⊗ Q) ⊗ R
⊗-assoc .fwd .map-base (p-base , q-base , r-base) = (p-base , q-base) , r-base
⊗-assoc .fwd .map-fiber (p-base , q-base , r-base) ((p-fib , q-fib) , r-fib) = p-fib , (q-fib , r-fib)
⊗-assoc .bwd .map-base ((p-base , q-base) , r-base) = (p-base , q-base , r-base)
⊗-assoc .bwd .map-fiber _ (p-fib , (q-fib , r-fib)) = ((p-fib , q-fib) , r-fib)
⊗-assoc .fwd-bwd = ⇒-path refl refl
⊗-assoc .bwd-fwd = ⇒-path refl refl

--------------------------------------------------------------------------------
-- Diagonals

⊗-split-l : ∀{P : Poly} → P ⇒ P ⊗ P
⊗-split-l .map-base p-base =  p-base , p-base
⊗-split-l .map-fiber p-base (f , g) = f

⊗-split-r : ∀{P : Poly} → P ⇒ P ⊗ P
⊗-split-r .map-base p-base =  p-base , p-base
⊗-split-r .map-fiber p-base (f , g) = g

--------------------------------------------------------------------------------
-- Comonoid structure

⊗-counit : ∀{P : Poly} → ((p : P .Base) → Monoid-on (P .Fiber p)) → P  ⇒ 𝕐
⊗-counit M .map-base a = tt
⊗-counit M .map-fiber a tt = identity
  where open Monoid-on (M a)

⊗-comultiply : ∀{P : Poly} → ((p : P .Base) → Monoid-on (P .Fiber p)) → P ⇒ P ⊗ P
⊗-comultiply M .map-base a = a , a
⊗-comultiply M .map-fiber a (m , n) = m ⋆ n
  where open Monoid-on (M a)

--------------------------------------------------------------------------------
-- Monomials

-- | A helper function to help Agda resolve equality with no-eta-expansion.
compute-tensor
  : ∀ {S T A B : Type}
  → S y^ T ⊗ A y^ B ⇒ (S × A) y^ (T × B)
compute-tensor .map-base = id
compute-tensor .map-fiber = (λ _ → id)

uncompute-tensor
  : ∀ {S T A B : Type}
  → (S × A) y^ (T × B) ⇒ S y^ T ⊗ A y^ B
uncompute-tensor .map-base = id
uncompute-tensor .map-fiber = (λ _ → id)

--------------------------------------------------------------------------------
-- Day convolution

-- | Day convolution.
day : ∀ {a b c} (F : Type a → Type b) (G : Type a → Type c) → Type a → Type (lsuc a ⊔ b ⊔ c)
day {a = a} F G A = Σ[ B ∈ Type a ] Σ[ C ∈ Type a ] (B → C → A) × F B × G C

-- | The functor of a tensor of polynomials maps into the Day convolution of their functors.
⊗-⟦⟧-to : ∀{P Q : Poly} {X : Type} → ⟦ P ⊗ Q ⟧ X → day ⟦ P ⟧ ⟦ Q ⟧ X
⊗-⟦⟧-to {P = P} {Q = Q} ((p-base , q-base) , fib) =
    P .Fiber p-base
  , ( Q .Fiber q-base)
  , (λ p-fib q-fib → fib ((p-fib , q-fib)))
  , (p-base , id)
  , q-base , id

-- | The Day convolution of two polynomial functors maps back to the functor of the tensor.
⊗-⟦⟧-from : ∀{P Q : Poly} {X : Type} → day ⟦ P ⟧ ⟦ Q ⟧ X → ⟦ P ⊗ Q ⟧ X
⊗-⟦⟧-from (X , Y , f , (p-base , g) , q-base , h) =
    (p-base , q-base)
  , (λ x → f (g (x .fst)) (h ( x .snd)))
