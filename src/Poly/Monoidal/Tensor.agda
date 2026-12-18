module Poly.Monoidal.Tensor where

--------------------------------------------------------------------------------

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Algebra.Monoid
open import Poly.Category.Bifunctor
open import Poly.Category.Monoidal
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

-- | A helper function to help Agda resolve equality with no-eta-expansion.
compute-tensor
  : ∀ {S T A B : Type}
  → S y^ T ⊗ A y^ B ⇒ (S × A) y^ (T × B)
map-base compute-tensor = id
map-fiber compute-tensor = (λ _ → id)

uncompute-tensor
  : ∀ {S T A B : Type}
  → (S × A) y^ (T × B) ⇒ S y^ T ⊗ A y^ B
map-base uncompute-tensor = id
map-fiber uncompute-tensor = (λ _ → id)

bifunctor-⊗ : Bifunctor (_⊗_)
bifunctor-⊗ .bimap p⇒q r⇒z .map-base (p-base , r-base) = p⇒q .map-base p-base , r⇒z .map-base r-base
bifunctor-⊗ .bimap p⇒q r⇒z .map-fiber (p-base , r-base) (q-fib , z-fib) = (p⇒q .map-fiber p-base q-fib) , (r⇒z .map-fiber r-base z-fib)
bifunctor-⊗ .identity = ⇒-path refl refl
bifunctor-⊗ .composition = ⇒-path refl refl

open Bifunctor bifunctor-⊗ public
  hiding (identity; composition)
  renaming (bimap to infixr 45 _⊗⇒_; first to ⊗-first; second to ⊗-second)

open Bifunctor bifunctor-⊗ public
  using ()
  renaming (bimap to ⊗-bimap)

-- -- | Functorial Action of _⊗_
-- infixr 45 _⊗⇒_
-- _⊗⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊗ R ⇒ Q ⊗ Z
-- (p⇒q ⊗⇒ r⇒z) .map-base (p-base , r-base) = (map-base p⇒q p-base) , (map-base r⇒z r-base)
-- (p⇒q ⊗⇒ r⇒z) .map-fiber (p-base , r-base) (q-fib , z-fib) = (map-fiber p⇒q p-base q-fib) , (map-fiber r⇒z r-base z-fib)

⊗-swap : ∀{P Q : Poly} → P ⊗ Q ⇒ Q ⊗ P
⊗-swap .map-base (p-base , q-base) = q-base , p-base
⊗-swap .map-fiber base (q-fib , p-fib) = p-fib , q-fib

-- ⊗-first : ∀{P Q R : Poly} → P ⇒ R → P ⊗ Q ⇒ R ⊗ Q
-- ⊗-first f = f ⊗⇒ idₚ

-- ⊗-second : ∀{P Q R : Poly} → Q ⇒ R → P ⊗ Q ⇒ P ⊗ R
-- ⊗-second g = idₚ ⊗⇒ g

⊗-split-l : ∀{P : Poly} → P ⇒ P ⊗ P
⊗-split-l .map-base p-base =  p-base , p-base
⊗-split-l .map-fiber p-base (f , g) = f

⊗-split-r : ∀{P : Poly} → P ⇒ P ⊗ P
⊗-split-r .map-base p-base =  p-base , p-base
⊗-split-r .map-fiber p-base (f , g) = g

⊗-unit-l : ∀{P : Poly} →  𝕐 ⊗ P ≅ₚ P
⊗-unit-l .fwd .map-base (tt , p-base) = p-base
⊗-unit-l .fwd .map-fiber (tt , p-base) p-fib = tt , p-fib
⊗-unit-l .bwd .map-base p-base = tt , p-base
⊗-unit-l .bwd .map-fiber p-base (tt , p-fib) = p-fib
⊗-unit-l .fwd-bwd = ⇒-path refl refl
⊗-unit-l .bwd-fwd = ⇒-path refl refl

⊗-unit-r : ∀{P : Poly} → P ⊗ 𝕐 ≅ₚ P
fwd ⊗-unit-r = ⊗-swap ⨟ₚ ⊗-unit-l .fwd
bwd ⊗-unit-r = ⊗-unit-l .bwd ⨟ₚ ⊗-swap
fwd-bwd ⊗-unit-r = ⇒-path refl refl
bwd-fwd ⊗-unit-r = ⇒-path refl refl

⊗-assoc : ∀{P Q R : Poly} →  (P ⊗ (Q ⊗ R)) ≅ₚ ((P ⊗ Q) ⊗ R)
⊗-assoc .fwd .map-base (p-base , q-base , r-base) = (p-base , q-base) , r-base
⊗-assoc .fwd .map-fiber (p-base , q-base , r-base) ((p-fib , q-fib) , r-fib) = p-fib , (q-fib , r-fib)
⊗-assoc .bwd .map-base ((p-base , q-base) , r-base) = (p-base , q-base , r-base)
⊗-assoc .bwd .map-fiber _ (p-fib , (q-fib , r-fib)) = ((p-fib , q-fib) , r-fib)
⊗-assoc .fwd-bwd = ⇒-path refl refl
⊗-assoc .bwd-fwd = ⇒-path refl refl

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

-- | The functor of a tensor is a retract of the Day convolution.
-- | The other round trip needs the coend quotient, which 'day' does not have.
⊗-⟦⟧-from-to
  : ∀{P Q : Poly} {X : Type} (x : ⟦ P ⊗ Q ⟧ X)
  → ⊗-⟦⟧-from {P = P} {Q = Q} (⊗-⟦⟧-to {P = P} {Q = Q} x) ≡ x
⊗-⟦⟧-from-to ((p-base , q-base) , f) = refl

monoidal-structure-⊗ : MonoidalStructure (_⊗_) 𝕐
monoidal-structure-⊗ .MonoidalStructure.bifunctor = bifunctor-⊗
monoidal-structure-⊗ .MonoidalStructure.unitor-l = ⊗-unit-l
monoidal-structure-⊗ .MonoidalStructure.unitor-r = ⊗-unit-r
monoidal-structure-⊗ .MonoidalStructure.associator = ⊗-assoc
monoidal-structure-⊗ .MonoidalStructure.unitor-l-natural f = ⇒-path refl refl
monoidal-structure-⊗ .MonoidalStructure.unitor-r-natural f = ⇒-path refl refl
monoidal-structure-⊗ .MonoidalStructure.associator-natural f g h = ⇒-path refl refl
monoidal-structure-⊗ .MonoidalStructure.triangle = ⇒-path refl refl
monoidal-structure-⊗ .MonoidalStructure.pentagon = ⇒-path refl refl
