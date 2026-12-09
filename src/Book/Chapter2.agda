{-# OPTIONS --allow-unsolved-metas #-}
-- | Niu and Spivak, "Polynomial Functors: A Mathematical Theory of
-- Interaction", sources/poly-book.pdf.
--
-- Chapter 2. Polynomial functors.
module Book.Chapter2 where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Prelude.Fin
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Indexed
open import Poly.Monoidal.Coproduct

--------------------------------------------------------------------------------
-- 2.1 Introducing polynomial functors

-- Definition 2.1 (Polynomial functor), page 25.
Definition-2-1 : Type₁
Definition-2-1 = Poly

Definition-2-1-functor : Poly → (Type → Type)
Definition-2-1-functor = ⟦_⟧

Definition-2-1-predicate : (Type → Type) → Type₁
Definition-2-1-predicate = {!!}

-- Remark 2.2, page 25.
Remark-2-2 : ∀ {I A : Type} → (Σₚ[ i ∈ I ] 𝕐^ A) ≅ₚ monomial I A
Remark-2-2 = {!!}

-- Exercise 2.3, page 25.
Exercise-2-3-q : Poly
Exercise-2-3-q = 𝕐^ Fin 8 + monomial (Fin 4) ⊤

Exercise-2-3-1 : ¬ (Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + 𝕐^ Fin 2)))
Exercise-2-3-1 = {!!}

Exercise-2-3-2 : Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + 𝕐))
Exercise-2-3-2 = {!!}

Exercise-2-3-3 : Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + monomial (Fin 4) ⊤))
Exercise-2-3-3 = {!!}

-- Exercise 2.5, page 26.
Exercise-2-5-1 : ⟦ 𝕐^ Fin 3 ⟧ (Fin 2) ≃ Fin 8
Exercise-2-5-1 = {!!}

Exercise-2-5-2 : ⟦ monomial (Fin 3) (Fin 2) + 𝟙 ⟧ ⊤ ≃ Fin 4
Exercise-2-5-2 = {!!}

Exercise-2-5-3 : ⟦ 𝟘 ⟧ Nat ≃ ⊥
Exercise-2-5-3 = {!!}

Exercise-2-5-4 : ⟦ constant (Fin 4) ⟧ Nat ≃ Fin 4
Exercise-2-5-4 = {!!}

Exercise-2-5-5 : ⟦ 𝕐 ⟧ Nat ≃ Nat
Exercise-2-5-5 = {!!}

-- Proposition 2.6, page 27.
Proposition-2-6 : ∀ {P : Poly} → ⟦ P ⟧ ⊤ ≃ P .Base
Proposition-2-6 = {!!}

-- Definition 2.8 (Position and direction), page 27.
Definition-2-8-position : Poly → Type
Definition-2-8-position = Base

Definition-2-8-direction : (P : Poly) → P .Base → Type
Definition-2-8-direction = Fiber

-- Exercise 2.9, page 27.
Exercise-2-9 : ∀ {P : Poly} → ⟦ P ⟧ ⊥ ≃ (Σ[ i ∈ P .Base ] (P .Fiber i ≃ ⊥))
Exercise-2-9 = {!!}

-- Proposition 2.10, page 27.
Proposition-2-10 : ∀ {P : Poly} {X Y : Type} → (X → Y) → ⟦ P ⟧ X → ⟦ P ⟧ Y
Proposition-2-10 {P = P} = mapₚ {P = P}

Proposition-2-10-id
  : ∀ {P : Poly} {X : Type} (x : ⟦ P ⟧ X)
  → mapₚ {P = P} id x ≡ x
Proposition-2-10-id = {!!}

Proposition-2-10-∘
  : ∀ {P : Poly} {X Y Z : Type} (f : X → Y) (g : Y → Z) (x : ⟦ P ⟧ X)
  → mapₚ {P = P} (g ∘ f) x ≡ mapₚ {P = P} g (mapₚ {P = P} f x)
Proposition-2-10-∘ = {!!}

-- Exercise 2.12, page 28.
Exercise-2-12-p : Poly
Exercise-2-12-p = 𝕐^ Fin 2 + 𝕐

Exercise-2-12-f : Fin 1 → Fin 2
Exercise-2-12-f = {!!}

Exercise-2-12 : ⟦ Exercise-2-12-p ⟧ (Fin 1) → ⟦ Exercise-2-12-p ⟧ (Fin 2)
Exercise-2-12 = {!!}

--------------------------------------------------------------------------------
-- 2.2 Special classes of polynomial functors

-- Exercise 2.13, page 28.
Exercise-2-13-representable : Poly → Type
Exercise-2-13-representable = {!!}

Exercise-2-13-constant : Poly → Type
Exercise-2-13-constant = {!!}

-- Definition 2.14 (Linear, affine), page 29.
Definition-2-14 : Type → Poly
Definition-2-14 = {!!}

-- Definition 2.15 (Monomial), page 29.
Definition-2-15 : (I A : Type) → Poly
Definition-2-15 = monomial

-- Example 2.16, page 29.
Example-2-16-constant : ∀ {I : Type} → constant I ≡ monomial I ⊥
Example-2-16-constant = refl

Example-2-16-representable : ∀ {A : Type} → 𝕐^ A ≡ monomial ⊤ A
Example-2-16-representable = refl

Example-2-16-𝟙 : 𝟙 ≡ 𝕐^ ⊥
Example-2-16-𝟙 = refl

Example-2-16-𝕐 : 𝕐 ≡ 𝕐^ ⊤
Example-2-16-𝕐 = refl

-- Exercise 2.17, page 29.
Exercise-2-17-linear : Poly → Type
Exercise-2-17-linear = {!!}

Exercise-2-17-monomial : Poly → Type₁
Exercise-2-17-monomial = {!!}
