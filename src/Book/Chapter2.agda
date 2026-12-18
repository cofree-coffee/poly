{-# OPTIONS --allow-unsolved-metas #-}
-- | Niu and Spivak, "Polynomial Functors: A Mathematical Theory of
-- Interaction", sources/poly-book.pdf.
--
-- Chapter 2. Polynomial functors.
module Book.Chapter2 where

--------------------------------------------------------------------------------

open import Data.Fin.Base using (fzero; fsuc; fzero≠fsuc)
open import Data.Nat.Base using (suc-inj; zero≠suc)
open import Data.Fin.Properties
open import Data.Sum.Base using (_⊎_; inr; inl)
open import Poly.Prelude
open import Poly.Prelude.Fin
open import Poly.Prelude.Fin.Properties
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Map.Iso.Properties
open import Poly.Monoidal.Indexed
open import Poly.Monoidal.Coproduct

--------------------------------------------------------------------------------
-- 2.1 Introducing polynomial functors

-- Definition 2.1 (Polynomial functor), page 25.
-- A functor that is isomorphic to a sum of representables.
Definition-2-1 : Type₁
Definition-2-1 = Poly

Definition-2-1-functor : Poly → (Type → Type)
Definition-2-1-functor = ⟦_⟧

Definition-2-1-predicate : (Type → Type) → Type₁
Definition-2-1-predicate F = Σ[ P ∈ Poly ] ((X : Type) → F X ≃ ⟦ P ⟧ X)

-- Remark 2.2, page 25.
-- An I-indexed sum of copies of y^A is I y^A.
Remark-2-2 : ∀ {I A : Type} → (Σₚ[ i ∈ I ] 𝕐^ A) ≅ₚ I y^ A
Remark-2-2 .fwd .map-base (i , tt) = i
Remark-2-2 .fwd .map-fiber (i , tt) A = A
Remark-2-2 .bwd .map-base i = i , tt
Remark-2-2 .bwd .map-fiber i A = A
Remark-2-2 .fwd-bwd = ⇒-path refl refl
Remark-2-2 .bwd-fwd = ⇒-path refl refl

-- Exercise 2.3, page 25.
-- Does q = y^8 + 4y have each of three summands?
Exercise-2-3-q : Poly
Exercise-2-3-q = 𝕐^ Fin 8 + Fin 4 y^ ⊤

-- 1.
Exercise-2-3-1-lemma : (p : Exercise-2-3-q .Base) → Fin 2 ≃ Exercise-2-3-q .Fiber p → ⊥
Exercise-2-3-1-lemma (inr _) e =
  let fin2≃⊤ = Fin-equiv e⁻¹ ∙e e
      fzero≡fsuc = Equiv.injective fin2≃⊤ {x = fzero} {y = fsuc fzero} refl
  in fzero≠fsuc fzero≡fsuc
Exercise-2-3-1-lemma (inl tt) e =
  let fin2≃fin8 = Fin-equiv e⁻¹ ∙e e ∙e Fin-equiv
  in zero≠suc (suc-inj (suc-inj (Fin-injective fin2≃fin8)))

Exercise-2-3-1 : ¬ (Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + 𝕐^ Fin 2)))
Exercise-2-3-1 (q' , prf) = Exercise-2-3-1-lemma q-base fin2-equiv
  where
    q-base = prf .bwd .map-base (inr tt)
    fiber-equiv = ≅ₚ→fiber-equiv prf q-base
    base-rinv = ≅ₚ→base-rinv prf (inr tt)
    fin2-equiv = subst (λ base → (q' + 𝕐^ Fin 2) .Fiber base ≃ Exercise-2-3-q .Fiber q-base) base-rinv fiber-equiv

-- 2.
Exercise-2-3-2 : Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + 𝕐))
Exercise-2-3-2 = {!!}

-- 3.
Exercise-2-3-3 : Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + Fin 4 y^ ⊤))
Exercise-2-3-3 = {!!}

-- Example 2.4, page 26.
-- The elements of p(X) for p = y^2 + 2y + 1 and a set of two.

-- Exercise 2.5, page 26.
-- Write out the elements of p(X) for five pairs of p and X.

-- 1.
Exercise-2-5-1 : ⟦ 𝕐^ Fin 3 ⟧ (Fin 2) ≃ Fin 8
Exercise-2-5-1 = {!!}

-- 2.
Exercise-2-5-2 : ⟦ Fin 3 y^ Fin 2 + 𝟙 ⟧ ⊤ ≃ Fin 4
Exercise-2-5-2 = {!!}

-- 3.
Exercise-2-5-3 : ⟦ 𝟘 ⟧ Nat ≃ ⊥
Exercise-2-5-3 = {!!}

-- 4.
Exercise-2-5-4 : ⟦ constant (Fin 4) ⟧ Nat ≃ Fin 4
Exercise-2-5-4 = {!!}

-- 5.
Exercise-2-5-5 : ⟦ 𝕐 ⟧ Nat ≃ Nat
Exercise-2-5-5 = {!!}

-- Proposition 2.6, page 27.
-- The index set of a polynomial p is p(1).
Proposition-2-6 : ∀ {P : Poly} → ⟦ P ⟧ ⊤ ≃ P .Base
Proposition-2-6 = {!!}

-- Definition 2.8 (Position and direction), page 27.
-- The names position and direction for the parts of p.
Definition-2-8-position : Poly → Type
Definition-2-8-position = Base

Definition-2-8-direction : (P : Poly) → P .Base → Type
Definition-2-8-direction = Fiber

-- Exercise 2.9, page 27.
-- How to interpret p(0).
Exercise-2-9 : ∀ {P : Poly} → ⟦ P ⟧ ⊥ ≃ (Σ[ i ∈ P .Base ] (P .Fiber i ≃ ⊥))
Exercise-2-9 = {!!}

-- Proposition 2.10, page 27.
-- How a polynomial acts on a function.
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

-- Example 2.11, page 28.
-- The function p(f) for p = y^2 + 2y + 1 and one f.

-- Exercise 2.12, page 28.
-- Choose f from 1 to 2 and write out p(f) for p = y^2 + y.
Exercise-2-12-p : Poly
Exercise-2-12-p = 𝕐^ Fin 2 + 𝕐

Exercise-2-12-f : Fin 1 → Fin 2
Exercise-2-12-f = {!!}

Exercise-2-12 : ⟦ Exercise-2-12-p ⟧ (Fin 1) → ⟦ Exercise-2-12-p ⟧ (Fin 2)
Exercise-2-12 = {!!}

--------------------------------------------------------------------------------
-- 2.2 Special classes of polynomial functors

-- Exercise 2.13, page 28.
-- When is p representable, and when is p constant?

-- 1.
Exercise-2-13-representable : Poly → Type
Exercise-2-13-representable = {!!}

-- 2.
Exercise-2-13-constant : Poly → Type
Exercise-2-13-constant = {!!}

-- Definition 2.14 (Linear, affine), page 29.
-- The linear polynomials, and the affine ones in a footnote.
Definition-2-14 : Type → Poly
Definition-2-14 = {!!}

-- Definition 2.15 (Monomial), page 29.
-- The monomials.
Definition-2-15 : (I A : Type) → Poly
Definition-2-15 = monomial

-- Example 2.16, page 29.
-- How the special classes overlap, with examples outside them.
Example-2-16-constant : ∀ {I : Type} → constant I ≡ I y^ ⊥
Example-2-16-constant = refl

Example-2-16-representable : ∀ {A : Type} → 𝕐^ A ≡ ⊤ y^ A
Example-2-16-representable = refl

Example-2-16-𝟙 : 𝟙 ≡ 𝕐^ ⊥
Example-2-16-𝟙 = refl

Example-2-16-𝕐 : 𝕐 ≡ 𝕐^ ⊤
Example-2-16-𝕐 = refl

-- Exercise 2.17, page 29.
-- When is p linear, and when is p a monomial?

-- 1.
Exercise-2-17-linear : Poly → Type
Exercise-2-17-linear = {!!}

-- 2.
Exercise-2-17-monomial : Poly → Type₁
Exercise-2-17-monomial = {!!}

--------------------------------------------------------------------------------
-- 2.3 Interpreting positions and directions

-- Example 2.18 (Directions as menu options), page 30.
-- A representable as a menu of options.

-- Example 2.19 (Modeling with a polynomial), page 30.
-- A coin jar with an open and a closed position.

-- Exercise 2.20, page 31.
-- Give a real scenario with more than one position.

--------------------------------------------------------------------------------
-- 2.4 Corolla forests

-- Definition 2.21 (Rooted tree), page 31.
-- Rooted tree, with its root, vertices, and leaves.

-- Definition 2.22 (Rooted path; height), page 31.
-- A path from the root, and the height of a vertex.

-- Definition 2.23 (Corolla), page 32.
-- A rooted tree where each vertex but the root is a leaf.

-- Example 2.24, page 32.
-- The corollas of some representables.

-- Example 2.25, page 32.
-- The corolla of y^0 has no leaves.

-- Definition 2.26 (Corolla forest), page 32.
-- A disjoint union of corollas.

-- Example 2.27, page 32.
-- The corolla forest of y^2 + 2y + 1, with labels on the roots.

-- Exercise 2.29, page 33.
-- Draw 2y^3 + 2y + 1 as a forest and count its parts.

-- 1.

-- 2.

-- 3.

-- 4.

-- 5.

-- Exercise 2.30, page 33.
-- Choose the corolla forest that you like best.

-- Example 2.31, page 34.
-- The elements of p(X) as corollas with labels on the leaves.

--------------------------------------------------------------------------------
-- 2.5 Polyboxes

-- Example 2.32, page 35.
-- A polynomial over the real numbers, drawn as polyboxes.
