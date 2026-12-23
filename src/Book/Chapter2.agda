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
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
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
-- y^8 + 3y + y
Exercise-2-3-2-q' : Poly
Exercise-2-3-2-q' = Fin 1 y^ Fin 8 + Fin 3 y^ ⊤

Exercise-2-3-2-fwd : Exercise-2-3-q ⇒ (Exercise-2-3-2-q' + 𝕐)
Exercise-2-3-2-fwd .map-base (inl tt) = inl (inl zero)
Exercise-2-3-2-fwd .map-base (inr zero) = inr tt
Exercise-2-3-2-fwd .map-base (inr (suc x)) = inl (inr x)
Exercise-2-3-2-fwd .map-fiber (inl tt) x = x
Exercise-2-3-2-fwd .map-fiber (inr x) y = tt

Exercise-2-3-2-bwd : (Exercise-2-3-2-q' + 𝕐) ⇒ Exercise-2-3-q
Exercise-2-3-2-bwd .map-base (inl (inl zero)) = inl tt
Exercise-2-3-2-bwd .map-base (inl (inr x)) = inr (suc x)
Exercise-2-3-2-bwd .map-base (inr tt) = inr zero
Exercise-2-3-2-bwd .map-fiber (inl (inl zero)) x = x
Exercise-2-3-2-bwd .map-fiber (inl (inr x)) _ = tt
Exercise-2-3-2-bwd .map-fiber (inr tt) tt = tt

Exercise-2-3-2 : Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + 𝕐))
Exercise-2-3-2 .fst = Exercise-2-3-2-q'
Exercise-2-3-2 .snd .fwd = Exercise-2-3-2-fwd
Exercise-2-3-2 .snd .bwd = Exercise-2-3-2-bwd
Exercise-2-3-2 .snd .fwd-bwd = ⇒-path (funext λ { (inl tt) → refl ; (inr zero) → refl ; (inr (suc x)) → refl}) (funextP (λ { (inl tt) → refl ; (inr zero) → refl ; (inr (suc x)) → refl }))
Exercise-2-3-2 .snd .bwd-fwd = ⇒-path (funext (λ { (inl (inl zero)) → refl ; (inl (inr x)) → refl ; (inr x) → refl })) (funextP (λ { (inl (inl zero)) → refl ; (inl (inr x)) → refl ; (inr tt) → refl }))

-- 3.
-- y^8 + 4y ≅ y^8 + 4y

Exercise-2-3-3-q' : Poly
Exercise-2-3-3-q' = 𝕐^ Fin 8

Exercise-2-3-3-fwd : Exercise-2-3-q ⇒ (Exercise-2-3-3-q' + Fin 4 y^ ⊤)
Exercise-2-3-3-fwd .map-base (inl tt) = inl tt
Exercise-2-3-3-fwd .map-base (inr x) = inr x
Exercise-2-3-3-fwd .map-fiber (inl tt) x = x
Exercise-2-3-3-fwd .map-fiber (inr x₁) x = x

Exercise-2-3-3-bwd : (Exercise-2-3-3-q' + Fin 4 y^ ⊤) ⇒ Exercise-2-3-q
Exercise-2-3-3-bwd .map-base (inl tt) = inl tt
Exercise-2-3-3-bwd .map-base (inr x) = inr x
Exercise-2-3-3-bwd .map-fiber (inl _) x = x
Exercise-2-3-3-bwd .map-fiber (inr _) x = x

Exercise-2-3-3 : Σ[ q' ∈ Poly ] (Exercise-2-3-q ≅ₚ (q' + Fin 4 y^ ⊤))
Exercise-2-3-3 .fst = Exercise-2-3-3-q'
Exercise-2-3-3 .snd .fwd = Exercise-2-3-3-fwd
Exercise-2-3-3 .snd .bwd = Exercise-2-3-3-bwd
Exercise-2-3-3 .snd .fwd-bwd = ⇒-path (funext (λ { (inl x) → refl ; (inr x) → refl })) (funextP λ { (inl x) → refl ; (inr x) → refl })
Exercise-2-3-3 .snd .bwd-fwd = ⇒-path (funext (λ { (inl x) → refl ; (inr x) → refl })) (funextP λ { (inl x) → refl ; (inr x) → refl })

-- Example 2.4, page 26.
-- The elements of p(X) for p = y^2 + 2y + 1 and a set of two.
-- Answer: (1, a, a) ; (1, a, b) ; (1, b, a) ; (1, b, b) ; (2, a) ; (2, b) ; (3, a) ; (3, b) ; (4)

-- Exercise 2.5, page 26.
-- Write out the elements of p(X) for five pairs of p and X.

-- 1.
-- Answer: (4, 4, 4) ; (4, 4, 9) ; (4, 9, 4) ; (9, 4, 4) ; (9, 9, 9) ; (9, 4, 9) ; (9, 9, 4) ; (4, 9, 9)

-- 2.
-- Answer: A(a , a) B(a , a) C(a, a) D()

-- 3.
-- Answer: ⊥

-- 4.
-- Answer: A() B() C() D()

-- 5.
-- Answer: { n | n ∈ ℕ }

-- Proposition 2.6, page 27.
-- The index set of a polynomial p is p(1).
Proposition-2-6 : ∀ {P : Poly} → ⟦ P ⟧ ⊤ ≃ P .Base
Proposition-2-6 .fst (base , fib) = base
Proposition-2-6 .snd =
  is-iso→is-equiv
    (iso (λ base → base , λ _ → tt) (λ x → refl) λ x → refl)

-- Definition 2.8 (Position and direction), page 27.
-- The names position and direction for the parts of p.
Definition-2-8-position : Poly → Type
Definition-2-8-position = Base

Definition-2-8-direction : (P : Poly) → P .Base → Type
Definition-2-8-direction = Fiber

-- Exercise 2.9, page 27.
-- How to interpret p(0).
-- Answer: A B C D
--
-- We discard each position that has a direction and count the remainder.

-- Proposition 2.10, page 27.
-- How a polynomial acts on a function.
Proposition-2-10 : ∀ {P : Poly} {X Y : Type} → (X → Y) → ⟦ P ⟧ X → ⟦ P ⟧ Y
Proposition-2-10 {P = P} = mapₚ {P = P}

Proposition-2-10-id
  : ∀ {P : Poly} {X : Type} (x : ⟦ P ⟧ X)
  → mapₚ {P = P} id x ≡ x
Proposition-2-10-id x = refl

Proposition-2-10-∘
  : ∀ {P : Poly} {X Y Z : Type} (f : X → Y) (g : Y → Z) (x : ⟦ P ⟧ X)
  → mapₚ {P = P} (g ∘ f) x ≡ mapₚ {P = P} g (mapₚ {P = P} f x)
Proposition-2-10-∘ f g x = refl

-- Example 2.11, page 28.
-- The function p(f) for p = y^2 + 2y + 1 and one f.
Exercise-2-11-p : Poly
Exercise-2-11-p = Fin 1 y^ Fin 2 + Fin 2 y^ Fin 1 + Fin 1 y^ Fin 0

data XYZ : Type where
  X : XYZ
  Y : XYZ
  Z : XYZ

Exercise-2-11-f : Fin 3 → XYZ
Exercise-2-11-f zero = X
Exercise-2-11-f (suc zero) = Y
Exercise-2-11-f (suc (suc zero)) = Z

Exercise-2-11-proof
  : (a : Fin 3)
  → let fa = inr (inl zero) , (λ _ → a)
        fb = inr (inl zero) , (λ _ → Exercise-2-11-f a)
    in mapₚ {P = Exercise-2-11-p} Exercise-2-11-f fa ≡ fb
Exercise-2-11-proof a = refl

-- Exercise 2.12, page 28.
-- Choose f from 1 to 2 and write out p(f) for p = y^2 + y.
Exercise-2-12-p : Poly
Exercise-2-12-p = 𝕐^ Fin 2 + 𝕐

Exercise-2-12-f : Fin 1 → Fin 2
Exercise-2-12-f = suc

Exercise-2-12 : ⟦ Exercise-2-12-p ⟧ (Fin 1) → ⟦ Exercise-2-12-p ⟧ (Fin 2)
Exercise-2-12 = Proposition-2-10 {P = Exercise-2-12-p} Exercise-2-12-f

--------------------------------------------------------------------------------
-- 2.2 Special classes of polynomial functors

-- Exercise 2.13, page 28.
-- When is p representable, and when is p constant?

-- 1.
-- Answer: A polynomial is representable if it has only 1 position.

-- 2.
-- Answer: No position has a direction.

-- Definition 2.14 (Linear, affine), page 29.
-- The linear polynomials, and the affine ones in a footnote.
Definition-2-14-linear : Type → Poly
Definition-2-14-linear N = N y^ ⊤

Definition-2-14-affine : Type → Type → Poly
Definition-2-14-affine A B = A y^ ⊤ + B y^ ⊥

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
Exercise-2-17-linear : Poly → Type₁
Exercise-2-17-linear P = (P .Fiber) ≡ λ _ → ⊤

-- 2.
Exercise-2-17-monomial : Poly → Type₁
Exercise-2-17-monomial P = Σ[ A ∈ Type ] P .Fiber ≡ λ _ → A

--------------------------------------------------------------------------------
-- 2.3 Interpreting positions and directions

-- Example 2.18 (Directions as menu options), page 30.
-- A representable as a menu of options.

data Menu : Type where
  Chicken : Menu
  Beef : Menu
  Vegetarian : Menu

menuChoice : Poly
menuChoice = ⊤ y^ Menu

data EditorAction : Type where
  Cut : EditorAction
  Copy : EditorAction
  Paste : EditorAction

editorChoice : Poly
editorChoice = ⊤ y^ EditorAction

menu-to-editor : menuChoice ⇒ editorChoice
menu-to-editor .map-base tt = tt
menu-to-editor .map-fiber tt Cut = Chicken
menu-to-editor .map-fiber tt Copy = Beef
menu-to-editor .map-fiber tt Paste = Vegetarian

editor-to-menu : editorChoice ⇒ menuChoice
editor-to-menu .map-base tt = tt
editor-to-menu .map-fiber tt Chicken = Cut
editor-to-menu .map-fiber tt Beef = Copy
editor-to-menu .map-fiber tt Vegetarian = Paste

menu-is-editor-choice : menuChoice ≅ₚ editorChoice
menu-is-editor-choice .fwd = menu-to-editor
menu-is-editor-choice .bwd = editor-to-menu
menu-is-editor-choice .fwd-bwd = ⇒-path (funext λ x → refl) (funext (λ { tt → funext (λ { Chicken → refl ; Beef → refl ; Vegetarian → refl }) }))
menu-is-editor-choice .bwd-fwd = ⇒-path (funext λ x → refl) (funext (λ { tt → funext (λ { Cut → refl ; Copy → refl ; Paste → refl }) }))

-- Example 2.19 (Modeling with a polynomial), page 30.
-- A coin jar with an open and a closed position.
--
data Coin : Type where
  Penny : Coin
  Nickel : Coin
  Dime : Coin
  Quarter : Coin

coinJar : Poly
coinJar = Fin 1 y^ Coin + Fin 1 y^ Fin 0

y^4+1 : Poly
y^4+1 = Fin 1 y^ Fin 4 + Fin 1 y^ Fin 0

-- These are obviously isomorphic..


-- Exercise 2.20, page 31.
-- Give a real scenario with more than one position.

data DoorState : Type where
  Opened : DoorState
  Closed : DoorState
  Locked : DoorState

data OpenTheDoor : Type where
  OpenTheDoor' : OpenTheDoor

data CloseTheDoor : Type where
  CloseTheDoor' : CloseTheDoor

data LockTheDoor : Type where
  LockTheDoor' : LockTheDoor

data UnlockTheDoor : Type where
  UnlockTheDoor' : UnlockTheDoor

DoorF : Poly
DoorF .Base = DoorState
DoorF .Fiber Opened = CloseTheDoor
DoorF .Fiber Closed = OpenTheDoor ⊎ LockTheDoor
DoorF .Fiber Locked = UnlockTheDoor

Door : DoorState y^ DoorState ⇒ DoorF
Door .map-base Opened = Opened
Door .map-base Closed = Closed
Door .map-base Locked = Locked
Door .map-fiber Opened CloseTheDoor' = Closed
Door .map-fiber Closed (inl OpenTheDoor') = Opened
Door .map-fiber Closed (inr LockTheDoor') = Locked
Door .map-fiber Locked UnlockTheDoor' = Closed

--------------------------------------------------------------------------------
-- 2.4 Corolla forests

-- Definition 2.21 (Rooted tree), page 31.
-- Rooted tree, with its root, vertices, and leaves.
-- Answer: y^2 + 2y + 1 = \/ | | .

-- Definition 2.22 (Rooted path; height), page 31.
-- A path from the root, and the height of a vertex.
-- Answer: y^ 2 = \/

-- Definition 2.23 (Corolla), page 32.
-- A rooted tree where each vertex but the root is a leaf.
-- Answer: y^ 2 = \/

-- Example 2.24, page 32.
-- The corollas of some representables.
-- Answer: y^ 2 = \/

-- Example 2.25, page 32.
-- The corolla of y^0 has no leaves.
-- Answer: .

-- Definition 2.26 (Corolla forest), page 32.
-- A disjoint union of corollas.
-- Answer: y^2 + 2y + 1 = \/ | | .

-- Example 2.27, page 32.
-- The corolla forest of y^2 + 2y + 1, with labels on the roots.
-- Answer: y^2 + 2y + 1 = \/ | | .

-- Exercise 2.29, page 33.
-- Draw 2y^3 + 2y + 1 as a forest and count its parts.
-- 1.
-- Answer: \|/ \|/ | | .

-- 2.
-- Answer: 5 roots.

-- 3.
-- Answer: 5 positions (on for each root)

-- 4.
-- Answer: 3,3,1,1,0

-- 5.
-- Answer: 3,3,1,1,0

-- Exercise 2.30, page 33.
-- Choose the corolla forest that you like best.
-- Answer: ℕy^ℕ

-- Example 2.31, page 34.
-- The elements of p(X) as corollas with labels on the leaves.
-- Answer:  a  a a  b  b  a  b  b  b a a b
--           \/   \/    \/    \/   | | | | .
--           1    1     1     1    2 3 2 3 4
--------------------------------------------------------------------------------
-- 2.5 Polyboxes

-- Example 2.32, page 35.
-- A polynomial over the real numbers, drawn as polyboxes.
-- Skip.
