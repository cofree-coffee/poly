{-# OPTIONS --allow-unsolved-metas #-}
-- | Niu and Spivak, "Polynomial Functors: A Mathematical Theory of
-- Interaction", sources/poly-book.pdf.
--
-- Chapter 1. Representable functors from the category of sets.
module Book.Chapter1 where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Prelude.Fin
open import Data.Sum.Base using (_⊎_)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Indexed
open import Poly.Monoidal.Product

--------------------------------------------------------------------------------
-- 1.1 Representable functors and the Yoneda lemma

-- Definition 1.1 (Representable functor), page 3.
Definition-1-1 : Type → Poly
Definition-1-1 = 𝕐^_

Definition-1-1-functor : ∀ {S X : Type} → ⟦ 𝕐^ S ⟧ X ≃ (S → X)
Definition-1-1-functor = ⟦⟧-𝕐^

-- Exercise 1.3, page 4.
Exercise-1-3-1 : ∀ {X : Type} → (⊤ → X) ≃ X
Exercise-1-3-1 .fst f = f tt
Exercise-1-3-1 .snd = is-iso→is-equiv (iso (λ x _ → x) (λ x → refl) λ x → refl)

is-zero : Fin 2 → Type
is-zero zero = ⊤
is-zero (suc _) = ⊥

Exercise-1-3-2 : ¬ (Σ[ S ∈ Type ] ((X : Type) → (S → X) ≃ Fin 2))
Exercise-1-3-2 (S , e) = subst is-zero p tt
  where
   p : Path (Fin 2) zero (suc zero)
   p = Equiv.injective (e ⊤ e⁻¹) refl

Exercise-1-3-3 : ∀ {X : Type} → (⊥ → X) ≃ ⊤
Exercise-1-3-3 .fst f = tt
Exercise-1-3-3 .snd = is-iso→is-equiv (iso (λ x → λ ()) (λ x → refl) λ x → funext λ ())

Exercise-1-3-4 : ¬ (Σ[ S ∈ Type ] ((X : Type) → (S → X) ≃ ⊥))
Exercise-1-3-4 (S , e) = e S .fst id

Exercise-1-3-5 : ∀ {X : Type} → ⟦ 𝕐^ Nat ⟧ X ≃ (Nat → X)
Exercise-1-3-5 = ⟦⟧-𝕐^

Exercise-1-3-6 : ¬ (Σ[ S ∈ Type ] ((X : Type) → (S → X) ≃ (X → Fin 2)))
Exercise-1-3-6 (S , e) = subst is-zero p tt
  where
   q : Path (⊤ → Fin 2) (λ _ → zero) (λ _ → suc zero)
   q = Equiv.injective (e ⊤ e⁻¹) refl

   p : Path (Fin 2) zero (suc zero)
   p = ap (λ f → f tt) q

-- Proposition 1.4, page 4.
Proposition-1-4 : ∀ {R S : Type} → (R → S) → 𝕐^ S ⇒ 𝕐^ R
Proposition-1-4 f .map-base tt = tt
Proposition-1-4 f .map-fiber tt r = f r

-- Exercise 1.5, page 4.
Exercise-1-5
  : ∀ {R S X Y : Type} (f : R → S) (h : X → Y) (x : ⟦ 𝕐^ S ⟧ X)
  → (Proposition-1-4 f ⟨$⟩ mapₚ {P = 𝕐^ S} h x) ≡ mapₚ {P = 𝕐^ R} h (Proposition-1-4 f ⟨$⟩ x)
Exercise-1-5 f h _ = refl

-- Exercise 1.7, page 5.
Exercise-1-7-component : ∀ {R S X : Type} → (R → S) → (S → X) → (R → X)
Exercise-1-7-component f g = (Proposition-1-4 f ⟨$⟩ (tt , g)) .snd

Exercise-1-7-1-f : Fin 5 → Fin 5
Exercise-1-7-1-f i = i

Exercise-1-7-1
  : ∀ {X : Type} (g : Fin 5 → X)
  → Path (Fin 5 → X) (Exercise-1-7-component Exercise-1-7-1-f g) g
Exercise-1-7-1 g = refl

Exercise-1-7-2-f : Fin 2 → Fin 1
Exercise-1-7-2-f _ = zero

Exercise-1-7-2
  : ∀ {X : Type} (g : Fin 1 → X)
  → Path (Fin 2 → X) (Exercise-1-7-component Exercise-1-7-2-f g) (λ _ → g zero)
Exercise-1-7-2 g = refl

Exercise-1-7-3-f : Fin 1 → Fin 2
Exercise-1-7-3-f _ = zero

Exercise-1-7-3
  : ∀ {X : Type} (g : Fin 2 → X)
  → Path (Fin 1 → X) (Exercise-1-7-component Exercise-1-7-3-f g) (λ _ → g zero)
Exercise-1-7-3 g = refl

Exercise-1-7-4-f : Fin 1 → Fin 2
Exercise-1-7-4-f _ = suc zero

Exercise-1-7-4
  : ∀ {X : Type} (g : Fin 2 → X)
  → Path (Fin 1 → X) (Exercise-1-7-component Exercise-1-7-4-f g) (λ _ → g (suc zero))
Exercise-1-7-4 g = refl

Exercise-1-7-5-f : Fin 0 → Fin 5
Exercise-1-7-5-f ()

Exercise-1-7-5
  : ∀ {X : Type} (g : Fin 5 → X) (h : Fin 0 → X)
  → Path (Fin 0 → X) (Exercise-1-7-component Exercise-1-7-5-f g) h
Exercise-1-7-5 g h = funext λ ()

Exercise-1-7-6-f : Nat → Nat
Exercise-1-7-6-f n = suc n

Exercise-1-7-6
  : ∀ {X : Type} (g : Nat → X)
  → Path (Nat → X) (Exercise-1-7-component Exercise-1-7-6-f g) (λ n → g (suc n))
Exercise-1-7-6 g = refl

-- Exercise 1.8, page 5.
Exercise-1-8-id : ∀ {S : Type} → Proposition-1-4 (λ (s : S) → s) ≡ idₚ
Exercise-1-8-id = ⇒-path refl refl

Exercise-1-8-∘
  : ∀ {R S T : Type} (f : R → S) (g : S → T)
  → Proposition-1-4 g ⨟ₚ Proposition-1-4 f ≡ Proposition-1-4 (g ∘ f)
Exercise-1-8-∘ f g = ⇒-path refl refl

-- Lemma 1.10 (Yoneda lemma), page 5.
Lemma-1-10 : ∀ {P : Poly} {S : Type} → ⟦ P ⟧ S ≃ (𝕐^ S ⇒ P)
Lemma-1-10 .fst a .map-base tt = a .fst
Lemma-1-10 .fst a .map-fiber tt dir = a .snd dir
Lemma-1-10 .snd =
  is-iso→is-equiv
    (iso
      (λ lens → lens .map-base tt , λ dir → lens .map-fiber tt dir)
      (λ x → ⇒-path refl refl)
      λ x → refl)

-- Exercise 1.12, page 5.
Exercise-1-12-1
  : ∀ {P : Poly} {S X Y : Type} (a : ⟦ P ⟧ S) (g : S → X) (h : X → Y)
  → mapₚ {P = P} h (mapₚ {P = P} g a) ≡ mapₚ {P = P} (h ∘ g) a
Exercise-1-12-1 a g h = refl

Exercise-1-12-2 : ∀ {P : Poly} {S : Type} → ⟦ P ⟧ S ≃ (𝕐^ S ⇒ P)
Exercise-1-12-2 {P = P} {S = S} = Lemma-1-10 {P = P} {S = S}

Exercise-1-12-3
  : ∀ {P Q : Poly} {S : Type} (φ : P ⇒ Q) (a : ⟦ P ⟧ S)
  → Lemma-1-10 {P = Q} {S = S} .fst (φ ⟨$⟩ a) ≡ Lemma-1-10 {P = P} {S = S} .fst a ⨟ₚ φ
Exercise-1-12-3 φ a = ⇒-path refl refl

Exercise-1-12-4
  : ∀ {P : Poly} {S T : Type} (f : S → T) (a : ⟦ P ⟧ S)
  → Lemma-1-10 {P = P} {S = T} .fst (mapₚ {P = P} f a) ≡ Proposition-1-4 f ⨟ₚ Lemma-1-10 {P = P} {S = S} .fst a
Exercise-1-12-4 f F = ⇒-path refl refl

Exercise-1-12-5 : ∀ {S T : Type} → (T → S) ≃ (𝕐^ S ⇒ 𝕐^ T)
Exercise-1-12-5 .fst f = Proposition-1-4 f
Exercise-1-12-5 .snd =
  is-iso→is-equiv
    (iso
      (λ lens → lens .map-fiber tt)
      (λ x → ⇒-path refl refl)
      λ x → refl)

--------------------------------------------------------------------------------
-- 1.2 Sums and products of sets

-- Definition 1.14 (Sum of sets), page 7.
Definition-1-14 : (I : Type) → (I → Type) → Type
Definition-1-14 I X = Σ[ i ∈ I ] X i

-- Definition 1.15 (Product of sets), page 7.
Definition-1-15 : (I : Type) → (I → Type) → Type
Definition-1-15 I X = (i : I) → X i

-- Exercise 1.17, page 8.
Exercise-1-17-1 : ∀ {I : Type} → I ≃ (Σ[ i ∈ I ] ⊤)
Exercise-1-17-1 .fst i = i , tt
Exercise-1-17-1 .snd =
  is-iso→is-equiv
    (iso
      (λ { (i , tt) → i })
      (λ x → refl)
      λ x → refl)

Exercise-1-17-2 : ∀ {I : Type} → ⊤ ≃ ((i : I) → ⊤)
Exercise-1-17-2 .fst tt i = tt
Exercise-1-17-2 .snd =
  is-iso→is-equiv
    (iso
      (λ { _ → tt })
      (λ x → refl)
      λ x → refl)

Exercise-1-17-3 : (X : ⊥ → Type) (i : ⊥) → X i ≡ ⊤
Exercise-1-17-3 X ()

Exercise-1-17-4 : (X : ⊥ → Type) → (Σ[ i ∈ ⊥ ] X i) ≃ ⊥
Exercise-1-17-4 X .fst ()
Exercise-1-17-4 X .snd =
  is-iso→is-equiv
    (iso
      (λ ())
      (λ ())
      λ ())

Exercise-1-17-5 : (X : ⊥ → Type) → ((i : ⊥) → X i) ≃ ⊤
Exercise-1-17-5 X .fst f = tt
Exercise-1-17-5 X .snd =
  is-iso→is-equiv
    (iso
      (λ x ())
      (λ x → refl)
      λ x → funext λ ())

-- Exercise 1.19, page 9.
Exercise-1-19-1
  : ∀ {I : Type} {X : I → Type} {Y : Type}
  → ((j : I) → X j → Y) ≃ ((Σ[ i ∈ I ] X i) → Y)
Exercise-1-19-1 .fst f (j , Xj) = f j Xj
Exercise-1-19-1 .snd =
  is-iso→is-equiv
    (iso
      (λ f j Xj → f (j , Xj))
      (λ x → refl)
      λ f → refl)

Exercise-1-19-2
  : ∀ {I : Type} {X : I → Type} {Y : Type}
  → ((j : I) → Y → X j) ≃ (Y → (i : I) → X i)
Exercise-1-19-2 .fst f y = λ i → f i y
Exercise-1-19-2 .snd =
  is-iso→is-equiv
    (iso
      (λ f j y → f y j)
      (λ f i y → f y)
      λ f i j y → f j y)

-- Exercise 1.21, page 9.
Exercise-1-21-1
  : ∀ {I : Type} {X Y : I → Type} (f : (i : I) → X i → Y i)
  → Path ((Σ[ i ∈ I ] X i) → (Σ[ i ∈ I ] Y i))
      (λ p → p .fst , f (p .fst) (p .snd))
      (Exercise-1-19-1 {X = X} .fst (λ j x → j , f j x))
Exercise-1-21-1 f = refl

Exercise-1-21-2
  : ∀ {I : Type} {X Y : I → Type} (f : (i : I) → X i → Y i)
  → Path (((i : I) → X i) → ((i : I) → Y i))
      (λ g i → f i (g i))
      (Exercise-1-19-2 {X = Y} .fst (λ j g → f j (g j)))
Exercise-1-21-2 f = refl

-- Exercise 1.22, page 10.
Exercise-1-22-1 : ∀ {I : Type} {X : I → Type} (p : Σ[ i ∈ I ] X i) → X (p .fst)
Exercise-1-22-1 (i , Xi) = Xi

Exercise-1-22-2
  : ∀ {I : Type} {X : I → Type}
  → ((i : I) → X i) ≃ (Σ[ s ∈ (I → Σ[ i ∈ I ] X i) ] Path (I → I) (λ i → s i .fst) (λ i → i))
Exercise-1-22-2 .fst f = (λ i → i , f i) , refl
Exercise-1-22-2 {X = X} .snd =
  is-iso→is-equiv
    (iso
      (λ { (piᵢ' , prf) i → subst  X (ap (λ f → f i) prf) (piᵢ' i .snd) })
      (λ x → {!!})
      λ f → funext λ x →  transport-refl (f x))

-- Example 1.24, page 11.
Example-1-24-I : Type
Example-1-24-I = Fin 2

Example-1-24-J : Example-1-24-I → Type
Example-1-24-J zero = Fin 1
Example-1-24-J (suc zero) = Fin 2

Example-1-24-K : (i : Example-1-24-I) → Example-1-24-J i → Type
Example-1-24-K zero zero = Fin 2
Example-1-24-K (suc zero) zero = Fin 1
Example-1-24-K (suc zero) (suc zero) = Fin 1

Example-1-24-X : (i : Example-1-24-I) (j : Example-1-24-J i) → Example-1-24-K i j → Type
Example-1-24-X i j k = Fin 2

-- Exercise 1.25, page 12.
Exercise-1-25-B : Type
Exercise-1-25-B =
  (i : Example-1-24-I) → Σ[ j ∈ Example-1-24-J i ] ((k : Example-1-24-K i j) → Example-1-24-X i j k)

-- X _ _ _ = Fin 2
-- K 0 0 = Fin 2
-- K 1 0 = Fin 1
-- K 1 1 = Fin 1
--
-- Therefore when i = 0, we have 2^2 implementations of Σ[ j ∈ Example-1-24-J i ] ((k : Example-1-24-K i j) → Example-1-24-X i j k) and when i = 1 we have (2^1 + 2^1)
-- Because that whole thing is behind a (i : I) -> _ we multiply the cardinality when i = 0 and i = 1: 2^2 * (2^1 + 2^1)  = 16.

Exercise-1-25-2 : Exercise-1-25-B ≃ Fin 16
Exercise-1-25-2 = {!!}

Exercise-1-25-3A : Exercise-1-25-B
Exercise-1-25-3A zero = zero , λ { zero → zero ; (suc zero) → zero }
Exercise-1-25-3A (suc zero) = zero , λ { zero → zero }

Exercise-1-25-3B : Exercise-1-25-B
Exercise-1-25-3B zero = zero , λ { zero → suc zero ; (suc zero) → suc zero }
Exercise-1-25-3B (suc zero) = zero , λ { zero → suc zero }

Exercise-1-25-3C : Exercise-1-25-B
Exercise-1-25-3C zero = zero , λ { zero → suc zero ; (suc zero) → suc zero }
Exercise-1-25-3C (suc zero) = suc zero , λ { zero → zero }

--------------------------------------------------------------------------------
-- 1.3 Expanding products of sums

-- Proposition 1.27, page 12.
Proposition-1-27
  : ∀ {I : Type} {J : I → Type} {X : (i : I) → J i → Type}
  → ((i : I) → Σ[ j ∈ J i ] X i j) ≃ (Σ[ j ∈ ((i : I) → J i) ] ((i : I) → X i (j i)))
Proposition-1-27 = Σ-Π-distrib

-- Corollary 1.29, page 13.
Corollary-1-29
  : ∀ {I J : Type} {X : I → J → Type}
  → ((i : I) → Σ[ j ∈ J ] X i j) ≃ (Σ[ j ∈ (I → J) ] ((i : I) → X i (j i)))
Corollary-1-29 = Proposition-1-27

-- Exercise 1.35, page 14.
Exercise-1-35 : ∀ {X Y Z : Type} → (X × (Y ⊎ Z)) ≃ ((X × Y) ⊎ (X × Z))
Exercise-1-35 .Σ.fst (x , _⊎_.inl y) = _⊎_.inl (x , y)
Exercise-1-35 .Σ.fst (x , _⊎_.inr z) = _⊎_.inr (x , z)
Exercise-1-35 .snd =
  is-iso→is-equiv
    (iso
      (λ { (_⊎_.inl (x , y)) → x , (_⊎_.inl y) ; (_⊎_.inr (x , z)) → x , (_⊎_.inr z) })
      (λ { (_⊎_.inl x) → refl ; (_⊎_.inr x) → refl })
      (λ { (x , _⊎_.inl y) → refl ; (x , _⊎_.inr z) → refl }))

-- Exercise 1.36, page 14.
module _
  {I : Type} {J : I → Type} {K : (i : I) → J i → Type}
  {X : (i : I) (j : J i) → K i j → Type}
  where

  Exercise-1-36-1
    : (Σ[ i ∈ I ] ((j : J i) → Σ[ k ∈ K i j ] X i j k))
    ≃ (Σ[ i ∈ I ] Σ[ k ∈ ((j : J i) → K i j) ] ((j : J i) → X i j (k j)))
  Exercise-1-36-1 .fst (i , f) = i , (λ j → f j .fst) , (λ j → f j .snd)
  Exercise-1-36-1 .snd =
    is-iso→is-equiv
      (iso
        (λ { (i , f₁ , f₂) → i , (λ j → (f₁ j) , (f₂ j)) })
        (λ { (i , f) → refl })
        λ { (i , f) → refl })

  Exercise-1-36-2
    : ((i : I) → Σ[ j ∈ J i ] ((k : K i j) → X i j k))
    ≃ (Σ[ j ∈ ((i : I) → J i) ] ((i : I) (k : K i (j i)) → X i (j i) k))
  Exercise-1-36-2 .fst f = (λ i → f i .fst) , (λ i k → f i .snd k)
  Exercise-1-36-2 .snd =
    is-iso→is-equiv
      (iso
        (λ { (f₁ , f₂) i → f₁ i  , f₂ i  })
        (λ f → refl)
        λ f → refl)

  Exercise-1-36-3
    : ((i : I) (j : J i) → Σ[ k ∈ K i j ] X i j k)
    ≃ (Σ[ k ∈ ((i : I) (j : J i) → K i j) ] ((i : I) (j : J i) → X i j (k i j)))
  Exercise-1-36-3 .fst f = (λ i j → f i j .fst) , λ i j → f i j .snd
  Exercise-1-36-3 .snd =
    is-iso→is-equiv
      (iso
        (λ { (f₁ , f₂) i j → (f₁ i j) , (f₂ i j) })
        (λ f → refl)
        λ f → refl)

--------------------------------------------------------------------------------
-- 1.4 Sums and products of functors Set → Set

-- Corollary 1.38 (Sums and products of functors Set → Set), page 16.
Corollary-1-38-sum : (F G : Type → Type) → Type → Type
Corollary-1-38-sum F G X = F X ⊎ G X

Corollary-1-38-product : (F G : Type → Type) → Type → Type
Corollary-1-38-product F G X = F X × G X

Corollary-1-38-indexed-sum : (I : Type) → (I → Type → Type) → Type → Type
Corollary-1-38-indexed-sum I F X = Σ[ i ∈ I ] F i X

Corollary-1-38-indexed-product : (I : Type) → (I → Type → Type) → Type → Type
Corollary-1-38-indexed-product I F X = (i : I) → F i X

-- Corollary 1.39 (Initial and terminal functors Set → Set), page 16.
Corollary-1-39-initial : ∀ {F : Type → Type} → is-contr ((λ _ → ⊥) ↝ F)
Corollary-1-39-initial .centre = λ ()
Corollary-1-39-initial .paths f i {A} ()

Corollary-1-39-terminal : ∀ {F : Type → Type} → is-contr (F ↝ (λ _ → ⊤))
Corollary-1-39-terminal .centre = λ x → tt
Corollary-1-39-terminal .paths f i {A} x = tt

-- Exercise 1.41, page 17.
Exercise-1-41 : ∀ {A : Type} {F : Type → Type} {X : Type} → (Σ[ a ∈ A ] F X) ≃ (A × F X)
Exercise-1-41 .fst (a , fx) = a , fx
Exercise-1-41 .snd =
  is-iso→is-equiv
    (iso
      (λ afx → afx)
      (λ x → refl)
      λ x → refl)

-- Exercise 1.42, page 17.
Exercise-1-42-1 : ∀ {I X : Type} → ((i : I) → X) ≃ (I → X)
Exercise-1-42-1 .fst f i = f i
Exercise-1-42-1 .snd =
  is-iso→is-equiv
    (iso
      (λ x → x)
      (λ x → refl)
      λ x → refl)

Exercise-1-42-2 : ∀ {I A X : Type} → ((i : I) → A → X) ≃ ((I × A) → X)
Exercise-1-42-2 .fst f (i , a) = f i a
Exercise-1-42-2 .snd =
  is-iso→is-equiv
    (iso
      (λ f i a → f (i , a))
      (λ x → refl)
      λ x → refl)
