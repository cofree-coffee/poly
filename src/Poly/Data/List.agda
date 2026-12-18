module Poly.Data.List where

--------------------------------------------------------------------------------

open import Poly.Prelude hiding (Σ-map)
open import Prim.Data.Nat using (_+_)
open import Data.List.Base using (_∷_; []) renaming (List to ListA)
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly.Prelude.Fin
open import Poly
open import Poly.Functor
open import Poly.Algebra.Monoid
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Coproduct hiding (_+_)
open import Poly.Monoidal.Product hiding (×-monoid)
open import Poly.Monoidal.These
open import Poly.Data.Maybe

--------------------------------------------------------------------------------

listₚ : Poly
listₚ .Base = Nat
listₚ .Fiber n = Fin n

nil : 𝟙 ⇒ listₚ
nil .map-base tt = zero
nil .map-fiber _ ()

cons : 𝕐 ×ₚ listₚ ⇒ listₚ
cons .map-base (tt , n) = suc n
cons .map-fiber (tt , n) zero = inl tt
cons .map-fiber (tt , n) (suc x) = inr x

List-recₚ : {R : Poly} → (𝟙 ⇒ R) → (𝕐 ×ₚ R) ⇒ R → listₚ ⇒ R

List-recₚ {R = R} enil econs = foldₚ
  module List-recₚ where
  base-rec : Nat → R .Base
  base-rec zero = enil .map-base tt
  base-rec (suc n) = econs .map-base (tt , base-rec n)

  fib-rec : ∀ (n : Nat) → R .Fiber (base-rec n) → Fin n
  fib-rec zero r' = absurd (enil .map-fiber tt r')
  fib-rec (suc n) r' with econs .map-fiber (tt , base-rec n) r'
  ... | inl tt = zero
  ... | inr r'' = suc (fib-rec n r'')

  foldₚ : listₚ ⇒ R
  foldₚ .map-base = base-rec
  foldₚ .map-fiber = fib-rec

{-# DISPLAY List-recₚ.foldₚ = List-recₚ #-}

List : Type → Type
List = ⟦ listₚ ⟧

List→ADT : ∀{A : Type} → List A → ListA A
List→ADT (base , fib) = tabulate fib

Nil : ∀{A : Type} → List A
Nil = zero , λ ()

Cons : ∀{A : Type} → A → List A → List A
Cons a (base , fiber) = (suc base) , λ where
  zero → a
  (suc x) → fiber x

ex : ListA Nat
ex = List→ADT (Cons 20 (Cons 1 Nil))

maybeₚ⇒listₚ : maybeₚ ⇒ listₚ
maybeₚ⇒listₚ .map-base (inl tt) = zero
maybeₚ⇒listₚ .map-base (inr tt) = suc zero
maybeₚ⇒listₚ .map-fiber (inr tt) zero = tt

maybe⇒List : ∀{A : Type} → Maybe A → List A
maybe⇒List maybe = maybeₚ⇒listₚ ⟨$⟩ maybe

-- | A list of maybe values
list-maybeₚ : Poly
list-maybeₚ = listₚ ◁ maybeₚ

List-Maybe : Type → Type
List-Maybe = ⟦ list-maybeₚ ⟧

empty : List-Maybe Nat
empty = (zero , λ ()) , λ ()

-- ex2 : Agda.List (Maybe ℕ)
-- ex2 = List→ADT {!ex2!}

-- just-nil : List-Maybe ℕ
-- just-nil = (suc zero , λ _ → zero ) , λ ()

-- just-cons : {A : Set} → A → List A → List-Maybe A
-- just-cons a (base , fiber) = (suc base , λ where x → suc zero) , λ x → a

×-monoid : ProposedMonoid (_×ₚ_) 𝟙
P ×-monoid = listₚ
×-monoid .ε .map-base tt = zero
×-monoid .ε .map-fiber tt ()
×-monoid ._⋆_ .map-base (n , m) = n + m
×-monoid ._⋆_ .map-fiber (n , m) x = splitAt n x

sum : (n : Nat) → (Fin n → Nat) → Nat
sum zero k = 0
sum (suc n) k = k zero + sum n (k ∘ suc)

Σ-map : ∀ {A A' : Type} {P : A → Type} {Q : A' → Type}
  → (f : A → A')
  → (g : ∀ {a} → P a → Q (f a))
  → Σ[ a ∈ A ] (P a) → Σ[ a' ∈ A' ] (Q a')
Σ-map f g (x , y) = f x , g y

split-sum : ∀ (n : Nat) → (k : Fin n → Nat) → (i : Fin (sum n k)) → Σ[ j ∈ Fin n ] (Fin (k j))
split-sum (suc n) k i with splitAt (k zero) i 
... | inl i = zero , i
... | inr i = Σ-map suc (λ i → i) (split-sum n (k ∘ suc) i)

-- | The listₚ Monad
◁-monoid : ProposedMonoid (_◁_) 𝕐
P ◁-monoid = listₚ
◁-monoid .ε .map-base tt = zero
◁-monoid .ε .map-fiber tt ()
◁-monoid ._⋆_ .map-base (n , f) = sum n f
◁-monoid ._⋆_ .map-fiber (n , f) m = split-sum n f m

vcons : ∀ {A : Type} {n : Nat} → A → (Fin n → A) → (Fin (suc n) → A)
vcons x xs zero = x
vcons x xs (suc i) = xs i

list : ∀ {A : Type} → ListA A → ⟦ listₚ ⟧ A
list [] = 0 , (λ ())
list (x ∷ xs) = Σ-map suc (vcons x) (list xs)

l1 : ⟦ listₚ ⟧ Nat
l1 = list (zero ∷ 1 ∷ 2 ∷ [])

l2 : ⟦ listₚ ⟧ Nat
l2 = list (2 ∷ [])

-- alignₚ : ∀{ Γ : Poly } → Γ ⇒ listₚ → Γ ⇒ listₚ → Γ ⇒ (listₚ ◁ ({!!} ∨ {!!}))
-- alignₚ = {!!}

