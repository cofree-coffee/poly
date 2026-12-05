module Scratch where

open import Poly.Prelude
open import Data.Bool.Base using (and)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Prim.Data.Nat using (_+_)
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly.Prelude.Fin
open import Data.List.Base using (List; _∷_; [])
open import Poly
open import Poly.Monoidal.Product
open import Poly.Monoidal.Tensor
open import Poly.Monoidal.Coproduct renaming (_+_ to _+ₚ_)
open import Poly.Functor.Set using (_≃₁_)

nyan : Poly
Base nyan =  Nat
Fiber nyan = λ _ → Nat

hotel : nyan ⇒ 𝕐^ Nat +ₚ 𝕐
map-base hotel = λ where
  -- where one is our floor 57 cause pattern matching on nats is annoying
  zero → inl tt
  (suc zero) → inr tt
  (suc (suc x)) → inl tt
map-fiber hotel zero delta = delta
map-fiber hotel (suc zero) tt = zero
map-fiber hotel (suc (suc curr)) delta = (suc (suc curr)) + delta

AyA : (A : Type) → Poly
Base (AyA A) = A
Fiber (AyA A) = λ _ → A

cool-map : (A : Type) → AyA A ⊗ AyA A ⊗ AyA A ⇒ AyA A
map-base (cool-map A) = λ where
  (a1 , a2 , a3) → a3
map-fiber (cool-map A) (a1 , a2 , a3) ain = ain , (a1 , a2)


cool-map2 : (A : Type) → AyA A ⊗ AyA A ⊗ AyA A ⇒ AyA A
map-base (cool-map2 A) = λ where
  (a1 , a2 , a3) → a3
map-fiber (cool-map2 A) (a1 , a2 , a3) ain = a2 , (a1 , ain)

ℕy : Poly
Base ℕy = Nat
Fiber ℕy = λ _ → ⊤

funny : ℕy ⊗ ℕy ⊗ 𝕐^ Nat ⇒ 𝕐 
map-base funny x = tt
map-fiber funny (n1 , n2 , tt) tt = tt , (tt , n1 + n2)


nat-to-vec : (n : Nat) → Vec Bool n
nat-to-vec zero = []
nat-to-vec (suc n) = true ∷ nat-to-vec n

elim : (motive : Nat → Type) → motive 0 → ((n : Nat) → motive n → motive (suc n)) → (n : Nat) → motive n
elim motive z f zero = z
elim motive z f (suc n) = f n (elim motive z f n)

nat-to-vec' : (n : Nat) → Vec ⊤ n
nat-to-vec' n = elim (λ n → Vec ⊤  n) [] (λ n xs → tt ∷ xs) n

bool-elim : (motive : Bool → Type) → motive true → motive false → (p : Bool) → motive p
bool-elim motive t f false = f
bool-elim motive t f true = t

data BoolList : Type where
  Nil : BoolList
  Cons : Bool → BoolList → BoolList

boolList-elim : ∀{A : Type} → A → (Bool → A → A) → BoolList → A
boolList-elim nil cons Nil = nil
boolList-elim nil cons (Cons x xs) = cons x (boolList-elim nil cons xs)

all : BoolList → Bool
all xs = boolList-elim true (λ p q → and p q) xs

tabulate' : ∀{A : Type} → (Fin 2 → A) → (A × A)
tabulate' f = (f zero) , (f (suc zero))

index' : ∀{A : Type} → (A × A) → Fin 2 → A
index' (a , b) zero = a
index' (a , b) (suc z) = b


uhh : Σ[ ty ∈ Type ] (ty → Type)
uhh = ⊤ , λ x → Bool


{-
   Γ ⊢ p : P        Γ ⊢ q : Q
--------------------------
   Γ ⊢ (p , q) : P × Q
-}
⟨_,_⟩ₚ : ∀{Γ P Q : Poly} → Γ ⇒ P → Γ ⇒ Q → Γ ⇒ (P ×ₚ Q)
⟨ f , g ⟩ₚ .map-base γ = f .map-base γ , g .map-base γ
⟨ f , g ⟩ₚ .map-fiber γ (inl p) = map-fiber f γ p
⟨ f , g ⟩ₚ .map-fiber γ (inr q) = map-fiber g γ q

cool : ∀{Γ P Q : Poly} → Γ ⇒ P → Γ ⇒ Q → Γ ⇒ (P ×ₚ (Q ×ₚ P))
cool p q = ⟨ p , ⟨ q , p ⟩ₚ ⟩ₚ
