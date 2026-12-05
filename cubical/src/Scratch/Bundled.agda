module Scratch.Bundled where

open import 1Lab.Prelude
open import Data.Nat.Base using (Nat; zero; suc; max)
open import Data.List.Base using (List; _∷_; [])

record Poly : Type₁ where
  no-eta-equality
  field
    Base : Set lzero
    Fiber : ⌞ Base ⌟ → Set lzero

open Poly public

monomial : Set lzero → Set lzero → Poly
monomial S T .Base = S
monomial S T .Fiber _ = T

infixr 0 _⇒_
record _⇒_ (P Q : Poly) : Type where
  no-eta-equality
  field
    map-base : ⌞ P .Base ⌟ → ⌞ Q .Base ⌟
    map-fiber : (base : ⌞ P .Base ⌟) → ⌞ Q .Fiber (map-base base) ⌟ → ⌞ P .Fiber base ⌟

open _⇒_ public

unquoteDecl H-Level-⇒ = declare-record-hlevel 2 H-Level-⇒ (quote _⇒_)

infixr 25 _⊗_
_⊗_ : Poly → Poly → Poly
(P ⊗ Q) .Base = el! (⌞ P .Base ⌟ × ⌞ Q .Base ⌟)
(P ⊗ Q) .Fiber (p , q) = el! (⌞ P .Fiber p ⌟ × ⌞ Q .Fiber q ⌟)

[_,_] : Poly → Poly → Poly
[ P , Q ] .Base = el! (P ⇒ Q)
[ P , Q ] .Fiber f = el! (Σ[ p ∈ ⌞ P .Base ⌟ ] ⌞ Q .Fiber (f .map-base p) ⌟)

Moore : (S I O : Set lzero) → Type
Moore S I O = monomial S S ⇒ monomial O I

mds : ∀ {A B : Set lzero} → (⌞ A ⌟ → ⌞ B ⌟) → Moore B A B
mds f .map-base = id
mds f .map-fiber = λ _ a → f a

step-moore : ∀ {S I O : Set lzero} → ⌞ I ⌟ → ⌞ S ⌟ → Moore S I O → ⌞ O ⌟ × ⌞ S ⌟
step-moore i s bot = bot .map-base s , bot .map-fiber s i

latch : Moore (el! Nat) (el! Nat) (el! Nat)
latch .map-base = id
latch .map-fiber = max

_ : step-moore 3 1 latch ≡ (1 , 3)
_ = refl
