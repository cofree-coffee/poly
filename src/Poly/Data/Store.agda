module Poly.Data.Store where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Monoidal.Compose
open import Poly.Algebra.Comonoid
open import Poly
open import Poly.Functor

open ProposedComonoid


--------------------------------------------------------------------------------

-- | Σ[ s ∈ S ] x^a_s
store : Type → Poly
store S = monomial S S 

Store : Type → Type → Type
Store S =  ⟦ store S ⟧  

pos : ∀{S A : Type} → Store S A → S
pos (here , view) = here

peek : ∀{S A : Type} → S → Store S A → A
peek s (here , view) = view s

peeks : ∀{S A : Type} → (S → S) → Store S A → A
peeks f (here , view) = view (f here)

seek : ∀{S A : Type} → S → Store S A → Store S A
seek s (here , view) = (s , view)

seeks : ∀{S A : Type} → (S → S) → Store S A → Store S A
seeks f (here , view) = (f here , view)

-- NOTE: I don't have a Functor definition handy.
experiment : ∀{S A : Type} → ∀{F : Type → Type} → (∀{X Y : Type} → (X → Y) → F X → F Y) → (S → F S) → Store S A → F A
experiment map f st = map (λ s → peek s st) (f (pos st))

store-p-comonoid : ∀{S : Type} → ProposedComonoid (_◁_) 𝕐
store-p-comonoid {S} .P = (store S)
map-base (store-p-comonoid .e) base = tt
map-fiber (store-p-comonoid .e) base tt = base
fst (map-base (_⋆_ store-p-comonoid) base) = base
snd (map-base (_⋆_ store-p-comonoid) base) fiber = fiber
map-fiber (_⋆_ store-p-comonoid) base (fib-base , fib-fib-base) = fib-fib-base
