module Poly.Data.Store where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Monoidal.Compose
open import Poly
open import Poly.Functor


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

store-comonoid : ∀{S : Type} → Comonoid-◁ (S y^ S)
store-comonoid .Comonoid-◁.counit .map-base base = tt
store-comonoid .Comonoid-◁.counit .map-fiber base tt = base
store-comonoid .Comonoid-◁.comultiply .map-base base = base , λ s → s
store-comonoid .Comonoid-◁.comultiply .map-fiber base (s , s') = s'
store-comonoid .Comonoid-◁.left-counit = ⇒-path refl refl
store-comonoid .Comonoid-◁.right-counit = ⇒-path refl refl
store-comonoid .Comonoid-◁.coassociativity = ⇒-path refl refl
