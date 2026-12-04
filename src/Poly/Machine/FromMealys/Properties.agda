{-# OPTIONS --type-in-type #-}
module Poly.Machine.FromMealys.Properties where

--------------------------------------------------------------------------------

open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Poly
open import Poly.Map.Iso
open import Poly.Machine.Mealy
open import Poly.Monoidal.Compose
open import Poly.Data.Store
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Poly.Machine.FromMealys

--------------------------------------------------------------------------------

interface-iso-fwd-bwd-base : ∀{I O : Set} → (b : (monomial O ⊤ ◁ monomial ⊤ I) .Base)
  → (interface-iso {I} {O} .fwd ⨟ₚ interface-iso .bwd) .map-base b ≡ b
interface-iso-fwd-bwd-base b = refl

interface-iso-fwd-bwd-fiber : ∀{I O : Set} → (b : (monomial O ⊤ ◁ monomial ⊤ I) .Base) → (x : ⊤ × I)
  → (interface-iso {I} {O} .fwd ⨟ₚ interface-iso .bwd) .map-fiber b x ≡ x
interface-iso-fwd-bwd-fiber b x = refl

interface-iso-bwd-fwd-base : ∀{I O : Set} → (o : O)
  → (interface-iso {I} {O} .bwd ⨟ₚ interface-iso .fwd) .map-base o ≡ o
interface-iso-bwd-fwd-base o = refl

interface-iso-bwd-fwd-fiber : ∀{I O : Set} → (o : O) → (i : I)
  → (interface-iso {I} {O} .bwd ⨟ₚ interface-iso .fwd) .map-fiber o i ≡ i
interface-iso-bwd-fwd-fiber o i = refl

observe-roundtrip-base : ∀{S O : Set} → (f : Mealy S ⊤ O) → (x : S × ⊤)
  → store→observe (observe→store f) .map-base x ≡ f .map-base x
observe-roundtrip-base f x = refl

observe-roundtrip-fiber : ∀{S O : Set} → (f : Mealy S ⊤ O) → (x : S × ⊤) → (u : ⊤)
  → store→observe (observe→store f) .map-fiber x u ≡ f .map-fiber x u
observe-roundtrip-fiber f x u = refl

store-observe-roundtrip-base : ∀{S O : Set} → (f : store S ⇒ monomial O ⊤) → (s : S)
  → observe→store (store→observe f) .map-base s ≡ f .map-base s
store-observe-roundtrip-base f s = refl

store-observe-roundtrip-fiber : ∀{S O : Set} → (f : store S ⇒ monomial O ⊤) → (s : S) → (u : ⊤)
  → observe→store (store→observe f) .map-fiber s u ≡ f .map-fiber s u
store-observe-roundtrip-fiber f s u = refl

transition-roundtrip-base : ∀{S I : Set} → (g : Mealy S I ⊤) → (x : S × I)
  → store→transition (transition→store g) .map-base x ≡ g .map-base x
transition-roundtrip-base g x = refl

transition-roundtrip-fiber : ∀{S I : Set} → (g : Mealy S I ⊤) → (x : S × I) → (u : ⊤)
  → store→transition (transition→store g) .map-fiber x u ≡ g .map-fiber x u
transition-roundtrip-fiber g x u = refl

store-transition-roundtrip-base : ∀{S I : Set} → (g : store S ⇒ monomial ⊤ I) → (s : S)
  → transition→store (store→transition g) .map-base s ≡ g .map-base s
store-transition-roundtrip-base g s = refl

store-transition-roundtrip-fiber : ∀{S I : Set} → (g : store S ⇒ monomial ⊤ I) → (s : S) → (i : I)
  → transition→store (store→transition g) .map-fiber s i ≡ g .map-fiber s i
store-transition-roundtrip-fiber g s i = refl

fromMealys-base : ∀{S I O : Set} → (f : Mealy S ⊤ O) → (g : Mealy S I ⊤) → (s : S)
  → fromMealys' f g .map-base s ≡ fromMealys f g .map-base s
fromMealys-base f g s = refl

fromMealys-fiber : ∀{S I O : Set} → (f : Mealy S ⊤ O) → (g : Mealy S I ⊤) → (s : S) → (i : I)
  → fromMealys' f g .map-fiber s i ≡ fromMealys f g .map-fiber s i
fromMealys-fiber f g s i = refl

-- | 'fromMealys' is 'store-then' at Q = Oy and R = yᴵ, up to the
-- | isomorphism of part 1.
fromMealys-then-base : ∀{S I O : Set} → (f : Mealy S ⊤ O) → (g : Mealy S I ⊤) → (s : S)
  → (store-then (observe→store f) (transition→store g) ⨟ₚ interface-iso .fwd) .map-base s
  ≡ fromMealys f g .map-base s
fromMealys-then-base f g s = refl

fromMealys-then-fiber : ∀{S I O : Set} → (f : Mealy S ⊤ O) → (g : Mealy S I ⊤) → (s : S) → (i : I)
  → (store-then (observe→store f) (transition→store g) ⨟ₚ interface-iso .fwd) .map-fiber s i
  ≡ fromMealys f g .map-fiber s i
fromMealys-then-fiber f g s i = refl
