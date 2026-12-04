{-# OPTIONS --type-in-type #-}
-- | A Moore machine from two Mealy machines that share a state.
--
-- The construction is the comultiplication of the store comonoid,
-- then '_◁⇒_' of the two machines.
module Poly.Machines.FromMealys where

--------------------------------------------------------------------------------

open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Map.Iso
open import Poly.Machines.Mealy
open import Poly.Machines.Moore
open import Poly.Monoidal.Compose
open import Poly.Types.Store
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

--------------------------------------------------------------------------------
-- The direct definition

-- | The first machine gives the output and a new state. The second
-- | machine takes that new state and the input, and gives the next
-- | state.
fromMealys : ∀{S I O : Set} → Mealy S ⊤ O → Mealy S I ⊤ → Moore S I O
fromMealys observe transition .map-base s = observe .map-base (s , tt)
fromMealys observe transition .map-fiber s i =
  transition .map-fiber (observe .map-fiber (s , tt) tt , i) tt

--------------------------------------------------------------------------------
-- Part 1: Oyᴵ ≅ Oy ◁ yᴵ

-- | The Moore interface is a composite. 'fwd' goes from the
-- | composite to the monomial.
interface-iso : ∀{I O : Set} → ProposedIso (monomial O ⊤ ◁ monomial ⊤ I) (monomial O I)
interface-iso .fwd .map-base (o , _) = o
interface-iso .fwd .map-fiber _ i = tt , i
interface-iso .bwd .map-base o = o , λ _ → tt
interface-iso .bwd .map-fiber _ (_ , i) = i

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

--------------------------------------------------------------------------------
-- Part 2: Mealy S ⊤ O is a map store S ⇒ Oy

observe→store : ∀{S O : Set} → Mealy S ⊤ O → store S ⇒ monomial O ⊤
observe→store f .map-base s = f .map-base (s , tt)
observe→store f .map-fiber s = f .map-fiber (s , tt)

store→observe : ∀{S O : Set} → store S ⇒ monomial O ⊤ → Mealy S ⊤ O
store→observe f .map-base (s , _) = f .map-base s
store→observe f .map-fiber (s , _) = f .map-fiber s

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

--------------------------------------------------------------------------------
-- Part 3: Mealy S I ⊤ is a map store S ⇒ yᴵ

transition→store : ∀{S I : Set} → Mealy S I ⊤ → store S ⇒ monomial ⊤ I
transition→store g .map-base s = tt
transition→store g .map-fiber s i = g .map-fiber (s , i) tt

store→transition : ∀{S I : Set} → store S ⇒ monomial ⊤ I → Mealy S I ⊤
store→transition g .map-base _ = tt
store→transition g .map-fiber (s , i) _ = g .map-fiber s i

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

--------------------------------------------------------------------------------
-- Part 4: fromMealys is δ ⨟ₚ (f' ◁⇒ g') ⨟ₚ iso

-- | The comultiplication of the store comonoid.
δ : ∀{S : Set} → store S ⇒ store S ◁ store S
δ {S} = ProposedComonoid._⋆_ (store-p-comonoid {S})

fromMealys' : ∀{S I O : Set} → Mealy S ⊤ O → Mealy S I ⊤ → Moore S I O
fromMealys' f g = δ ⨟ₚ (observe→store f ◁⇒ transition→store g) ⨟ₚ interface-iso .fwd

fromMealys-base : ∀{S I O : Set} → (f : Mealy S ⊤ O) → (g : Mealy S I ⊤) → (s : S)
  → fromMealys' f g .map-base s ≡ fromMealys f g .map-base s
fromMealys-base f g s = refl

fromMealys-fiber : ∀{S I O : Set} → (f : Mealy S ⊤ O) → (g : Mealy S I ⊤) → (s : S) → (i : I)
  → fromMealys' f g .map-fiber s i ≡ fromMealys f g .map-fiber s i
fromMealys-fiber f g s i = refl

--------------------------------------------------------------------------------
-- The general construction

-- | Two maps out of a '_◁_' comonoid give a map into the composite of
-- | their codomains. The second map runs from the position that the
-- | first map returns.
comonoid-then : ∀{Q R : Poly} → (C : ProposedComonoid _◁_ 𝕐)
  → ProposedComonoid.P C ⇒ Q → ProposedComonoid.P C ⇒ R → ProposedComonoid.P C ⇒ Q ◁ R
comonoid-then C f g = ProposedComonoid._⋆_ C ⨟ₚ (f ◁⇒ g)

-- | The case of the store comonoid.
store-then : ∀{S : Set} → ∀{Q R : Poly} → store S ⇒ Q → store S ⇒ R → store S ⇒ Q ◁ R
store-then = comonoid-then store-p-comonoid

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
