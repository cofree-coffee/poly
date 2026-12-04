{-# OPTIONS --type-in-type #-}
-- | A Moore machine from two Mealy machines that share a state.
--
-- The construction is the comultiplication of the store comonoid,
-- then '_◁⇒_' of the two machines.
module Poly.Machine.FromMealys where

--------------------------------------------------------------------------------

open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Map.Iso
open import Poly.Machine.Mealy
open import Poly.Machine.Moore
open import Poly.Monoidal.Compose
open import Poly.Data.Store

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

--------------------------------------------------------------------------------
-- Part 2: Mealy S ⊤ O is a map store S ⇒ Oy

observe→store : ∀{S O : Set} → Mealy S ⊤ O → store S ⇒ monomial O ⊤
observe→store f .map-base s = f .map-base (s , tt)
observe→store f .map-fiber s = f .map-fiber (s , tt)

store→observe : ∀{S O : Set} → store S ⇒ monomial O ⊤ → Mealy S ⊤ O
store→observe f .map-base (s , _) = f .map-base s
store→observe f .map-fiber (s , _) = f .map-fiber s

--------------------------------------------------------------------------------
-- Part 3: Mealy S I ⊤ is a map store S ⇒ yᴵ

transition→store : ∀{S I : Set} → Mealy S I ⊤ → store S ⇒ monomial ⊤ I
transition→store g .map-base s = tt
transition→store g .map-fiber s i = g .map-fiber (s , i) tt

store→transition : ∀{S I : Set} → store S ⇒ monomial ⊤ I → Mealy S I ⊤
store→transition g .map-base _ = tt
store→transition g .map-fiber (s , i) _ = g .map-fiber s i

--------------------------------------------------------------------------------
-- Part 4: fromMealys is δ ⨟ₚ (f' ◁⇒ g') ⨟ₚ iso

-- | The comultiplication of the store comonoid.
δ : ∀{S : Set} → store S ⇒ store S ◁ store S
δ {S} = ProposedComonoid._⋆_ (store-p-comonoid {S})

fromMealys' : ∀{S I O : Set} → Mealy S ⊤ O → Mealy S I ⊤ → Moore S I O
fromMealys' f g = δ ⨟ₚ (observe→store f ◁⇒ transition→store g) ⨟ₚ interface-iso .fwd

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
