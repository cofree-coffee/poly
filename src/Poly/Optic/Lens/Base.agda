module Poly.Optic.Lens.Base where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------

Lens : Type → Type → Type → Type → Type
Lens S T A B = monomial S T ⇒ monomial A B

view : ∀{S T A B : Type} → Lens S T A B → S → A
view lens s = lens .map-base s

over : ∀{S T A B : Type} → Lens S T A B → (A → B) → S → T 
over lens f s = lens .map-fiber s (f (lens .map-base s))

set : ∀{S T A B : Type} → Lens S T A B → B → S → T
set lens b s = lens .map-fiber s b

lens : ∀{S T A B : Type} → (S → A) → (S → B → T) → Lens S T A B
(lens get set) .map-base = get
(lens get set) .map-fiber = set

projₗ : ∀{A B : Type} → Lens (A × B) (A × B) A A
projₗ = lens fst λ where
  (fst , snd) → λ a → (a , snd)

projᵣ : ∀{A B : Type} → Lens (A × B) (A × B) B B
projᵣ = lens snd λ where
  (fst , snd) → λ b → (fst , b)

--------------------------------------------------------------------------------

example : Bool
example = view (projₗ ⨟ₚ projᵣ) ((true , false) , false)

example2 : ((Bool × Bool) × Bool)
example2 = set (projₗ ⨟ₚ projᵣ) true ((true , false) , false)
