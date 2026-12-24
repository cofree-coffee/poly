-- | Monoidal structures on the category Poly
module Poly.Category.Monoidal where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly
open import Poly.Map.Iso
open import Poly.Category.Bifunctor using (Bifunctor)

--------------------------------------------------------------------------------

record MonoidalStructure (_⊙_ : Poly → Poly → Poly) (Unit : Poly) : Type₁ where
  no-eta-equality

  field
    bifunctor : Bifunctor _⊙_
    unitor-l : ∀{P : Poly} → Unit ⊙ P ≅ₚ P
    unitor-r : ∀{P : Poly} → P ⊙ Unit ≅ₚ P
    associator : ∀{P Q R : Poly} → P ⊙ (Q ⊙ R) ≅ₚ (P ⊙ Q) ⊙ R

  open Bifunctor bifunctor
  field
    unitor-l-natural
      : ∀{P Q : Poly}
      → (f : P ⇒ Q)
      → unitor-l .fwd ⨟ₚ f ≡ second f ⨟ₚ unitor-l .fwd

    unitor-r-natural
      : ∀{P Q : Poly}
      → (f : P ⇒ Q)
      → unitor-r .fwd ⨟ₚ f ≡ first f ⨟ₚ unitor-r .fwd

    associator-natural
      : ∀{P P' Q Q' R R' : Poly}
      → (f : P ⇒ P')
      → (g : Q ⇒ Q')
      → (h : R ⇒ R')
      → bimap f (bimap g h) ⨟ₚ associator .fwd ≡ associator .fwd ⨟ₚ bimap (bimap f g) h

    triangle
      : ∀{P Q : Poly}
      → second {R = P} (unitor-l {P = Q} .fwd) ≡ associator .fwd ⨟ₚ first (unitor-r .fwd)

    pentagon
      : ∀{P Q R S : Poly}
      → associator {P = P} {Q = Q} {R = R ⊙ S} .fwd ⨟ₚ associator .fwd ≡ second (associator .fwd) ⨟ₚ associator .fwd ⨟ₚ first (associator .fwd)
