-- | Bifunctors on the category Poly
module Poly.Category.Bifunctor where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------

record Bifunctor (_⊙_ : Poly → Poly → Poly) : Type₁ where
  no-eta-equality

  field
    bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊙ R ⇒ Q ⊙ Z

    identity
      : ∀{P Q : Poly}
      → bimap (idₚ {P = P}) (idₚ {P = Q})  ≡ idₚ

    composition
      : ∀{P Q R X Y Z : Poly}
      → {F : P ⇒ Q}
      → {G : Q ⇒ R}
      → {H : X ⇒ Y}
      → {J : Y ⇒ Z}
      → bimap (F ⨟ₚ G) (H ⨟ₚ J) ≡ bimap F H ⨟ₚ bimap G J

  first
    : ∀{P Q R : Poly} → P ⇒ Q → P ⊙ R ⇒ Q ⊙ R
  first f = bimap f idₚ

  second
    : ∀{P Q R : Poly} → P ⇒ Q → R ⊙ P ⇒ R ⊙ Q
  second f = bimap idₚ f

open Bifunctor public
