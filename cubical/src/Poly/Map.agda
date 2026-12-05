module Poly.Map where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import 1Lab.Reflection.Record
open import Poly.Core

--------------------------------------------------------------------------------

-- | A map between two Polynomials
infixr 0 _⇒_
record _⇒_ (P Q : Poly) : Type where
  no-eta-equality
  field
    map-base : P .Base → Q .Base
    map-fiber : (base : P .Base ) → Q .Fiber (map-base base) → P .Fiber base

open _⇒_ public

idₚ : ∀{P : Poly} → P ⇒ P
idₚ .map-base base = base
idₚ .map-fiber base fiber = fiber

infixr 40 _∘ₚ_
_∘ₚ_ : ∀{P Q R : Poly} → Q ⇒ R → P ⇒ Q → P ⇒ R
(q⇒r ∘ₚ p⇒q) .map-base = q⇒r .map-base ∘ p⇒q .map-base
(q⇒r ∘ₚ p⇒q) .map-fiber p-base r-fib = p⇒q .map-fiber p-base (map-fiber q⇒r (map-base p⇒q p-base) r-fib)

infixr 40 _⨟ₚ_
_⨟ₚ_ : ∀{P Q R : Poly} → P ⇒ Q → Q ⇒ R → P ⇒ R
(p⇒q ⨟ₚ q⇒r) .map-base = q⇒r .map-base ∘ p⇒q .map-base
(p⇒q ⨟ₚ q⇒r) .map-fiber p-base r-fib = p⇒q .map-fiber p-base (map-fiber q⇒r (map-base p⇒q p-base) r-fib)

--------------------------------------------------------------------------------

⇒-path
  : ∀{P Q : Poly} {f g : P ⇒ Q}
  → (p : f .map-base ≡ g .map-base)
  → PathP (λ i → (base : P .Base) → Q .Fiber (p i base) → P .Fiber base) (f .map-fiber) (g .map-fiber)
  → f ≡ g
⇒-path p q i .map-base = p i
⇒-path p q i .map-fiber = q i

unquoteDecl ⇒-iso = declare-record-iso ⇒-iso (quote _⇒_)

⇒-is-set : ∀{P Q : Poly} → is-set (P ⇒ Q)
⇒-is-set {P} {Q} =
  Iso→is-hlevel 2 ⇒-iso
    (Σ-is-hlevel 2 (fun-is-hlevel 2 (Q .Base-set)) λ f →
      Π-is-hlevel 2 λ base → fun-is-hlevel 2 (P .Fiber-set base))
