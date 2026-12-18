{-# OPTIONS --allow-unsolved-metas #-}
-- | The Co-Product of Representables Encoding of Poly
module Poly.Sketch.Representable where

--------------------------------------------------------------------------------

open import Poly.Prelude hiding (Iso)
open import Poly.Prelude.Fin
open import Poly

--------------------------------------------------------------------------------

infix 0 _≃₁_
record _≃₁_ (F G : (Type → Type)) : Type₁ where
  field
    to   : ∀ {X : Type} → F X → G X
    from : ∀ {X : Type} → G X → F X
    from∘to : ∀ {X : Type} (x : F X) → from (to x) ≡ x
    to∘from : ∀ {X : Type} (y : G X) → to (from y) ≡ y
open _≃₁_

--------------------------------------------------------------------------------

record IsRepresentable (F : Type → Type) : Type₁ where
  constructor proveIsRepr
  field
    Index : Type
    Iso : F ≃₁ λ X → (Index → X)

trivial : ∀ I → IsRepresentable (λ X → (I → X))
(trivial I) .IsRepresentable.Index = I
(trivial I) .IsRepresentable.Iso =
  record
    { to = λ f → f
    ; from = λ f → f
    ; from∘to = λ x → refl
    ; to∘from = λ y → refl
    }

--------------------------------------------------------------------------------

record Poly-Rep : Type₁ where
  no-eta-equality
  constructor poly
  field
    Base : Type
    Functors : Base → Type → Type
    IsRepr : ∀ (base : Base) → IsRepresentable (Functors base)

open Poly-Rep public

private variable
  A B C D S T O : Type
  P Q R : Poly-Rep

intoFunctor : Poly-Rep → (Type → Type)
intoFunctor cor = λ X → Σ[ base ∈ cor .Base ] cor .Functors base X

--------------------------------------------------------------------------------

identityₚ : Poly-Rep
identityₚ .Base = Fin 1
Functors identityₚ zero X = Fin 1 → X
IsRepr identityₚ zero =
  proveIsRepr (Fin 1)
    (record
      { to = λ f fin₀ → f fin₀
      ; from = λ f → f
      ; from∘to = λ f → refl
      ; to∘from = λ f → refl
      })

Identity : Type → Type
Identity = intoFunctor identityₚ

-- TODO:
maybeₚ : Poly-Rep
maybeₚ .Base = Fin 2
Functors maybeₚ zero X = Fin 0 → X
Functors maybeₚ (suc zero) X = Fin 1 → X
IsRepr maybeₚ zero = proveIsRepr (Fin 0) (record { to = λ f () ; from = λ g () ; from∘to = λ f → {!!} ; to∘from = λ y → {!!} })
IsRepr maybeₚ (suc base) = proveIsRepr (Fin 1) (record { to = λ F tt → {!!} ; from = λ f → {!!} ; from∘to = {!!} ; to∘from = {!!} })
