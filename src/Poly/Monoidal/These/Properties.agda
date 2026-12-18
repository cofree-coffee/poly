module Poly.Monoidal.These.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Monoidal.These
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor
-- _∨_

∨⇒-id : ∀{P Q : Poly} → idₚ {P = P} ∨⇒ idₚ {P = Q} ≡ idₚ
∨⇒-id =
  ⇒-path
    (funext
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → refl)
              (λ r-base → refl))))
    (funextP
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → funextP λ { (inl p-fib) → refl ; (inr q-fib) → refl })
              (λ r-base → refl))))

∨⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ∨⇒ (h ⨟ₚ j) ≡ f ∨⇒ h ⨟ₚ g ∨⇒ j
∨⇒-⨟ₚ f g h j =
  ⇒-path
    (funext
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → refl)
              (λ r-base → refl))))
    (funextP
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → funextP λ { (inl p-fib) → refl ; (inr q-fib) → refl })
              (λ r-base → refl))))

bifunctor-∨ : Bifunctor _∨_
bifunctor-∨ .Bifunctor.bimap = _∨⇒_
bifunctor-∨ .Bifunctor.identity = ∨⇒-id
bifunctor-∨ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ∨⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Bifunctor
-- _Ⓥ_

Ⓥ⇒-id : ∀{P Q : Poly} → idₚ {P = P} Ⓥ⇒ idₚ {P = Q} ≡ idₚ
Ⓥ⇒-id =
  ⇒-path
    refl
    (funextP
      (λ (p-fib , r-fib) →
            funext
              λ { (inl p-fib) → refl
                ; (inr (inl (p-fib , q-fib))) → refl
                ; (inr (inr q-fib)) → refl }
         ))

Ⓥ⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) Ⓥ⇒ (h ⨟ₚ j) ≡ f Ⓥ⇒ h ⨟ₚ g Ⓥ⇒ j
Ⓥ⇒-⨟ₚ f g h j =
  ⇒-path
    refl
    (funextP
      λ (p-fib , r-fib) →
        funext
          λ { (inl r-fib) → refl
            ; (inr (inl (p-fib , q-fib))) → refl
            ; (inr (inr q-fib)) → refl
            }
    )

bifunctor-Ⓥ : Bifunctor _Ⓥ_
bifunctor-Ⓥ .Bifunctor.bimap = _Ⓥ⇒_
bifunctor-Ⓥ .Bifunctor.identity = Ⓥ⇒-id
bifunctor-Ⓥ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = Ⓥ⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Bifunctor
-- _⊘_

⊘⇒-id : ∀{P Q : Poly} → idₚ {P = P} ⊘⇒ idₚ {P = Q} ≡ idₚ
⊘⇒-id =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → funext (⊎-elim (λ x → refl) λ y → refl)) λ q-base → refl)))

⊘⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ⊘⇒ (h ⨟ₚ j) ≡ f ⊘⇒ h ⨟ₚ g ⊘⇒ j
⊘⇒-⨟ₚ f g h j =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → funext (⊎-elim (λ x → refl) λ y → refl)) λ q-base → refl)))

bifunctor-⊘ : Bifunctor _⊘_
bifunctor-⊘ .Bifunctor.bimap = _⊘⇒_
bifunctor-⊘ .Bifunctor.identity = ⊘⇒-id
bifunctor-⊘ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ⊘⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Bifunctor
-- _⊛_

⊛⇒-id : ∀{P Q : Poly} → idₚ {P = P} ⊛⇒ idₚ {P = Q} ≡ idₚ
⊛⇒-id =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ base → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ x → funextP λ a → refl) (⊎-elim (λ (p-base , q-base)  → funext λ { (inl x) → refl ; (inr (inl x)) → refl ; (inr (inr x)) → refl }) λ y → refl)))

⊛⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ⊛⇒ (h ⨟ₚ j) ≡ f ⊛⇒ h ⨟ₚ g ⊛⇒ j
⊛⇒-⨟ₚ f g h j =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ base → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ x → funextP λ a → refl) (⊎-elim (λ (p-base , q-base)  → funext λ { (inl x) → refl ; (inr (inl x)) → refl ; (inr (inr x)) → refl }) λ y → refl)))

bifunctor-⊛ : Bifunctor _⊛_
bifunctor-⊛ .Bifunctor.bimap = _⊛⇒_
bifunctor-⊛ .Bifunctor.identity = ⊛⇒-id
bifunctor-⊛ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ⊛⇒-⨟ₚ f g h j
