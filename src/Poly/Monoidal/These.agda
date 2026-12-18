module Poly.Monoidal.These where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Category.Bifunctor
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Prelude

--------------------------------------------------------------------------------

-- | P ∨ Q
--
-- P ∨ Q ≔ P + (P ⊗ Q) + Q
infixr 22 _∨_
_∨_ :  Poly → Poly → Poly
P ∨ Q = P + (P ×ₚ Q) + Q

bifunctor-∨ : Bifunctor (_∨_)
bifunctor-∨ .bimap p⇒q r⇒z .map-base (inl p-base) = inl (p⇒q .map-base p-base)
bifunctor-∨ .bimap p⇒q r⇒z .map-base (inr (inl (p-base , r-base))) = inr (inl ((p⇒q .map-base p-base) , (r⇒z .map-base r-base)))
bifunctor-∨ .bimap p⇒q r⇒z .map-base (inr (inr r-base)) = inr (inr (r⇒z .map-base r-base))
bifunctor-∨ .bimap p⇒q r⇒z .map-fiber (inl p-base) fib = p⇒q .map-fiber p-base fib
bifunctor-∨ .bimap p⇒q r⇒z .map-fiber (inr (inr r-base)) fib = r⇒z .map-fiber r-base fib
bifunctor-∨ .bimap p⇒q r⇒z .map-fiber (inr (inl (p-fib , r-base))) (inl q-fib) = inl (p⇒q .map-fiber p-fib q-fib)
bifunctor-∨ .bimap p⇒q r⇒z .map-fiber (inr (inl (p-fib , r-base))) (inr z-fib) = inr (r⇒z .map-fiber r-base z-fib)
bifunctor-∨ .identity =
  ⇒-path
    (funext
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → refl)
              (λ r-base → refl))))
    (funextP
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → funextP λ { (inl p-fib) → refl ; (inr q-fib) → refl })
              (λ r-base → refl))))
bifunctor-∨ .composition =
  ⇒-path
    (funext
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → refl)
              (λ r-base → refl))))
    (funextP
      (⊎-elim (λ p-base → refl)
      (⊎-elim (λ (p-base , r-base) → funextP λ { (inl p-fib) → refl ; (inr q-fib) → refl })
              (λ r-base → refl))))

open Bifunctor bifunctor-∨ public
  hiding (identity; composition)
  renaming (bimap to infixr 45 _∨⇒_; first to ∨-first; second to ∨-second)

open Bifunctor bifunctor-∨ public
  using ()
  renaming (bimap to ∨-bimap)

-- | _∨_ This Inclusion
This : ∀{P Q : Poly} → P ⇒ (P ∨ Q)
This .map-base p-base = inl p-base
This .map-fiber p-base = id

-- | _∨_ That Inclusion
That : ∀{P Q : Poly} → Q ⇒ (P ∨ Q)
That .map-base q-base = inr (inr q-base)
That .map-fiber q-base = id

-- | _∨_ These Inclusion
These : ∀{P Q : Poly} → (P ×ₚ Q) ⇒ (P ∨ Q)
These .map-base bases = inr (inl bases)
These .map-fiber bases = id

-- | _∨_ Eliminator
theseₚ : ∀{P Q R : Poly} → P ⇒ R → Q ⇒ R → (P ×ₚ Q) ⇒ R → (P ∨ Q) ⇒ R
(theseₚ p⇒r q⇒r pq⇒r) .map-base  (inl p-base) = map-base p⇒r p-base
(theseₚ p⇒r q⇒r pq⇒r) .map-base (inr (inl bases)) = map-base pq⇒r bases
(theseₚ p⇒r q⇒r pq⇒r) .map-base (inr (inr q-base)) = map-base q⇒r q-base
(theseₚ p⇒r q⇒r pq⇒r) .map-fiber (inl p-base) fiber = map-fiber p⇒r p-base fiber
(theseₚ p⇒r q⇒r pq⇒r) .map-fiber (inr (inl bases)) fiber = map-fiber pq⇒r bases fiber
(theseₚ p⇒r q⇒r pq⇒r) .map-fiber (inr (inr q-base)) fiber = map-fiber q⇒r q-base fiber
--theseₚ p⇒r q⇒r pq⇒r = {!!}

--------------------------------------------------------------------------------

-- | P Ⓥ Q
--
-- Σ[ (i , j) ∈ P .Base × Q . Base] x^(aᵢ Ⓥ bⱼ)
infixr 26 _Ⓥ_
_Ⓥ_ : Poly → Poly → Poly
(P Ⓥ Q) .Base = P .Base × Q .Base
(P Ⓥ Q) .Fiber = λ where
  (p-base , q-base) →  Fiber P p-base ⊎ (Fiber P p-base × Fiber Q q-base) ⊎ Fiber Q q-base

bifunctor-Ⓥ : Bifunctor (_Ⓥ_)
bifunctor-Ⓥ .bimap p⇒q r⇒z .map-base (p-base , r-base) = map-base p⇒q p-base , map-base r⇒z r-base
bifunctor-Ⓥ .bimap p⇒q r⇒z .map-fiber (p-base , r-base) (inl q-fib) = inl (map-fiber p⇒q p-base q-fib)
bifunctor-Ⓥ .bimap p⇒q r⇒z .map-fiber (p-base , r-base) (inr (inl (q-fib , z-fib))) = inr (inl ((map-fiber p⇒q p-base q-fib) , (map-fiber r⇒z r-base z-fib)))
bifunctor-Ⓥ .bimap p⇒q r⇒z .map-fiber (p-base , r-base) (inr (inr z-fib)) = inr (inr (map-fiber r⇒z r-base z-fib))
bifunctor-Ⓥ .identity =
  ⇒-path
    refl
    (funextP
      (λ (p-fib , r-fib) →
            funext
              λ { (inl p-fib) → refl
                ; (inr (inl (p-fib , q-fib))) → refl
                ; (inr (inr q-fib)) → refl }
         ))
bifunctor-Ⓥ .composition =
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

open Bifunctor bifunctor-Ⓥ public
  hiding (identity; composition)
  renaming (bimap to infixr 45 _Ⓥ⇒_; first to Ⓥ-first; second to Ⓥ-second)

open Bifunctor bifunctor-Ⓥ public
  using ()
  renaming (bimap to Ⓥ-bimap)

--------------------------------------------------------------------------------

-- | P ⊘ Q
--
-- P ⊘ Q ≔ P + (P ×ₚ Q) + Q
infixr 22 _⊘_
_⊘_ : Poly → Poly → Poly
P ⊘ Q = P + (P ×ₚ Q) + Q

bifunctor-⊘ : Bifunctor (_⊘_)
bifunctor-⊘ .bimap p⇒q r⇒z .map-base (inl p-base) = inl (p⇒q .map-base p-base)
bifunctor-⊘ .bimap p⇒q r⇒z .map-base (inr (inl (p-base , r-base))) = inr (inl ((p⇒q .map-base p-base) , (r⇒z .map-base r-base)))
bifunctor-⊘ .bimap p⇒q r⇒z .map-base (inr (inr r-base)) = inr (inr (r⇒z .map-base r-base))
bifunctor-⊘ .bimap p⇒q r⇒z .map-fiber (inl p-base) fib = p⇒q .map-fiber p-base fib
bifunctor-⊘ .bimap p⇒q r⇒z .map-fiber (inr (inr r-base)) z-fib = r⇒z .map-fiber r-base z-fib
bifunctor-⊘ .bimap p⇒q r⇒z .map-fiber (inr (inl (p-base , r-base))) (inl q-fib) = inl (p⇒q .map-fiber p-base q-fib)
bifunctor-⊘ .bimap p⇒q r⇒z .map-fiber (inr (inl (p-base , r-base))) (inr z-fib) = inr (r⇒z .map-fiber r-base z-fib)
bifunctor-⊘ .identity =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → funext (⊎-elim (λ x → refl) λ y → refl)) λ q-base → refl)))
bifunctor-⊘ .composition =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → funext (⊎-elim (λ x → refl) λ y → refl)) λ q-base → refl)))

open Bifunctor bifunctor-⊘ public
  hiding (identity; composition)
  renaming (bimap to infixr 45 _⊘⇒_; first to ⊘-first; second to ⊘-second)

open Bifunctor bifunctor-⊘ public
  using ()
  renaming (bimap to ⊘-bimap)

--------------------------------------------------------------------------------

-- | P ⊛ Q
--
-- P ⊛ Q ≔  P + (P Ⓥ Q) + Q
infixr 22 _⊛_
_⊛_ : Poly → Poly → Poly
P ⊛ Q = P + (P Ⓥ Q) + Q

bifunctor-⊛ : Bifunctor (_⊛_)
bifunctor-⊛ .bimap p⇒q r⇒z .map-base (inl p-base) = inl (p⇒q .map-base p-base)
bifunctor-⊛ .bimap p⇒q r⇒z .map-base (inr (inl (p-base , r-base))) = inr (inl ((p⇒q .map-base p-base) , (r⇒z .map-base r-base)))
bifunctor-⊛ .bimap p⇒q r⇒z .map-base (inr (inr r-base)) = inr (inr (r⇒z .map-base r-base))
bifunctor-⊛ .bimap p⇒q r⇒z .map-fiber (inl p-base) p-fib = p⇒q .map-fiber p-base p-fib
bifunctor-⊛ .bimap p⇒q r⇒z .map-fiber (inr (inr r-base)) z-fib = r⇒z .map-fiber r-base z-fib
bifunctor-⊛ .bimap p⇒q r⇒z .map-fiber (inr (inl (p-base , r-base))) (inl q-fib) = inl (p⇒q .map-fiber p-base q-fib)
bifunctor-⊛ .bimap p⇒q r⇒z .map-fiber (inr (inl (p-base , r-base))) (inr (inl (q-fib , z-fib))) = inr (inl (p⇒q .map-fiber p-base q-fib , r⇒z .map-fiber r-base z-fib))
bifunctor-⊛ .bimap p⇒q r⇒z .map-fiber (inr (inl (p-base , r-base))) (inr (inr z-fib)) = inr (inr (r⇒z .map-fiber r-base z-fib))
bifunctor-⊛ .identity =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ base → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ x → funextP λ a → refl) (⊎-elim (λ (p-base , q-base)  → funext λ { (inl x) → refl ; (inr (inl x)) → refl ; (inr (inr x)) → refl }) λ y → refl)))
bifunctor-⊛ .composition =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ base → refl) λ q-base → refl)))
    (funextP (⊎-elim (λ x → funextP λ a → refl) (⊎-elim (λ (p-base , q-base)  → funext λ { (inl x) → refl ; (inr (inl x)) → refl ; (inr (inr x)) → refl }) λ y → refl)))

open Bifunctor bifunctor-⊛ public
  hiding (identity; composition)
  renaming (bimap to infixr 45 _⊛⇒_; first to ⊛-first; second to ⊛-second)

open Bifunctor bifunctor-⊘ public
  using ()
  renaming (bimap to ⊛-bimap)
