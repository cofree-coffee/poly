module Poly.Monoidal.Compose.Properties where

--------------------------------------------------------------------------------

import Poly.Monoidal.Compose as Compose
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Category.Monoidal
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Compose hiding (+-◁-iso-fwd; +-◁-iso-bwd; ×-◁-iso-fwd; ×-◁-iso-bwd)
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

◁⇒-id : ∀{P Q : Poly} → idₚ {P = P} ◁⇒ idₚ {P = Q} ≡ idₚ
◁⇒-id = ⇒-path refl refl

◁⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ◁⇒ (h ⨟ₚ j) ≡ f ◁⇒ h ⨟ₚ g ◁⇒ j
◁⇒-⨟ₚ f g h j = ⇒-path refl refl

bifunctor-◁ : Bifunctor _◁_
bifunctor-◁ .Bifunctor.bimap = _◁⇒_
bifunctor-◁ .Bifunctor.identity = ◁⇒-id
bifunctor-◁ .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ◁⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Monoidal structure

◁-unit-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ◁-unit-l .fwd ⨟ₚ f ≡ ◁-second f ⨟ₚ ◁-unit-l .fwd
◁-unit-l-natural f = ⇒-path refl refl

◁-unit-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ◁-unit-r .fwd ⨟ₚ f ≡ ◁-first f ⨟ₚ ◁-unit-r .fwd
◁-unit-r-natural f = ⇒-path refl refl

◁-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ◁⇒ (g ◁⇒ h) ⨟ₚ ◁-assoc .fwd ≡ ◁-assoc .fwd ⨟ₚ (f ◁⇒ g) ◁⇒ h
◁-assoc-natural f g h = ⇒-path refl refl

◁-triangle
  : ∀{P Q : Poly}
  → ◁-second {P = P} (◁-unit-l {P = Q} .fwd) ≡ ◁-assoc .fwd ⨟ₚ ◁-first (◁-unit-r .fwd)
◁-triangle = ⇒-path refl refl

◁-pentagon
  : ∀{P Q R S : Poly}
  → ◁-assoc {P = P} {Q = Q} {R = R ◁ S} .fwd ⨟ₚ ◁-assoc .fwd
  ≡ ◁-second (◁-assoc .fwd) ⨟ₚ ◁-assoc .fwd ⨟ₚ ◁-first (◁-assoc .fwd)
◁-pentagon = ⇒-path refl refl

monoidal-structure-◁ : MonoidalStructure _◁_ 𝕐
monoidal-structure-◁ .MonoidalStructure.bifunctor = bifunctor-◁
monoidal-structure-◁ .MonoidalStructure.unitor-l = ◁-unit-l
monoidal-structure-◁ .MonoidalStructure.unitor-r = ◁-unit-r
monoidal-structure-◁ .MonoidalStructure.associator = ◁-assoc
monoidal-structure-◁ .MonoidalStructure.unitor-l-natural = ◁-unit-l-natural
monoidal-structure-◁ .MonoidalStructure.unitor-r-natural = ◁-unit-r-natural
monoidal-structure-◁ .MonoidalStructure.associator-natural = ◁-assoc-natural
monoidal-structure-◁ .MonoidalStructure.triangle = ◁-triangle
monoidal-structure-◁ .MonoidalStructure.pentagon = ◁-pentagon

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a composite of polynomials is the composite of their functors, as a path.
⟦⟧-◁-path : ∀{P Q : Poly} → ⟦ P ◁ Q ⟧ ≡ ⟦ P ⟧ ∘ ⟦ Q ⟧
⟦⟧-◁-path {P = P} {Q = Q} = funext λ X → ua (⟦⟧-◁ {P = P} {Q = Q})

--------------------------------------------------------------------------------
-- Distributivity over the coproduct

module _ {P Q R : Poly} where
  private
    +-◁-iso-fwd : (P + Q) ◁ R ⇒ P ◁ R + Q ◁ R
    +-◁-iso-fwd = Compose.+-◁-iso-fwd

    +-◁-iso-bwd : P ◁ R + Q ◁ R ⇒ (P + Q) ◁ R
    +-◁-iso-bwd = Compose.+-◁-iso-bwd

  +-◁-iso-base-fwd-bwd :
      (x
       : Σ (P .Base ⊎ Q .Base)
         (λ p-base → (P + Q) .Fiber p-base → R .Base)) →
      +-◁-iso-bwd .map-base (+-◁-iso-fwd .map-base x) ≡ x
  +-◁-iso-base-fwd-bwd (inl p-base , f) = refl
  +-◁-iso-base-fwd-bwd (inr x , g) = refl

  +-◁-iso-fiber-fwd-bwd :
      (a
       : Σ (P .Base ⊎ Q .Base)
         (λ p-base → (P + Q) .Fiber p-base → R .Base)) →
      PathP
      (λ z →
         Σ ((P + Q) .Fiber (+-◁-iso-base-fwd-bwd a z .fst))
         (λ pfib → R .Fiber (+-◁-iso-base-fwd-bwd a z .snd pfib)) →
         Σ ((P + Q) .Fiber (a .fst)) (λ pfib → R .Fiber (a .snd pfib)))
      (λ r-fib →
         +-◁-iso-fwd .map-fiber a
         (map-fiber +-◁-iso-bwd (map-base +-◁-iso-fwd a) r-fib))
      (λ fiber → fiber)
  +-◁-iso-fiber-fwd-bwd (inl p-base , f) = refl
  +-◁-iso-fiber-fwd-bwd (inr q-base , g) = refl

  +-◁-iso-base-bwd-fwd :
    (x
     : Σ (P .Base) (λ p-base → P .Fiber p-base → R .Base) ⊎
       Σ (Q .Base) (λ p-base → Q .Fiber p-base → R .Base)) →
    +-◁-iso-fwd .map-base (+-◁-iso-bwd .map-base x) ≡ x
  +-◁-iso-base-bwd-fwd (inl (p-base , f)) = refl
  +-◁-iso-base-bwd-fwd (inr (q-base , g)) = refl

  +-◁-iso-fiber-bwd-fwd :
    (a
     : Σ (P .Base) (λ p-base → P .Fiber p-base → R .Base) ⊎
       Σ (Q .Base) (λ p-base → Q .Fiber p-base → R .Base)) →
    PathP
    (λ z →
       (P ◁ R + Q ◁ R) .Fiber (+-◁-iso-base-bwd-fwd a z) →
       (P ◁ R + Q ◁ R) .Fiber a)
    (λ r-fib →
       +-◁-iso-bwd .map-fiber a
       (map-fiber +-◁-iso-fwd (map-base +-◁-iso-bwd a) r-fib))
    (λ fiber → fiber)
  +-◁-iso-fiber-bwd-fwd (inl (p-base , f)) = refl
  +-◁-iso-fiber-bwd-fwd (inr (q-base , g)) = refl

  +-◁-iso : ((P + Q) ◁ R) ≅ₚ ((P ◁ R) + (Q ◁ R))
  +-◁-iso .fwd = +-◁-iso-fwd
  +-◁-iso .bwd = +-◁-iso-bwd
  +-◁-iso .fwd-bwd = ⇒-path (funext +-◁-iso-base-fwd-bwd) (funextP +-◁-iso-fiber-fwd-bwd)
  +-◁-iso .bwd-fwd = ⇒-path (funext +-◁-iso-base-bwd-fwd) (funextP +-◁-iso-fiber-bwd-fwd)

--------------------------------------------------------------------------------
-- Distributivity over the product

module _ {P Q R : Poly} where
  private
    ×-◁-iso-fwd : (P ×ₚ Q) ◁ R ⇒ P ◁ R ×ₚ Q ◁ R
    ×-◁-iso-fwd = Compose.×-◁-iso-fwd

    ×-◁-iso-bwd : P ◁ R ×ₚ Q ◁ R ⇒ (P ×ₚ Q) ◁ R
    ×-◁-iso-bwd = Compose.×-◁-iso-bwd

  ×-◁-iso-base-fwd-bwd :
      (x
       : Σ-syntax (P .Base × Q .Base)
         (λ p-base →
            P .Fiber (p-base .fst) ⊎ Q .Fiber (p-base .snd) → R .Base)) →
      (×-◁-iso-bwd .map-base ∘ ×-◁-iso-fwd .map-base) x ≡ x
  ×-◁-iso-base-fwd-bwd ((p-base , q-base) , f) = Σ-pathp refl (funext λ { (inl p-fib) → refl ; (inr q-fib) → refl })

  ×-◁-iso-fiber-fwd-bwd-split :
      (a
       : Σ-syntax (P .Base × Q .Base)
         (λ p-base →
            P .Fiber (p-base .fst) ⊎ Q .Fiber (p-base .snd) → R .Base)) →
      (s : P .Fiber (a .fst .fst) ⊎ Q .Fiber (a .fst .snd)) →
      PathP
        (λ z →
           R .Fiber (funext ×-◁-iso-base-fwd-bwd z a .snd s) →
           Σ-syntax (P .Fiber (a .fst .fst) ⊎ Q .Fiber (a .fst .snd))
           (λ pfib → R .Fiber (a .snd pfib)))
        (λ r-fib →
           ×-◁-iso-fwd .map-fiber ((a .fst .fst , a .fst .snd) , a .snd)
           (map-fiber ×-◁-iso-bwd
             ((a .fst .fst , (λ p-fib → a .snd (inl p-fib))) ,
              a .fst .snd , (λ q-fib → a .snd (inr q-fib)))
             (s , r-fib)))
        (λ fiber → (s , fiber))
  ×-◁-iso-fiber-fwd-bwd-split ((p-base , q-base) , f) (inl p-fib) = refl
  ×-◁-iso-fiber-fwd-bwd-split ((p-base , q-base) , f) (inr q-fib) = refl

  ×-◁-iso-fiber-fwd-bwd :
      (a
       : Σ-syntax (P .Base × Q .Base)
         (λ p-base →
            P .Fiber (p-base .fst) ⊎ Q .Fiber (p-base .snd) → R .Base)) →
      PathP
      (λ z →
         Σ-syntax
         (P .Fiber (funext ×-◁-iso-base-fwd-bwd z a .fst .fst) ⊎
          Q .Fiber (funext ×-◁-iso-base-fwd-bwd z a .fst .snd))
         (λ pfib → R .Fiber (funext ×-◁-iso-base-fwd-bwd z a .snd pfib)) →
         Σ-syntax (P .Fiber (a .fst .fst) ⊎ Q .Fiber (a .fst .snd))
         (λ pfib → R .Fiber (a .snd pfib)))
      (λ r-fib →
         ×-◁-iso-fwd .map-fiber a
         (map-fiber ×-◁-iso-bwd
          ((a .fst .fst , (λ p-fib → a .snd (inl p-fib))) ,
           a .fst .snd , (λ q-fib → a .snd (inr q-fib)))
          r-fib))
      (λ fiber → fiber)
  ×-◁-iso-fiber-fwd-bwd ((p-base , q-base) , f) i (pq-fib , r-fib) = ×-◁-iso-fiber-fwd-bwd-split ((p-base , q-base) , f) pq-fib i r-fib

  ×-◁-iso-base-bwd-fwd :
      (a
       : Σ-syntax (P .Base) (λ p-base → P .Fiber p-base → R .Base) ×
         Σ-syntax (Q .Base) (λ p-base → Q .Fiber p-base → R .Base)) →
      (×-◁-iso-fwd .map-base ∘ ×-◁-iso-bwd .map-base) a ≡ a
  ×-◁-iso-base-bwd-fwd ((p-base , p-fib) , q-base , q-fib) = refl

  ×-◁-iso-fiber-bwd-fwd :
      (x
       : Σ-syntax (P .Base) (λ p-base → P .Fiber p-base → R .Base) ×
         Σ-syntax (Q .Base) (λ p-base → Q .Fiber p-base → R .Base)) →
      Path (((P ◁ R) ×ₚ (Q ◁ R)) .Fiber x → ((P ◁ R) ×ₚ (Q ◁ R)) .Fiber x)
      (λ r-fib →
         ×-◁-iso-bwd .map-fiber x
         (map-fiber ×-◁-iso-fwd (×-◁-iso-bwd .map-base x) r-fib))
      (λ fiber → fiber)
  ×-◁-iso-fiber-bwd-fwd ((p-base , p-fib) , q-base , q-fib) i (inl x) = inl x
  ×-◁-iso-fiber-bwd-fwd ((p-base , p-fib) , q-base , q-fib) i (inr x) = inr x

  ×-◁-iso : ((P ×ₚ Q) ◁ R) ≅ₚ ((P ◁ R) ×ₚ (Q ◁ R))
  ×-◁-iso .fwd = ×-◁-iso-fwd
  ×-◁-iso .bwd = ×-◁-iso-bwd
  ×-◁-iso .fwd-bwd = ⇒-path (funext ×-◁-iso-base-fwd-bwd) (funextP ×-◁-iso-fiber-fwd-bwd)
  ×-◁-iso .bwd-fwd = ⇒-path (funextP ×-◁-iso-base-bwd-fwd) (funext ×-◁-iso-fiber-bwd-fwd)
