module Poly.Monoidal.Compose where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Category.Bifunctor
open import Poly.Prelude
open import Poly.Prelude.Fin
open import Poly.Functor
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Map.Iso

--------------------------------------------------------------------------------

-- | P ◁ Q
-- Composition of Polyonomial Functors
--
-- Σ[i : p(1)] Π[d : p[i]] Σ[j : q(i)] Π[e :q[j]] y
--
-- 𝟙y^𝟚 ◁ X ≡ 𝟙X^𝟚
infixr 27 _◁_
_◁_ : Poly → Poly → Poly
(P ◁ Q) .Base = Σ[ p-base ∈ P .Base ] (P .Fiber p-base → Q .Base)
(P ◁ Q) .Fiber  (pbase , f) =  Σ[ pfib ∈ P .Fiber pbase ] Q .Fiber (f pfib)

bifunctor-◁ : Bifunctor (_◁_)
bifunctor-◁ .bimap p⇒q r⇒z .map-base (p-base , p-fib→r-base) = (map-base p⇒q p-base) , λ q-fib → map-base r⇒z (p-fib→r-base (map-fiber p⇒q p-base q-fib))
bifunctor-◁ .bimap p⇒q r⇒z .map-fiber (p-base , p-fib→r-base) (q-fib , z-fib) = map-fiber p⇒q p-base q-fib , map-fiber r⇒z (p-fib→r-base (map-fiber p⇒q p-base q-fib)) z-fib
bifunctor-◁ .identity = ⇒-path refl refl
bifunctor-◁ .composition = ⇒-path refl refl

open Bifunctor bifunctor-◁ public
  hiding (identity; composition)
  renaming (bimap to infixr 45 _◁⇒_; first to ◁-first; second to ◁-second)

open Bifunctor bifunctor-◁ public
  using ()
  renaming (bimap to ◁-bimap)

◁-split-l : {P : Poly} → P ⇒ P ◁ P
◁-split-l .map-base pbase = pbase , λ f → pbase
◁-split-l .map-fiber pbase (pfib₁ , pfib₂) = pfib₁

◁-split-r : {P : Poly} → P ⇒ P ◁ P
◁-split-r .map-base pbase = pbase , λ f → pbase
◁-split-r .map-fiber pbase (pfib₁ , pfib₂) = pfib₂

◁-unit-l : {P : Poly} → P ≅ₚ (𝕐 ◁ P)
map-base (fwd ◁-unit-l) p-base = tt , λ _ → p-base
map-fiber (fwd ◁-unit-l) p-base = snd
map-base (bwd ◁-unit-l) (tt , f) = f tt
map-fiber (bwd ◁-unit-l) p-base p-fib = tt , p-fib
fwd-bwd ◁-unit-l = ⇒-path refl refl
bwd-fwd ◁-unit-l = ⇒-path refl refl

◁-unit-r : {P : Poly} → P ≅ₚ (P ◁ 𝕐)
map-base (fwd ◁-unit-r) p-base = p-base , λ _ → tt
map-fiber (fwd ◁-unit-r) p-base = fst
map-base (bwd ◁-unit-r) = fst
map-fiber (bwd ◁-unit-r) p-base p-fib = p-fib , tt
fwd-bwd ◁-unit-r = ⇒-path refl refl
bwd-fwd ◁-unit-r = ⇒-path refl refl

module _ {P Q R : Poly} where
  +-◁-iso-fwd : (P + Q) ◁ R ⇒ P ◁ R + Q ◁ R
  +-◁-iso-fwd .map-base (inl p-base , f) = inl (p-base , f)
  +-◁-iso-fwd .map-base (inr q-base , g) = inr (q-base , g)
  +-◁-iso-fwd .map-fiber (inl p-base , f) (p-fib , r-fib) = p-fib , r-fib
  +-◁-iso-fwd .map-fiber (inr q-base , g) (q-fib , r-fib) = q-fib , r-fib

  +-◁-iso-bwd : P ◁ R + Q ◁ R ⇒ (P + Q) ◁ R
  +-◁-iso-bwd .map-base (inl (p-base , f)) = (inl p-base , f)
  +-◁-iso-bwd .map-base (inr (q-base , g)) = (inr q-base , g)
  +-◁-iso-bwd .map-fiber (inl (p-base , f)) (p-fib , r-fib) = p-fib , r-fib
  +-◁-iso-bwd .map-fiber (inr (q-base , g)) (q-fib , r-fib) = q-fib , r-fib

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

module _ {P Q R : Poly} where
  ×-◁-iso-fwd : (P ×ₚ Q) ◁ R ⇒ P ◁ R ×ₚ Q ◁ R
  ×-◁-iso-fwd .map-base ((p-base , q-base) , f) = (p-base , λ p-fib → f (inl p-fib)) , q-base , (λ q-fib → f (inr q-fib))
  ×-◁-iso-fwd .map-fiber (p-base , q-base) (inl (p-fib , r-fib)) = inl p-fib , r-fib
  ×-◁-iso-fwd .map-fiber (p-base , q-base) (inr (q-fib , r-fib)) = (inr q-fib) , r-fib

  ×-◁-iso-bwd : P ◁ R ×ₚ Q ◁ R ⇒ (P ×ₚ Q) ◁ R
  ×-◁-iso-bwd .map-base ((p-base , f) , q-base , g) = (p-base , q-base) , λ { (inl p-fib) → f p-fib ; (inr q-fib) → g q-fib}
  ×-◁-iso-bwd .map-fiber ((p-base , f) , q-base , g) (inl p-fib , r-fib) = inl (p-fib , r-fib)
  ×-◁-iso-bwd .map-fiber ((p-base , f) , q-base , g) (inr q-fib , r-fib) = inr (q-fib , r-fib)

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

-- | The functor of a composite of polynomials is the composite of their functors.
⟦⟧-◁ : ∀{P Q : Poly} {X : Type} → ⟦ P ◁ Q ⟧ X ≃ (⟦ P ⟧ ∘ ⟦ Q ⟧) X
⟦⟧-◁ .fst ((p-base , f) , fib) = p-base , λ p-fib → (f p-fib) , λ q-fib → fib (p-fib , q-fib)
⟦⟧-◁ .snd =
  is-iso→is-equiv
    (iso
      (λ { (p-base , f) → (p-base , λ p-fib →  f p-fib .fst) , λ { (p-fib , q-fib) → f p-fib .snd q-fib } })
      (λ x → refl)
      λ x → refl)

-- | The functor of a composite of polynomials is the composite of their functors, as a path.
⟦⟧-◁-path : ∀{P Q : Poly} → ⟦ P ◁ Q ⟧ ≡ ⟦ P ⟧ ∘ ⟦ Q ⟧
⟦⟧-◁-path {P = P} {Q = Q} = funext λ X → ua (⟦⟧-◁ {P = P} {Q = Q})

pow-◁ : Nat → Poly → Poly
pow-◁ zero p = 𝕐
pow-◁ (suc n) p = p ◁ pow-◁ n p

pow-◁⇒ : ∀{P Q : Poly} → (n : Nat) → P ⇒ Q → (pow-◁ n P) ⇒ (pow-◁ n Q)
pow-◁⇒ zero p⇒q = idₚ
pow-◁⇒ (suc n) p⇒q = p⇒q ◁⇒ pow-◁⇒ n p⇒q

◁-assocₗ : ∀{P Q R : Poly} → P ◁ (Q ◁ R) ⇒ (P ◁ Q) ◁ R
◁-assocₗ .map-base (p , qr) = (p , (λ a → let (q , r) = qr a in  q)) ,  λ (x , y) → let (q , r) = qr x in r y
◁-assocₗ .map-fiber (_ , _) ((p , q) , r) = p , (q , r)

◁-assocᵣ : ∀{P Q R : Poly} → (P ◁ Q) ◁ R ⇒ P ◁ (Q ◁ R)
◁-assocᵣ .map-base ((p , q) , r) = p , (λ x → (q x) , (λ y → r (x , y)))
◁-assocᵣ .map-fiber (_ , _) (p , q , r) = (p , q) , r

x²◁x³ : Poly
x²◁x³ = monomial (Fin 1) (Fin 2) ◁ monomial (Fin 1) (Fin 3)

x²◁x³' : Poly
Base x²◁x³' = Σ[ x²-base ∈ Fin 1 ] (Fin 2 → Fin 1)
Fiber x²◁x³' (x²-base , f) = Σ[ x²-fib ∈ Fin 2 ] (Fin 3)

record Comonoid-◁ (P : Poly) : Type where
  no-eta-equality
  field
    counit : P ⇒ 𝕐
    comultiply : P ⇒ P ◁ P

    left-counit : comultiply ⨟ₚ counit ◁⇒ idₚ ≡ ◁-unit-l .fwd
    right-counit : comultiply ⨟ₚ idₚ ◁⇒ counit ≡ ◁-unit-r .fwd
    coassociativity : comultiply ⨟ₚ idₚ ◁⇒ comultiply ≡ comultiply ⨟ₚ comultiply ◁⇒ idₚ ⨟ₚ ◁-assocᵣ
