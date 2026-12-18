module Poly.Monoidal.Compose where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Prelude
open import Poly.Prelude.Fin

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

--------------------------------------------------------------------------------
-- Functorial action

infixr 45 _◁⇒_
_◁⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ◁ R ⇒ Q ◁ Z
(p⇒q ◁⇒ r⇒z) .map-base (p-base , p-fib→r-base) = (map-base p⇒q p-base) , λ q-fib → map-base r⇒z (p-fib→r-base (map-fiber p⇒q p-base q-fib))
(p⇒q ◁⇒ r⇒z) .map-fiber (p-base , p-fib→r-base) (q-fib , z-fib) = map-fiber p⇒q p-base q-fib , map-fiber r⇒z (p-fib→r-base (map-fiber p⇒q p-base q-fib)) z-fib

◁-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ◁ R ⇒ Q ◁ Z
◁-bimap = _◁⇒_

◁-first : ∀{P Q R : Poly} → P ⇒ Q → P ◁ R ⇒ Q ◁ R
◁-first f = f ◁⇒ idₚ

◁-second : ∀{P Q R : Poly} → P ⇒ Q → R ◁ P ⇒ R ◁ Q
◁-second f = idₚ ◁⇒ f

--------------------------------------------------------------------------------
-- Unitors and associator

◁-unit-l : {P : Poly} → P ≅ₚ (𝕐 ◁ P)
◁-unit-l .fwd .map-base p-base = tt , λ _ → p-base
◁-unit-l .fwd .map-fiber p-base = snd
◁-unit-l .bwd .map-base (tt , f) = f tt
◁-unit-l .bwd .map-fiber p-base p-fib = tt , p-fib
◁-unit-l .fwd-bwd = ⇒-path refl refl
◁-unit-l .bwd-fwd = ⇒-path refl refl

◁-unit-r : {P : Poly} → P ≅ₚ (P ◁ 𝕐)
◁-unit-r .fwd .map-base p-base = p-base , λ _ → tt
◁-unit-r .fwd .map-fiber p-base = fst
◁-unit-r .bwd .map-base = fst
◁-unit-r .bwd .map-fiber p-base p-fib = p-fib , tt
◁-unit-r .fwd-bwd = ⇒-path refl refl
◁-unit-r .bwd-fwd = ⇒-path refl refl

◁-assoc : ∀{P Q R : Poly} → P ◁ (Q ◁ R) ≅ₚ (P ◁ Q) ◁ R
◁-assoc .fwd .map-base (p , qr) = (p , (λ a → let (q , r) = qr a in  q)) ,  λ (x , y) → let (q , r) = qr x in r y
◁-assoc .fwd .map-fiber (_ , _) ((p , q) , r) = p , (q , r)
◁-assoc .bwd .map-base ((p , q) , r) = p , (λ x → (q x) , (λ y → r (x , y)))
◁-assoc .bwd .map-fiber (_ , _) (p , q , r) = (p , q) , r
◁-assoc .fwd-bwd = ⇒-path refl refl
◁-assoc .bwd-fwd = ⇒-path refl refl

--------------------------------------------------------------------------------
-- Diagonals

◁-split-l : {P : Poly} → P ⇒ P ◁ P
◁-split-l .map-base pbase = pbase , λ f → pbase
◁-split-l .map-fiber pbase (pfib₁ , pfib₂) = pfib₁

◁-split-r : {P : Poly} → P ⇒ P ◁ P
◁-split-r .map-base pbase = pbase , λ f → pbase
◁-split-r .map-fiber pbase (pfib₁ , pfib₂) = pfib₂

--------------------------------------------------------------------------------
-- Distributivity over the coproduct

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

--------------------------------------------------------------------------------
-- Distributivity over the product

module _ {P Q R : Poly} where
  ×-◁-iso-fwd : (P ×ₚ Q) ◁ R ⇒ P ◁ R ×ₚ Q ◁ R
  ×-◁-iso-fwd .map-base ((p-base , q-base) , f) = (p-base , λ p-fib → f (inl p-fib)) , q-base , (λ q-fib → f (inr q-fib))
  ×-◁-iso-fwd .map-fiber (p-base , q-base) (inl (p-fib , r-fib)) = inl p-fib , r-fib
  ×-◁-iso-fwd .map-fiber (p-base , q-base) (inr (q-fib , r-fib)) = (inr q-fib) , r-fib

  ×-◁-iso-bwd : P ◁ R ×ₚ Q ◁ R ⇒ (P ×ₚ Q) ◁ R
  ×-◁-iso-bwd .map-base ((p-base , f) , q-base , g) = (p-base , q-base) , λ { (inl p-fib) → f p-fib ; (inr q-fib) → g q-fib}
  ×-◁-iso-bwd .map-fiber ((p-base , f) , q-base , g) (inl p-fib , r-fib) = inl (p-fib , r-fib)
  ×-◁-iso-bwd .map-fiber ((p-base , f) , q-base , g) (inr q-fib , r-fib) = inr (q-fib , r-fib)

--------------------------------------------------------------------------------
-- Extension

-- | The functor of a composite of polynomials is the composite of their functors.
⟦⟧-◁ : ∀{P Q : Poly} {X : Type} → ⟦ P ◁ Q ⟧ X ≃ (⟦ P ⟧ ∘ ⟦ Q ⟧) X
⟦⟧-◁ .fst ((p-base , f) , fib) = p-base , λ p-fib → (f p-fib) , λ q-fib → fib (p-fib , q-fib)
⟦⟧-◁ .snd =
  is-iso→is-equiv
    (iso
      (λ { (p-base , f) → (p-base , λ p-fib →  f p-fib .fst) , λ { (p-fib , q-fib) → f p-fib .snd q-fib } })
      (λ x → refl)
      λ x → refl)

--------------------------------------------------------------------------------
-- Powers

pow-◁ : Nat → Poly → Poly
pow-◁ zero p = 𝕐
pow-◁ (suc n) p = p ◁ pow-◁ n p

pow-◁⇒ : ∀{P Q : Poly} → (n : Nat) → P ⇒ Q → (pow-◁ n P) ⇒ (pow-◁ n Q)
pow-◁⇒ zero p⇒q = idₚ
pow-◁⇒ (suc n) p⇒q = p⇒q ◁⇒ pow-◁⇒ n p⇒q

--------------------------------------------------------------------------------
-- Comonoids

record Comonoid-◁ (P : Poly) : Type where
  no-eta-equality
  field
    counit : P ⇒ 𝕐
    comultiply : P ⇒ P ◁ P

    left-counit : comultiply ⨟ₚ counit ◁⇒ idₚ ≡ ◁-unit-l .fwd
    right-counit : comultiply ⨟ₚ idₚ ◁⇒ counit ≡ ◁-unit-r .fwd
    coassociativity : comultiply ⨟ₚ idₚ ◁⇒ comultiply ≡ comultiply ⨟ₚ comultiply ◁⇒ idₚ ⨟ₚ ◁-assoc .bwd

--------------------------------------------------------------------------------
-- Examples

x²◁x³ : Poly
x²◁x³ = monomial (Fin 1) (Fin 2) ◁ monomial (Fin 1) (Fin 3)

x²◁x³' : Poly
x²◁x³' .Base = Σ[ x²-base ∈ Fin 1 ] (Fin 2 → Fin 1)
x²◁x³' .Fiber (x²-base , f) = Σ[ x²-fib ∈ Fin 2 ] (Fin 3)
