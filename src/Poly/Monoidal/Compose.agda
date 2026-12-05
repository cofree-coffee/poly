module Poly.Monoidal.Compose where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly.Prelude.Fin
open import Poly
open import Poly.Functor
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Map.Iso
open import Poly.Functor.Set

open _≃₁_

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

infixr 45 _◁⇒_
_◁⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ◁ R ⇒ Q ◁ Z
(p⇒q ◁⇒ r⇒z) .map-base (p-base , p-fib→r-base) = (map-base p⇒q p-base) , λ q-fib → map-base r⇒z (p-fib→r-base (map-fiber p⇒q p-base q-fib))
(p⇒q ◁⇒ r⇒z) .map-fiber (p-base , p-fib→r-base) (q-fib , z-fib) = map-fiber p⇒q p-base q-fib , map-fiber r⇒z (p-fib→r-base (map-fiber p⇒q p-base q-fib)) z-fib

◁-split-l : {P : Poly} → P ⇒ P ◁ P
◁-split-l .map-base pbase = pbase , λ f → pbase
◁-split-l .map-fiber pbase (pfib₁ , pfib₂) = pfib₁

◁-split-r : {P : Poly} → P ⇒ P ◁ P
◁-split-r .map-base pbase = pbase , λ f → pbase
◁-split-r .map-fiber pbase (pfib₁ , pfib₂) = pfib₂

◁-unit-l : {P : Poly} → ProposedIso P (𝕐 ◁ P)
map-base (fwd ◁-unit-l) p-base = tt , λ _ → p-base
map-fiber (fwd ◁-unit-l) p-base = snd
map-base (bwd ◁-unit-l) (tt , f) = f tt
map-fiber (bwd ◁-unit-l) p-base p-fib = tt , p-fib

◁-unit-r : {P : Poly} → ProposedIso P (P ◁ 𝕐)
map-base (fwd ◁-unit-r) p-base = p-base , λ _ → tt
map-fiber (fwd ◁-unit-r) p-base = fst 
map-base (bwd ◁-unit-r) = fst
map-fiber (bwd ◁-unit-r) p-base p-fib = p-fib , tt

+-◁-iso : ∀{P Q R : Poly} → ProposedIso ((P + Q) ◁ R) ((P ◁ R) + (Q ◁ R))
map-base (fwd +-◁-iso) (inl p-base , f) = inl (p-base , f)
map-base (fwd +-◁-iso) (inr q-base , g) = inr (q-base , g)
map-fiber (fwd +-◁-iso) (inl p-base , f) (p-fib , r-fib) = p-fib , r-fib
map-fiber (fwd +-◁-iso) (inr q-base , g) (q-fib , r-fib) = q-fib , r-fib
map-base (bwd +-◁-iso) (inl (p-base , f)) = (inl p-base) , f
map-base (bwd +-◁-iso) (inr (q-base , g)) = (inr q-base) , g
map-fiber (bwd +-◁-iso) (inl (p-base , f)) (p-fib , r-fib) = p-fib , r-fib
map-fiber (bwd +-◁-iso) (inr (q-base , g)) (q-fib , r-fib) = q-fib , r-fib

×-◁-iso : ∀{P Q R : Poly} → ProposedIso ((P ×ₚ Q) ◁ R) ((P ◁ R) ×ₚ (Q ◁ R))
map-base (fwd ×-◁-iso) ((p-base , q-base) , f) = (p-base , λ p-fib → f (inl p-fib)) , q-base , λ q-fib → f (inr q-fib)
fst (map-fiber (fwd ×-◁-iso) ((p-base , q-base) , f) (inl (p-fib , r-fib))) = inl p-fib
fst (map-fiber (fwd ×-◁-iso) ((p-base , q-base) , f) (inr (q-fib , r-fib))) = inr q-fib
snd (map-fiber (fwd ×-◁-iso) ((p-base , q-base) , g) (inl (p-fib , r-fib))) = r-fib
snd (map-fiber (fwd ×-◁-iso) ((p-base , q-base) , g) (inr (q-fib , r-fib))) = r-fib
map-base (bwd ×-◁-iso) ((p-base , f) , q-base , g) = (p-base , q-base) , (λ { (inl p-fib) → f p-fib ; (inr q-fib) → g q-fib })
map-fiber (bwd ×-◁-iso) ((p-base , f) , q-base , g) (inl p-fib , r-fib) = inl (p-fib , r-fib)
map-fiber (bwd ×-◁-iso) ((p-base , f) , q-base , g) (inr q-fib , r-fib) = inr (q-fib , r-fib)

--| Functor composition with _◁_ is well behaved.
⟦⟧-◁ : ∀{P Q : Poly} → ⟦ P ◁ Q ⟧ ≃₁ ⟦ P ⟧ ∘ ⟦ Q ⟧
⟦⟧-◁ .to ((p-base , q-base) , f) = p-base , λ p-fib → q-base p-fib , λ q-fib → f (p-fib , q-fib)
⟦⟧-◁ .from (p-base , f) = (p-base , λ p-fib → fst (f p-fib)) , λ{ (p-fib , q-fib) → snd (f p-fib) q-fib }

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

-- 
x²◁x³ : Poly
x²◁x³ = monomial (Fin 1) (Fin 2) ◁ monomial (Fin 1) (Fin 3)

x²◁x³' : Poly
Base x²◁x³' = Σ[ x²-base ∈ Fin 1 ] (Fin 2 → Fin 1)
Fiber x²◁x³' (x²-base , f) = Σ[ x²-fib ∈ Fin 2 ] (Fin 3)

