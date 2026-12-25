module Poly.Monoidal.These.Base where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product
open import Poly.Monoidal.Tensor
open import Poly.Map.Iso
open import Poly.Prelude

--------------------------------------------------------------------------------
-- _⋎_

-- | P ⋎ Q
--
-- P ⋎ Q ≔ P + (P ⊗ Q) + Q
infixr 22 _⋎_
_⋎_ :  Poly → Poly → Poly
P ⋎ Q = P + (P ⊗ Q) + Q

infixr 45 _⋎⇒_
_⋎⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⋎ R ⇒ Q ⋎ Z
(p⇒q ⋎⇒ r⇒z) .map-base (inl p-base) = inl (p⇒q .map-base p-base)
(p⇒q ⋎⇒ r⇒z) .map-base (inr (inl (p-base , r-base))) = inr (inl ((p⇒q .map-base p-base) , (r⇒z .map-base r-base)))
(p⇒q ⋎⇒ r⇒z) .map-base (inr (inr r-base)) = inr (inr (r⇒z .map-base r-base))
(p⇒q ⋎⇒ r⇒z) .map-fiber (inl p-base) fib = p⇒q .map-fiber p-base fib
(p⇒q ⋎⇒ r⇒z) .map-fiber (inr (inr r-base)) fib = r⇒z .map-fiber r-base fib
(p⇒q ⋎⇒ r⇒z) .map-fiber (inr (inl (p-base , r-base))) (q-fib , z-fib) = p⇒q .map-fiber p-base q-fib , r⇒z .map-fiber r-base z-fib

⋎-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⋎ R ⇒ Q ⋎ Z
⋎-bimap = _⋎⇒_

⋎-first : ∀{P Q R : Poly} → P ⇒ R → P ⋎ Q ⇒ R ⋎ Q
⋎-first f = ⋎-bimap f idₚ

⋎-second : ∀{P Q R : Poly} → Q ⇒ R → P ⋎ Q ⇒ P ⋎ R
⋎-second f = ⋎-bimap idₚ f

-- | _⋎_ This Inclusion
This : ∀{P Q : Poly} → P ⇒ (P ⋎ Q)
This .map-base p-base = inl p-base
This .map-fiber p-base = id

-- | _⋎_ That Inclusion
That : ∀{P Q : Poly} → Q ⇒ (P ⋎ Q)
That .map-base q-base = inr (inr q-base)
That .map-fiber q-base = id

-- | _⋎_ These Inclusion
These : ∀{P Q : Poly} → (P ⊗ Q) ⇒ (P ⋎ Q)
These .map-base bases = inr (inl bases)
These .map-fiber bases = id

-- | _⋎_ Eliminator
theseₚ : ∀{P Q R : Poly} → P ⇒ R → Q ⇒ R → (P ⊗ Q) ⇒ R → (P ⋎ Q) ⇒ R
theseₚ p⇒r q⇒r pq⇒r .map-base  (inl p-base) = map-base p⇒r p-base
theseₚ p⇒r q⇒r pq⇒r .map-base (inr (inl bases)) = map-base pq⇒r bases
theseₚ p⇒r q⇒r pq⇒r .map-base (inr (inr q-base)) = map-base q⇒r q-base
theseₚ p⇒r q⇒r pq⇒r .map-fiber (inl p-base) fiber = map-fiber p⇒r p-base fiber
theseₚ p⇒r q⇒r pq⇒r .map-fiber (inr (inl bases)) fiber = map-fiber pq⇒r bases fiber
theseₚ p⇒r q⇒r pq⇒r .map-fiber (inr (inr q-base)) fiber = map-fiber q⇒r q-base fiber

⋎-unitor-l : ∀{P : Poly} → 𝟘 ⋎ P ≅ₚ P
⋎-unitor-l .fwd .map-base (inr (inr p-base)) = p-base
⋎-unitor-l .fwd .map-fiber (inr (inr p-base)) p-fib = p-fib
⋎-unitor-l .bwd .map-base p-base = inr (inr p-base)
⋎-unitor-l .bwd .map-fiber p-base p-fib = p-fib
⋎-unitor-l .fwd-bwd = ⇒-path (funext (⊎-elim (λ ()) (⊎-elim (λ ()) λ y → refl))) (funextP (⊎-elim (λ ()) (⊎-elim (λ ()) (λ y → refl))))
⋎-unitor-l .bwd-fwd = ⇒-path refl refl

⋎-unitor-r : ∀{P : Poly} → P ⋎ 𝟘 ≅ₚ P
⋎-unitor-r .fwd .map-base (inl p-base) = p-base
⋎-unitor-r .fwd .map-base (inr (inl (p-base , ())))
⋎-unitor-r .fwd .map-base (inr (inr ()))
⋎-unitor-r .fwd .map-fiber (inl p-base) p-fib = p-fib
⋎-unitor-r .fwd .map-fiber (inr (inl (p-base , ())))
⋎-unitor-r .fwd .map-fiber (inr (inr ()))
⋎-unitor-r .bwd .map-base p-base = inl p-base
⋎-unitor-r .bwd .map-fiber p-base p-fib = p-fib
⋎-unitor-r .fwd-bwd = ⇒-path (funext (⊎-elim (λ y → refl) (⊎-elim (λ ()) (λ ())))) (funextP (⊎-elim (λ y → refl) (⊎-elim (λ ()) (λ ()))))
⋎-unitor-r .bwd-fwd = ⇒-path refl refl

⋎-assoc : ∀{P Q R : Poly} → P ⋎ (Q ⋎ R) ≅ₚ (P ⋎ Q) ⋎ R
⋎-assoc .fwd .map-base (inl p-base) = inl (inl p-base)
⋎-assoc .fwd .map-base (inr (inl (p-base , inl q-base))) = inl (inr (inl (p-base , q-base)))
⋎-assoc .fwd .map-base (inr (inl (p-base , inr (inl (q-base , r-base))))) = inr (inl (inr (inl (p-base , q-base)) , r-base))
⋎-assoc .fwd .map-base (inr (inl (p-base , inr (inr r-base)))) = inr (inl (inl p-base , r-base))
⋎-assoc .fwd .map-base (inr (inr (inl q-base))) = inl (inr (inr q-base))
⋎-assoc .fwd .map-base (inr (inr (inr (inl (q-base , r-base))))) = inr (inl (inr (inr q-base) , r-base))
⋎-assoc .fwd .map-base (inr (inr (inr (inr r-base)))) = inr (inr r-base)
⋎-assoc .fwd .map-fiber (inl p-base) fib = fib
⋎-assoc .fwd .map-fiber (inr (inl (p-base , inl q-base))) fib = fib
⋎-assoc {P} {Q} {R} .fwd .map-fiber (inr (inl (p-base , inr (inl (q-base , r-base))))) fib = ⊗-assoc {P} {Q} {R} .fwd .map-fiber (p-base , q-base , r-base) fib
⋎-assoc .fwd .map-fiber (inr (inl (p-base , inr (inr r-base)))) fib = fib
⋎-assoc .fwd .map-fiber (inr (inr (inl q-base))) fib = fib
⋎-assoc .fwd .map-fiber (inr (inr (inr (inl (q-base , r-base))))) fib = fib
⋎-assoc .fwd .map-fiber (inr (inr (inr (inr r-base)))) fib = fib
⋎-assoc .bwd .map-base (inl (inl p-base)) = inl p-base
⋎-assoc .bwd .map-base (inl (inr (inl (p-base , q-base)))) = inr (inl (p-base , inl q-base))
⋎-assoc .bwd .map-base (inl (inr (inr q-base))) = inr (inr (inl q-base))
⋎-assoc .bwd .map-base (inr (inl (inl p-base , r-base))) = inr (inl (p-base , inr (inr r-base)))
⋎-assoc .bwd .map-base (inr (inl (inr (inl (p-base , q-base)) , r-base))) = inr (inl (p-base , inr (inl (q-base , r-base))))
⋎-assoc .bwd .map-base (inr (inl (inr (inr q-base) , r-base))) = inr (inr (inr (inl (q-base , r-base))))
⋎-assoc .bwd .map-base (inr (inr r-base)) = inr (inr (inr (inr r-base)))
⋎-assoc .bwd .map-fiber (inl (inl p-base)) fib = fib
⋎-assoc .bwd .map-fiber (inl (inr (inl (p-base , q-base)))) fib = fib
⋎-assoc .bwd .map-fiber (inl (inr (inr q-base))) fib = fib
⋎-assoc .bwd .map-fiber (inr (inl (inl p-base , r-base))) fib = fib
⋎-assoc {P} {Q} {R} .bwd .map-fiber (inr (inl (inr (inl (p-base , q-base)) , r-base))) fib = ⊗-assoc {P} {Q} {R} .bwd .map-fiber ((p-base , q-base) , r-base) fib
⋎-assoc .bwd .map-fiber (inr (inl (inr (inr q-base) , r-base))) fib = fib
⋎-assoc .bwd .map-fiber (inr (inr r-base)) fib = fib
⋎-assoc {P} {Q} {R} .fwd-bwd = ⇒-path
  (funext
    (⊎-elim (λ p-base → refl)
    (⊎-elim (×-⊎-elim (λ p-base q-base → refl) (λ p-base → ⊎-elim (λ bases → refl) (λ r-base → refl)))
    (⊎-elim (λ q-base → refl) (⊎-elim (λ bases → refl) (λ r-base → refl))))))
  (funextP
    (⊎-elim (λ p-base → refl)
    (⊎-elim (×-⊎-elim (λ p-base q-base → refl) (λ p-base → ⊎-elim (λ bases → ap (λ f → f .map-fiber (p-base , bases)) (⊗-assoc {P} {Q} {R} .fwd-bwd)) (λ r-base → refl)))
    (⊎-elim (λ q-base → refl) (⊎-elim (λ bases → refl) (λ r-base → refl))))))
⋎-assoc {P} {Q} {R} .bwd-fwd = ⇒-path
  (funext
    (⊎-elim (⊎-elim (λ p-base → refl) (⊎-elim (λ bases → refl) (λ q-base → refl)))
    (⊎-elim (⊎-×-elim (λ r-base p-base → refl) (λ r-base → ⊎-elim (λ bases → refl) (λ q-base → refl)))
    (λ r-base → refl))))
  (funextP
    (⊎-elim (⊎-elim (λ p-base → refl) (⊎-elim (λ bases → refl) (λ q-base → refl)))
    (⊎-elim (⊎-×-elim (λ r-base p-base → refl) (λ r-base → ⊎-elim (λ bases → ap (λ f → f .map-fiber (bases , r-base)) (⊗-assoc {P} {Q} {R} .bwd-fwd)) (λ q-base → refl)))
    (λ r-base → refl))))

--------------------------------------------------------------------------------
-- _Ⓥ_

-- | P Ⓥ Q
--
-- Σ[ (i , j) ∈ P .Base × Q . Base] x^(aᵢ Ⓥ bⱼ)
infixr 26 _Ⓥ_
_Ⓥ_ : Poly → Poly → Poly
(P Ⓥ Q) .Base = P .Base × Q .Base
(P Ⓥ Q) .Fiber = λ where
  (p-base , q-base) →  Fiber P p-base ⊎ (Fiber P p-base × Fiber Q q-base) ⊎ Fiber Q q-base

infixr 45 _Ⓥ⇒_
_Ⓥ⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P Ⓥ R ⇒ Q Ⓥ Z
(p⇒q Ⓥ⇒ r⇒z) .map-base (p-base , r-base) = map-base p⇒q p-base , map-base r⇒z r-base
(p⇒q Ⓥ⇒ r⇒z) .map-fiber (p-base , r-base) (inl q-fib) = inl (map-fiber p⇒q p-base q-fib)
(p⇒q Ⓥ⇒ r⇒z) .map-fiber (p-base , r-base) (inr (inl (q-fib , z-fib))) = inr (inl ((map-fiber p⇒q p-base q-fib) , (map-fiber r⇒z r-base z-fib)))
(p⇒q Ⓥ⇒ r⇒z) .map-fiber (p-base , r-base) (inr (inr z-fib)) = inr (inr (map-fiber r⇒z r-base z-fib))

Ⓥ-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P Ⓥ R ⇒ Q Ⓥ Z
Ⓥ-bimap = _Ⓥ⇒_

Ⓥ-first : ∀{P Q R : Poly} → P ⇒ R → P Ⓥ Q ⇒ R Ⓥ Q
Ⓥ-first f = Ⓥ-bimap f idₚ

Ⓥ-second : ∀{P Q R : Poly} → Q ⇒ R → P Ⓥ Q ⇒ P Ⓥ R
Ⓥ-second f = Ⓥ-bimap idₚ f

Ⓥ-unitor-l : ∀{P : Poly} → 𝟙 Ⓥ P ≅ₚ P
Ⓥ-unitor-l .fwd .map-base (tt , p-base) = p-base
Ⓥ-unitor-l .fwd .map-fiber (tt , p-base) fib = inr (inr fib)
Ⓥ-unitor-l .bwd .map-base p-base = tt , p-base
Ⓥ-unitor-l .bwd .map-fiber p-base (inr (inr p-fib)) = p-fib
Ⓥ-unitor-l .fwd-bwd = ⇒-path (funext (λ x → refl)) (funextP (λ a → funextP (⊎-elim (λ ()) (⊎-elim (λ ()) (λ y → refl)))))
Ⓥ-unitor-l .bwd-fwd = ⇒-path (funext (λ x → refl)) (funext (λ x → refl))

Ⓥ-unitor-r : ∀{P : Poly} → P Ⓥ 𝟙 ≅ₚ P
Ⓥ-unitor-r .fwd .map-base (p-base , tt) = p-base
Ⓥ-unitor-r .fwd .map-fiber (p-base , tt) fib = inl fib
Ⓥ-unitor-r .bwd .map-base p-base = p-base , tt
Ⓥ-unitor-r .bwd .map-fiber p-base (inl p-fib) = p-fib
Ⓥ-unitor-r .bwd .map-fiber p-base (inr (inl ()))
Ⓥ-unitor-r .bwd .map-fiber p-base (inr (inr ()))
Ⓥ-unitor-r .fwd-bwd = ⇒-path refl (funext (λ x → funext (⊎-elim (λ y → refl) (⊎-elim (λ ()) λ ()))))
Ⓥ-unitor-r .bwd-fwd = ⇒-path refl (funext (λ x → refl))

Ⓥ-assoc : ∀{P Q R : Poly} → P Ⓥ (Q Ⓥ R) ≅ₚ (P Ⓥ Q) Ⓥ R
Ⓥ-assoc .fwd .map-base (p-base , (q-base , r-base)) = (p-base , q-base) , r-base
Ⓥ-assoc .fwd .map-fiber (p-base , q-base , r-base) (inl (inl p-fib)) = inl p-fib
Ⓥ-assoc .fwd .map-fiber (p-base , q-base , r-base) (inl (inr (inl (p-fib , q-fib)))) = inr (inl (p-fib , inl q-fib))
Ⓥ-assoc .fwd .map-fiber (p-base , q-base , r-base) (inl (inr (inr q-fib))) = inr (inr (inl q-fib))
Ⓥ-assoc .fwd .map-fiber (p-base , q-base , r-base) (inr (inl (inl p-fib , r-fib))) = inr (inl (p-fib , inr (inr r-fib)))
Ⓥ-assoc .fwd .map-fiber (p-base , q-base , r-base) (inr (inl (inr (inl (p-fib , q-fib)) , r-fib))) = inr (inl (p-fib , (inr (inl (q-fib , r-fib)))))
Ⓥ-assoc .fwd .map-fiber (p-base , q-base , r-base) (inr (inl (inr (inr q-fib) , r-fib))) = inr (inr (inr (inl (q-fib , r-fib))))
Ⓥ-assoc .fwd .map-fiber (p-base , q-base , r-base) (inr (inr r-fib)) = inr (inr (inr (inr r-fib)))
Ⓥ-assoc .bwd .map-base ((p-base , q-base) , r-base) = p-base , (q-base , r-base)
Ⓥ-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inl p-fib) = inl (inl p-fib)
Ⓥ-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inl (p-fib , inl q-fib))) = inl (inr (inl (p-fib , q-fib)))
Ⓥ-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inl (p-fib , inr (inl (q-fib , r-fib))))) = inr (inl ((inr (inl (p-fib , q-fib))) , r-fib))
Ⓥ-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inl (p-fib , inr (inr r-fib)))) = inr (inl (inl p-fib , r-fib))
Ⓥ-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inr (inl q-fib))) = inl (inr (inr q-fib))
Ⓥ-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inr (inr (inl (q-fib , r-fib))))) = inr (inl (inr (inr q-fib) , r-fib))
Ⓥ-assoc .bwd .map-fiber ((p-base , q-base) , r-base) (inr (inr (inr (inr r-fib)))) = inr (inr r-fib)
Ⓥ-assoc .fwd-bwd = ⇒-path refl (funext (λ base → funext
  (⊎-elim (λ p-fib → refl)
  (⊎-elim (×-⊎-elim (λ p-fib q-fib → refl) (λ p-fib → ⊎-elim (λ fibs → refl) (λ r-fib → refl)))
  (⊎-elim (λ q-fib → refl) (⊎-elim (λ fibs → refl) (λ r-fib → refl)))))))
Ⓥ-assoc .bwd-fwd = ⇒-path refl (funext (λ base → funext
  (⊎-elim (⊎-elim (λ p-fib → refl) (⊎-elim (λ fibs → refl) (λ q-fib → refl)))
  (⊎-elim (⊎-×-elim (λ r-fib p-fib → refl) (λ r-fib → ⊎-elim (λ fibs → refl) (λ q-fib → refl)))
  (λ r-fib → refl)))))

--------------------------------------------------------------------------------
-- _⊘_

-- | P ⊘ Q
--
-- P ⊘ Q ≔ P + (P ×ₚ Q) + Q
infixr 22 _⊘_
_⊘_ : Poly → Poly → Poly
P ⊘ Q = P + (P ×ₚ Q) + Q

infixr 45 _⊘⇒_
_⊘⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊘ R ⇒ Q ⊘ Z
(p⇒q ⊘⇒ r⇒z) .map-base (inl p-base) = inl (p⇒q .map-base p-base)
(p⇒q ⊘⇒ r⇒z) .map-base (inr (inl (p-base , r-base))) = inr (inl ((p⇒q .map-base p-base) , (r⇒z .map-base r-base)))
(p⇒q ⊘⇒ r⇒z) .map-base (inr (inr r-base)) = inr (inr (r⇒z .map-base r-base))
(p⇒q ⊘⇒ r⇒z) .map-fiber (inl p-base) fib = p⇒q .map-fiber p-base fib
(p⇒q ⊘⇒ r⇒z) .map-fiber (inr (inr r-base)) z-fib = r⇒z .map-fiber r-base z-fib
(p⇒q ⊘⇒ r⇒z) .map-fiber (inr (inl (p-base , r-base))) (inl q-fib) = inl (p⇒q .map-fiber p-base q-fib)
(p⇒q ⊘⇒ r⇒z) .map-fiber (inr (inl (p-base , r-base))) (inr z-fib) = inr (r⇒z .map-fiber r-base z-fib)

⊘-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊘ R ⇒ Q ⊘ Z
⊘-bimap = _⊘⇒_

⊘-first : ∀{P Q R : Poly} → P ⇒ R → P ⊘ Q ⇒ R ⊘ Q
⊘-first f = f ⊘⇒ idₚ

⊘-second : ∀{P Q R : Poly} → Q ⇒ R → P ⊘ Q ⇒ P ⊘ R
⊘-second f = idₚ ⊘⇒ f

⊘-unitor-l : ∀{P : Poly} → 𝟘 ⊘ P ≅ₚ P
⊘-unitor-l .fwd .map-base (inr (inr p-base)) = p-base
⊘-unitor-l .fwd .map-fiber (inr (inr p-base)) p-fib = p-fib
⊘-unitor-l .bwd .map-base p-base = inr (inr p-base)
⊘-unitor-l .bwd .map-fiber p-base p-fib = p-fib
⊘-unitor-l .fwd-bwd = ⇒-path (funext (⊎-elim (λ ()) (⊎-elim (λ ()) λ y → refl))) (funextP (⊎-elim (λ ()) (⊎-elim (λ ()) (λ y → refl))))
⊘-unitor-l .bwd-fwd = ⇒-path refl refl

⊘-unitor-r : ∀{P : Poly} → P ⊘ 𝟘 ≅ₚ P
⊘-unitor-r .fwd .map-base (inl p-base) = p-base
⊘-unitor-r .fwd .map-base (inr (inl (p-base , ())))
⊘-unitor-r .fwd .map-base (inr (inr ()))
⊘-unitor-r .fwd .map-fiber (inl p-base) p-fib = p-fib
⊘-unitor-r .fwd .map-fiber (inr (inl (p-base , ())))
⊘-unitor-r .fwd .map-fiber (inr (inr ()))
⊘-unitor-r .bwd .map-base p-base = inl p-base
⊘-unitor-r .bwd .map-fiber p-base p-fib = p-fib
⊘-unitor-r .fwd-bwd = ⇒-path (funext (⊎-elim (λ y → refl) (⊎-elim (λ ()) (λ ())))) (funextP (⊎-elim (λ y → refl) (⊎-elim (λ ()) (λ ()))))
⊘-unitor-r .bwd-fwd = ⇒-path refl refl

⊘-assoc : ∀{P Q R : Poly} → P ⊘ (Q ⊘ R) ≅ₚ (P ⊘ Q) ⊘ R
⊘-assoc .fwd .map-base (inl p-base) = inl (inl p-base)
⊘-assoc .fwd .map-base (inr (inl (p-base , inl q-base))) = inl (inr (inl (p-base , q-base)))
⊘-assoc .fwd .map-base (inr (inl (p-base , inr (inl (q-base , r-base))))) = inr (inl (inr (inl (p-base , q-base)) , r-base))
⊘-assoc .fwd .map-base (inr (inl (p-base , inr (inr r-base)))) = inr (inl (inl p-base , r-base))
⊘-assoc .fwd .map-base (inr (inr (inl q-base))) = inl (inr (inr q-base))
⊘-assoc .fwd .map-base (inr (inr (inr (inl (q-base , r-base))))) = inr (inl (inr (inr q-base) , r-base))
⊘-assoc .fwd .map-base (inr (inr (inr (inr r-base)))) = inr (inr r-base)
⊘-assoc .fwd .map-fiber (inl p-base) fib = fib
⊘-assoc .fwd .map-fiber (inr (inl (p-base , inl q-base))) fib = fib
⊘-assoc {P} {Q} {R} .fwd .map-fiber (inr (inl (p-base , inr (inl (q-base , r-base))))) fib = ×-assoc {P} {Q} {R} .fwd .map-fiber (p-base , q-base , r-base) fib
⊘-assoc .fwd .map-fiber (inr (inl (p-base , inr (inr r-base)))) fib = fib
⊘-assoc .fwd .map-fiber (inr (inr (inl q-base))) fib = fib
⊘-assoc .fwd .map-fiber (inr (inr (inr (inl (q-base , r-base))))) fib = fib
⊘-assoc .fwd .map-fiber (inr (inr (inr (inr r-base)))) fib = fib
⊘-assoc .bwd .map-base (inl (inl p-base)) = inl p-base
⊘-assoc .bwd .map-base (inl (inr (inl (p-base , q-base)))) = inr (inl (p-base , inl q-base))
⊘-assoc .bwd .map-base (inl (inr (inr q-base))) = inr (inr (inl q-base))
⊘-assoc .bwd .map-base (inr (inl (inl p-base , r-base))) = inr (inl (p-base , inr (inr r-base)))
⊘-assoc .bwd .map-base (inr (inl (inr (inl (p-base , q-base)) , r-base))) = inr (inl (p-base , inr (inl (q-base , r-base))))
⊘-assoc .bwd .map-base (inr (inl (inr (inr q-base) , r-base))) = inr (inr (inr (inl (q-base , r-base))))
⊘-assoc .bwd .map-base (inr (inr r-base)) = inr (inr (inr (inr r-base)))
⊘-assoc .bwd .map-fiber (inl (inl p-base)) fib = fib
⊘-assoc .bwd .map-fiber (inl (inr (inl (p-base , q-base)))) fib = fib
⊘-assoc .bwd .map-fiber (inl (inr (inr q-base))) fib = fib
⊘-assoc .bwd .map-fiber (inr (inl (inl p-base , r-base))) fib = fib
⊘-assoc {P} {Q} {R} .bwd .map-fiber (inr (inl (inr (inl (p-base , q-base)) , r-base))) fib = ×-assoc {P} {Q} {R} .bwd .map-fiber ((p-base , q-base) , r-base) fib
⊘-assoc .bwd .map-fiber (inr (inl (inr (inr q-base) , r-base))) fib = fib
⊘-assoc .bwd .map-fiber (inr (inr r-base)) fib = fib
⊘-assoc {P} {Q} {R} .fwd-bwd = ⇒-path
  (funext
    (⊎-elim (λ p-base → refl)
    (⊎-elim (×-⊎-elim (λ p-base q-base → refl) (λ p-base → ⊎-elim (λ bases → refl) (λ r-base → refl)))
    (⊎-elim (λ q-base → refl) (⊎-elim (λ bases → refl) (λ r-base → refl))))))
  (funextP
    (⊎-elim (λ p-base → refl)
    (⊎-elim (×-⊎-elim (λ p-base q-base → refl) (λ p-base → ⊎-elim (λ bases → ap (λ f → f .map-fiber (p-base , bases)) (×-assoc {P} {Q} {R} .fwd-bwd)) (λ r-base → refl)))
    (⊎-elim (λ q-base → refl) (⊎-elim (λ bases → refl) (λ r-base → refl))))))
⊘-assoc {P} {Q} {R} .bwd-fwd = ⇒-path
  (funext
    (⊎-elim (⊎-elim (λ p-base → refl) (⊎-elim (λ bases → refl) (λ q-base → refl)))
    (⊎-elim (⊎-×-elim (λ r-base p-base → refl) (λ r-base → ⊎-elim (λ bases → refl) (λ q-base → refl)))
    (λ r-base → refl))))
  (funextP
    (⊎-elim (⊎-elim (λ p-base → refl) (⊎-elim (λ bases → refl) (λ q-base → refl)))
    (⊎-elim (⊎-×-elim (λ r-base p-base → refl) (λ r-base → ⊎-elim (λ bases → ap (λ f → f .map-fiber (bases , r-base)) (×-assoc {P} {Q} {R} .bwd-fwd)) (λ q-base → refl)))
    (λ r-base → refl))))

--------------------------------------------------------------------------------
-- _⊛_

-- | P ⊛ Q
--
-- P ⊛ Q ≔  P + (P Ⓥ Q) + Q
infixr 22 _⊛_
_⊛_ : Poly → Poly → Poly
P ⊛ Q = P + (P Ⓥ Q) + Q

infixr 45 _⊛⇒_
_⊛⇒_ : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊛ R ⇒ Q ⊛ Z
(p⇒q ⊛⇒ r⇒z) .map-base (inl p-base) = inl (p⇒q .map-base p-base)
(p⇒q ⊛⇒ r⇒z) .map-base (inr (inl (p-base , r-base))) = inr (inl ((p⇒q .map-base p-base) , (r⇒z .map-base r-base)))
(p⇒q ⊛⇒ r⇒z) .map-base (inr (inr r-base)) = inr (inr (r⇒z .map-base r-base))
(p⇒q ⊛⇒ r⇒z) .map-fiber (inl p-base) p-fib = p⇒q .map-fiber p-base p-fib
(p⇒q ⊛⇒ r⇒z) .map-fiber (inr (inr r-base)) z-fib = r⇒z .map-fiber r-base z-fib
(p⇒q ⊛⇒ r⇒z) .map-fiber (inr (inl (p-base , r-base))) (inl q-fib) = inl (p⇒q .map-fiber p-base q-fib)
(p⇒q ⊛⇒ r⇒z) .map-fiber (inr (inl (p-base , r-base))) (inr (inl (q-fib , z-fib))) = inr (inl (p⇒q .map-fiber p-base q-fib , r⇒z .map-fiber r-base z-fib))
(p⇒q ⊛⇒ r⇒z) .map-fiber (inr (inl (p-base , r-base))) (inr (inr z-fib)) = inr (inr (r⇒z .map-fiber r-base z-fib))

⊛-bimap : ∀{P Q R Z : Poly} → P ⇒ Q → R ⇒ Z → P ⊛ R ⇒ Q ⊛ Z
⊛-bimap = _⊛⇒_

⊛-first : ∀{P Q R : Poly} → P ⇒ R → P ⊛ Q ⇒ R ⊛ Q
⊛-first f = f ⊛⇒ idₚ

⊛-second : ∀{P Q R : Poly} → Q ⇒ R → P ⊛ Q ⇒ P ⊛ R
⊛-second f = idₚ ⊛⇒ f

⊛-unitor-l : ∀{P : Poly} → 𝟘 ⊛ P ≅ₚ P
⊛-unitor-l .fwd .map-base (inr (inr p-base)) = p-base
⊛-unitor-l .fwd .map-fiber (inr (inr p-base)) p-fib = p-fib
⊛-unitor-l .bwd .map-base p-base = inr (inr p-base)
⊛-unitor-l .bwd .map-fiber p-base p-fib = p-fib
⊛-unitor-l .fwd-bwd = ⇒-path (funext (⊎-elim (λ ()) (⊎-elim (λ ()) λ y → refl))) (funextP (⊎-elim (λ ()) (⊎-elim (λ ()) (λ y → refl))))
⊛-unitor-l .bwd-fwd = ⇒-path refl refl

⊛-unitor-r : ∀{P : Poly} → P ⊛ 𝟘 ≅ₚ P
⊛-unitor-r .fwd .map-base (inl p-base) = p-base
⊛-unitor-r .fwd .map-base (inr (inl (p-base , ())))
⊛-unitor-r .fwd .map-base (inr (inr ()))
⊛-unitor-r .fwd .map-fiber (inl p-base) p-fib = p-fib
⊛-unitor-r .fwd .map-fiber (inr (inl (p-base , ())))
⊛-unitor-r .fwd .map-fiber (inr (inr ()))
⊛-unitor-r .bwd .map-base p-base = inl p-base
⊛-unitor-r .bwd .map-fiber p-base p-fib = p-fib
⊛-unitor-r .fwd-bwd = ⇒-path (funext (⊎-elim (λ y → refl) (⊎-elim (λ ()) (λ ())))) (funextP (⊎-elim (λ y → refl) (⊎-elim (λ ()) (λ ()))))
⊛-unitor-r .bwd-fwd = ⇒-path refl refl

⊛-assoc : ∀{P Q R : Poly} → P ⊛ (Q ⊛ R) ≅ₚ (P ⊛ Q) ⊛ R
⊛-assoc .fwd .map-base (inl p-base) = inl (inl p-base)
⊛-assoc .fwd .map-base (inr (inl (p-base , inl q-base))) = inl (inr (inl (p-base , q-base)))
⊛-assoc .fwd .map-base (inr (inl (p-base , inr (inl (q-base , r-base))))) = inr (inl (inr (inl (p-base , q-base)) , r-base))
⊛-assoc .fwd .map-base (inr (inl (p-base , inr (inr r-base)))) = inr (inl (inl p-base , r-base))
⊛-assoc .fwd .map-base (inr (inr (inl q-base))) = inl (inr (inr q-base))
⊛-assoc .fwd .map-base (inr (inr (inr (inl (q-base , r-base))))) = inr (inl (inr (inr q-base) , r-base))
⊛-assoc .fwd .map-base (inr (inr (inr (inr r-base)))) = inr (inr r-base)
⊛-assoc .fwd .map-fiber (inl p-base) fib = fib
⊛-assoc .fwd .map-fiber (inr (inl (p-base , inl q-base))) fib = fib
⊛-assoc {P} {Q} {R} .fwd .map-fiber (inr (inl (p-base , inr (inl (q-base , r-base))))) fib = Ⓥ-assoc {P} {Q} {R} .fwd .map-fiber (p-base , q-base , r-base) fib
⊛-assoc .fwd .map-fiber (inr (inl (p-base , inr (inr r-base)))) fib = fib
⊛-assoc .fwd .map-fiber (inr (inr (inl q-base))) fib = fib
⊛-assoc .fwd .map-fiber (inr (inr (inr (inl (q-base , r-base))))) fib = fib
⊛-assoc .fwd .map-fiber (inr (inr (inr (inr r-base)))) fib = fib
⊛-assoc .bwd .map-base (inl (inl p-base)) = inl p-base
⊛-assoc .bwd .map-base (inl (inr (inl (p-base , q-base)))) = inr (inl (p-base , inl q-base))
⊛-assoc .bwd .map-base (inl (inr (inr q-base))) = inr (inr (inl q-base))
⊛-assoc .bwd .map-base (inr (inl (inl p-base , r-base))) = inr (inl (p-base , inr (inr r-base)))
⊛-assoc .bwd .map-base (inr (inl (inr (inl (p-base , q-base)) , r-base))) = inr (inl (p-base , inr (inl (q-base , r-base))))
⊛-assoc .bwd .map-base (inr (inl (inr (inr q-base) , r-base))) = inr (inr (inr (inl (q-base , r-base))))
⊛-assoc .bwd .map-base (inr (inr r-base)) = inr (inr (inr (inr r-base)))
⊛-assoc .bwd .map-fiber (inl (inl p-base)) fib = fib
⊛-assoc .bwd .map-fiber (inl (inr (inl (p-base , q-base)))) fib = fib
⊛-assoc .bwd .map-fiber (inl (inr (inr q-base))) fib = fib
⊛-assoc .bwd .map-fiber (inr (inl (inl p-base , r-base))) fib = fib
⊛-assoc {P} {Q} {R} .bwd .map-fiber (inr (inl (inr (inl (p-base , q-base)) , r-base))) fib = Ⓥ-assoc {P} {Q} {R} .bwd .map-fiber ((p-base , q-base) , r-base) fib
⊛-assoc .bwd .map-fiber (inr (inl (inr (inr q-base) , r-base))) fib = fib
⊛-assoc .bwd .map-fiber (inr (inr r-base)) fib = fib
⊛-assoc {P} {Q} {R} .fwd-bwd = ⇒-path
  (funext
    (⊎-elim (λ p-base → refl)
    (⊎-elim (×-⊎-elim (λ p-base q-base → refl) (λ p-base → ⊎-elim (λ bases → refl) (λ r-base → refl)))
    (⊎-elim (λ q-base → refl) (⊎-elim (λ bases → refl) (λ r-base → refl))))))
  (funextP
    (⊎-elim (λ p-base → refl)
    (⊎-elim (×-⊎-elim (λ p-base q-base → refl) (λ p-base → ⊎-elim (λ bases → ap (λ f → f .map-fiber (p-base , bases)) (Ⓥ-assoc {P} {Q} {R} .fwd-bwd)) (λ r-base → refl)))
    (⊎-elim (λ q-base → refl) (⊎-elim (λ bases → refl) (λ r-base → refl))))))
⊛-assoc {P} {Q} {R} .bwd-fwd = ⇒-path
  (funext
    (⊎-elim (⊎-elim (λ p-base → refl) (⊎-elim (λ bases → refl) (λ q-base → refl)))
    (⊎-elim (⊎-×-elim (λ r-base p-base → refl) (λ r-base → ⊎-elim (λ bases → refl) (λ q-base → refl)))
    (λ r-base → refl))))
  (funextP
    (⊎-elim (⊎-elim (λ p-base → refl) (⊎-elim (λ bases → refl) (λ q-base → refl)))
    (⊎-elim (⊎-×-elim (λ r-base p-base → refl) (λ r-base → ⊎-elim (λ bases → ap (λ f → f .map-fiber (bases , r-base)) (Ⓥ-assoc {P} {Q} {R} .bwd-fwd)) (λ q-base → refl)))
    (λ r-base → refl))))
