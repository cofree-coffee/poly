-- | Isomorphisms in Poly
module Poly.Map.Iso where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------

infix 10 _≅ₚ_
record _≅ₚ_ (P Q : Poly) : Type where
  field
    fwd : P ⇒ Q
    bwd : Q ⇒ P
    fwd-bwd : fwd ⨟ₚ bwd ≡ idₚ
    bwd-fwd : bwd ⨟ₚ fwd ≡ idₚ

open _≅ₚ_ public

≅ₚ→base-linv
  : ∀ {P Q : Poly} (prf : P ≅ₚ Q) (p : P .Base)
  → prf .bwd .map-base (prf .fwd .map-base p) ≡ p
≅ₚ→base-linv prf p i = prf .fwd-bwd i .map-base p

≅ₚ→base-rinv
  : ∀ {P Q : Poly} (prf : P ≅ₚ Q) (q : Q .Base)
  → prf .fwd .map-base (prf .bwd .map-base q) ≡ q
≅ₚ→base-rinv prf q i = prf .bwd-fwd i .map-base q

≅ₚ→base-path : ∀ {P Q : Poly} → P ≅ₚ Q → P .Base ≡ Q .Base
≅ₚ→base-path prf = ua (prf .fwd .map-base , is-iso→is-equiv (iso (prf .bwd .map-base) (≅ₚ→base-rinv prf) (≅ₚ→base-linv prf)))

≅ₚ→fiber-linv
  : ∀ {P Q : Poly} (prf : P ≅ₚ Q) (p : P .Base)
  → (x : P .Fiber (prf .bwd .map-base (prf .fwd .map-base p)))
  → prf .fwd .map-fiber p (prf .bwd .map-fiber (prf .fwd .map-base p) x)
  ≡ subst (P .Fiber) (≅ₚ→base-linv prf p) x
≅ₚ→fiber-linv {P = P} prf p x i = prf .fwd-bwd i .map-fiber p (coe0→i (λ j → P .Fiber (≅ₚ→base-linv prf p j)) i x)

≅ₚ→fiber-rinv
  : ∀ {P Q : Poly} (prf : P ≅ₚ Q) (q : Q .Base)
  → (y : Q .Fiber (prf .fwd .map-base (prf .bwd .map-base q)))
  → prf .bwd .map-fiber q (prf .fwd .map-fiber (prf .bwd .map-base q) y)
  ≡ subst (Q .Fiber) (≅ₚ→base-rinv prf q) y
≅ₚ→fiber-rinv {Q = Q} prf q y i = prf .bwd-fwd i .map-fiber q (coe0→i (λ j → Q .Fiber (≅ₚ→base-rinv prf q j)) i y)

≅ₚ→fiber-equiv
  : ∀ {P Q : Poly} (prf : P ≅ₚ Q) (p : P .Base)
  → Q .Fiber (prf .fwd .map-base p) ≃ P .Fiber p
≅ₚ→fiber-equiv {P = P} prf p .fst = prf .fwd .map-fiber p
≅ₚ→fiber-equiv {P = P} {Q = Q} prf p .snd =
  is-iso→is-equiv
    (iso
      (λ x → prf .bwd .map-fiber (prf .fwd .map-base p) (subst (P .Fiber) (sym (≅ₚ→base-linv prf p)) x))
      (λ x → ≅ₚ→fiber-linv prf p (subst (P .Fiber) (sym (≅ₚ→base-linv prf p)) x) ∙ transport⁻transport (ap (P .Fiber) (sym (≅ₚ→base-linv prf p))) x)
      (λ y → ap (λ z → G (L z)) (sym (GR y)) ∙ ap G (LG (R y)) ∙ GR y))
  where
    q = prf .fwd .map-base p

    G : P .Fiber (prf .bwd .map-base q) → Q .Fiber q
    G = prf .bwd .map-fiber q

    L : Q .Fiber q → P .Fiber (prf .bwd .map-base q)
    L y = subst (P .Fiber) (sym (≅ₚ→base-linv prf p)) (prf .fwd .map-fiber p y)

    R : Q .Fiber q → P .Fiber (prf .bwd .map-base q)
    R y = prf .fwd .map-fiber (prf .bwd .map-base q) (subst (Q .Fiber) (sym (≅ₚ→base-rinv prf q)) y)

    LG : ∀ x → L (G x) ≡ x
    LG x = ap (subst (P .Fiber) (sym (≅ₚ→base-linv prf p))) (≅ₚ→fiber-linv prf p x) ∙ transport⁻transport (ap (P .Fiber) (≅ₚ→base-linv prf p)) x

    GR : ∀ y → G (R y) ≡ y
    GR y = ≅ₚ→fiber-rinv prf q _ ∙ transport⁻transport (ap (Q .Fiber) (sym (≅ₚ→base-rinv prf q))) y

≅ₚ→fiber-path
  : ∀ {P Q : Poly} (prf : P ≅ₚ Q)
  → PathP (λ i → ≅ₚ→base-path prf i → Type) (P .Fiber) (Q .Fiber)
≅ₚ→fiber-path prf = ua→ λ a → sym (ua (≅ₚ→fiber-equiv prf a))

≅ₚ→path : ∀ {P Q : Poly} → P ≅ₚ Q → P ≡ Q
≅ₚ→path prf i .Base = ≅ₚ→base-path prf i
≅ₚ→path prf i .Fiber = ≅ₚ→fiber-path prf i
