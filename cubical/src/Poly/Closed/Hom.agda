module Poly.Closed.Hom where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

[_,_] : Poly → Poly → Poly
Base [ P , Q ] = P ⇒ Q
Fiber [ P , Q ] = λ f → Σ[ p ∈ P .Base ] Q .Fiber (f .map-base p)
Base-set [ P , Q ] = ⇒-is-set
Fiber-set [ P , Q ] = λ f → Σ-is-hlevel 2 (P .Base-set) λ p → Q .Fiber-set (f .map-base p)

⊗-to-hom : ∀{ P Q R : Poly} → P ⊗ Q ⇒ R → P ⇒ [ Q , R ]
map-base (map-base (⊗-to-hom p⊗q) p-base) q-base = p⊗q .map-base (p-base , q-base)
map-fiber (map-base (⊗-to-hom p⊗q) p-base) q-base r-fiber = snd (p⊗q .map-fiber (p-base , q-base) r-fiber) 
map-fiber (⊗-to-hom p⊗q) p-base (q-base , r-fiber) = fst (p⊗q .map-fiber (p-base , q-base) r-fiber)

hom-to-⊗ : ∀{ P Q R : Poly} → P ⇒ [ Q , R ] → P ⊗ Q ⇒ R
map-base (hom-to-⊗ p[qr]) (p-base , q-base) = (p[qr] .map-base p-base) .map-base q-base
map-fiber (hom-to-⊗ p[qr]) (p-base , q-base) r-fiber =
  let q-fib = p[qr] .map-base p-base .map-fiber q-base r-fiber
  in p[qr] .map-fiber p-base (q-base , r-fiber) , q-fib

λₚ : ∀{ Γ P Q : Poly } → Γ ⊗ P ⇒ Q → Γ ⇒ [ P , Q ]
map-base (map-base (λₚ f) γ-base) = λ p-base → f .map-base (γ-base , p-base)
map-fiber (map-base (λₚ f) γ-base) = λ p-base q-fib →  snd (f .map-fiber (γ-base , p-base) q-fib)
map-fiber (λₚ f) γ-base (p-base , q-fib) = fst (f .map-fiber (γ-base , p-base) q-fib)

apₚ : ∀{ Γ P Q : Poly } → Γ ⇒ [ P , Q ] ⊗ P → Γ ⇒ Q
map-base (apₚ f) γ-base = let (g , p-base) = f .map-base γ-base in  g .map-base p-base
map-fiber (apₚ f) γ-base q-fib =
  f .map-fiber γ-base ((snd (f .map-base γ-base) , q-fib) ,
    let (g , p-base) = (f .map-base γ-base)
    in g .map-fiber p-base q-fib)

eval : ∀ {P Q : Poly} → P ⊗ [ P , Q ] ⇒ Q
eval = ⊗-swap ⨟ₚ (apₚ idₚ)
