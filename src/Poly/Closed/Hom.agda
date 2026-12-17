module Poly.Closed.Hom where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

[_,_] : Poly → Poly → Poly
Base [ P , Q ] = P ⇒ Q
Fiber [ P , Q ] = λ f → Σ[ p ∈ P .Base ] Q .Fiber (f .map-base p)

curryₚ : ∀{ P Q R : Poly} → P ⊗ Q ⇒ R → P ⇒ [ Q , R ]
map-base (map-base (curryₚ p⊗q) p-base) q-base = p⊗q .map-base (p-base , q-base)
map-fiber (map-base (curryₚ p⊗q) p-base) q-base r-fiber = snd (p⊗q .map-fiber (p-base , q-base) r-fiber)
map-fiber (curryₚ p⊗q) p-base (q-base , r-fiber) = fst (p⊗q .map-fiber (p-base , q-base) r-fiber)

uncurryₚ : ∀{ P Q R : Poly} → P ⇒ [ Q , R ] → P ⊗ Q ⇒ R
map-base (uncurryₚ p[qr]) (p-base , q-base) = (p[qr] .map-base p-base) .map-base q-base
map-fiber (uncurryₚ p[qr]) (p-base , q-base) r-fiber =
  let q-fib = p[qr] .map-base p-base .map-fiber q-base r-fiber
  in p[qr] .map-fiber p-base (q-base , r-fiber) , q-fib

applyₚ : ∀ {P Q : Poly} → [ P , Q ] ⊗ P ⇒ Q
applyₚ = uncurryₚ idₚ
