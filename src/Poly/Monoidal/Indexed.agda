module Poly.Monoidal.Indexed where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly
open import Poly.Functor

--------------------------------------------------------------------------------

-- | Index sums
Sum : (I : Type) → (I → Poly) → Poly
Sum I P .Base = Σ[ i ∈ I ] P i .Base
Sum I P .Fiber (i , p-base) = P i .Fiber p-base

infix 2 Sum
syntax Sum I (λ i → P) = Σₚ[ i ∈ I ] P

-- | The functor of an indexed sum of polynomials is the indexed sum of their functors.
⟦⟧-Sum : {I X : Type} → {P : I → Poly} → ⟦ Σₚ[ i ∈ I ] (P i) ⟧ X ≃ (Σ[ i ∈ I ] ⟦ P i ⟧ X)
⟦⟧-Sum .fst ((i , p-base) , f) = i , (p-base , f)
⟦⟧-Sum .snd =
  is-iso→is-equiv
    (iso
      (λ { (i , p-base , f) → (i , p-base) , f })
      (λ x → refl)
      λ x → refl)

-- | The functor of an indexed sum of polynomials is the indexed sum of their functors, as a path.
⟦⟧-Sum-path : {I : Type} → {P : I → Poly} → ⟦ Σₚ[ i ∈ I ] (P i) ⟧ ≡ λ X → (Σ[ i ∈ I ] ⟦ P i ⟧ X)
⟦⟧-Sum-path {P = P} = funext λ X → ua (⟦⟧-Sum {P = P})

--------------------------------------------------------------------------------

-- | p ×ₚ q can be recovered as Product Bool (if _ then q else p)
Product : (I : Type) → (I → Poly) → Poly
(Product I f) .Base = ∀ (i : I) → f i .Base
(Product I f) .Fiber bases = Σ[ i ∈ I ] (f i) .Fiber (bases i)

infix 2 Product
syntax Product I (λ i → P) = Πₚ[ i ∈ I ] P

-- | The functor of an indexed product of polynomials is the indexed product of their functors.
⟦⟧-Product : {I X : Type} {P : I → Poly} → ⟦ Πₚ[ i ∈ I ] P i ⟧ X ≃ ((i : I) → ⟦ P i ⟧ X)
⟦⟧-Product .fst (f , g) i = (f i) , λ p-fib → g (i , p-fib)
⟦⟧-Product .snd =
  is-iso→is-equiv
    (iso
      (λ f → (λ i → f i .fst) , λ { (i , p-fib) → f i .snd p-fib })
      (λ x i → x)
      λ x → refl)

-- | The functor of an indexed product of polynomials is the indexed product of their functors, as a path.
⟦⟧-Product-path : {I : Type} {P : I → Poly} → ⟦ Πₚ[ i ∈ I ] P i ⟧ ≡ λ X → ((i : I) → ⟦ P i ⟧ X)
⟦⟧-Product-path {P = P} = funext (λ X → ua (⟦⟧-Product {P = P}))
