Comonoids on `P : Poly` for `◁` are Comonads on the functor `⟦ P ⟧`.

Here we build `extract`, `duplicate`, and `extend`, along with their laws, using
the operations and laws of comonoids. The key is that `⟦_⟧` sends a lens to a
natural transformation, `𝕐` to the identity functor, and `◁` to composition of
functors.

```agda
module Notebook.ComonoidToComonad where

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Monoidal
open import Poly.Functor
open import Poly.Map.Iso
open import Poly.Monoidal.Compose
  hiding (extract; duplicate; extend; extract-duplicate; map-extract-duplicate; duplicate-duplicate)
open import Poly.Prelude
```

# Comonoids to Comonads

## Data

The data of a comonoid on `P` specialized to `◁`:

```english
counit : P ⇒ 𝕐
comultiply : P ⇒ P ◁ P
```

In Haskell these are:

```english
counit :: forall a. w a -> Identity a
comultiply :: forall a. w a -> Compose w w a
```

In Haskell we define a `Comonad` as a typeclass:

```haskell
class Functor w => Comonad w where
  extract :: w a -> a

  duplicate :: w a -> w (w a)
  duplicate = extend id

  extend :: (w a -> b) -> w a -> w b
  extend f = fmap f . duplicate
```

Given a comonoid on `P` for `◁`, we can define the same operations on the
functor `⟦ P ⟧`.

```agda
extract : ∀{P : Poly} {A : Type} → Comonoid monoidal-structure-◁ P → ⟦ P ⟧ A → A
extract C (here , view) =
  let counit = C .counit
      stay = counit .map-fiber
  in view (stay here tt)

duplicate : ∀{P : Poly} {A : Type} → Comonoid monoidal-structure-◁ P → ⟦ P ⟧ A → ⟦ P ⟧ (⟦ P ⟧ A)
duplicate C (here , view) =
  let comultiply = C .comultiply
      plan = comultiply .map-base
      compose = comultiply .map-fiber
      (also-here , next) = plan here
  in also-here , λ first-step → next first-step , λ second-step → view (compose here (first-step , second-step))

extend : ∀{P : Poly} {A B : Type} → Comonoid monoidal-structure-◁ P → (⟦ P ⟧ A → B) → ⟦ P ⟧ A → ⟦ P ⟧ B
extend {P} C f fa = mapₚ {P = P} f (duplicate C fa)
```

A lens `P ⇒ Q` gives a natural transformation between two functors `⟦ P ⟧` and
`⟦ Q ⟧`.

```english
ηₚ : P ⇒ Q → ⟦ P ⟧ X → ⟦ Q ⟧ X
```

The functor of `𝕐` is the identity functor, and the functor of `P ◁ Q` is the
composite of the functors of `P` and `Q`.

```english
⟦⟧-𝕐 : ⟦ 𝕐 ⟧ X ≃ X
⟦⟧-◁ : ⟦ P ◁ Q ⟧ X ≃ ⟦ P ⟧ (⟦ Q ⟧ X)
```

`ηₚ` of the `counit` returns `⟦ 𝕐 ⟧ A` and `ηₚ` of the `comultiply` returns `⟦ P
◁ P ⟧ A`. With `⟦⟧-𝕐` and `⟦⟧-◁` we can turn those into `A` and `⟦ P ⟧ (⟦ P ⟧
A)`, making them exactly `extract` and `duplicate`.

```agda
extract' : ∀{P : Poly} {A : Type} → Comonoid monoidal-structure-◁ P → ⟦ P ⟧ A → A
extract' C = ⟦⟧-𝕐 .fst ∘ ηₚ (C .counit)

duplicate' : ∀{P : Poly} {A : Type} → Comonoid monoidal-structure-◁ P → ⟦ P ⟧ A → ⟦ P ⟧ (⟦ P ⟧ A)
duplicate' {P} C = ⟦⟧-◁ {P = P} {Q = P} .fst ∘ ηₚ (C .comultiply)

extract≡extract' : ∀{P : Poly} {A : Type} → {C : Comonoid monoidal-structure-◁ P} → extract {A = A} C ≡ extract' C
extract≡extract' = refl

duplicate≡duplicate' : ∀{P : Poly} {A : Type} → {C : Comonoid monoidal-structure-◁ P} → duplicate {A = A} C ≡ duplicate' C
duplicate≡duplicate' = refl
```

## Properties

```english
extract . duplicate      = id
fmap extract . duplicate = id
duplicate . duplicate    = fmap duplicate . duplicate
```

Or in english:

1. Duplicate, then extract from the outer layer. You get back what you started
   with.
2. Duplicate, then extract inside each inner layer. You get back what you
   started with.
3. Duplicate twice. It does not matter if the second duplicate is on the outer
   layer or inside each inner layer.

```agda
extract-duplicate
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → extract C ∘ duplicate C ≡ id {A = ⟦ P ⟧ A}
extract-duplicate {P} C =
  funext λ (here , view) →
    ap
      (λ (lens : P ⇒ 𝕐 ◁ P) →
        let plan = lens .map-base here
            compose = lens .map-fiber here
        in plan .snd tt , λ step → view (compose (tt , step)))
      (C .left-counit)

map-extract-duplicate
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → mapₚ {P = P} (extract C) ∘ duplicate C ≡ id {A = ⟦ P ⟧ A}
map-extract-duplicate {P} C =
  funext λ (here , view) →
    ap
      (λ (lens : P ⇒ P ◁ 𝕐) →
        let plan = lens .map-base here
            compose = lens .map-fiber here
        in plan .fst , λ step → view (compose (step , tt)))
      (C .right-counit)

duplicate-duplicate
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → duplicate C ∘ duplicate {A = A} C ≡ mapₚ {P = P} (duplicate C) ∘ duplicate C
duplicate-duplicate {P} C =
  funext λ (here , view) →
    sym
      (ap
        (λ (lens : P ⇒ P ◁ (P ◁ P)) →
          let plan = lens .map-base here
              compose = lens .map-fiber here
              next = plan .snd
          in plan .fst , λ first-step →
             next first-step .fst , λ second-step →
             next first-step .snd second-step , λ third-step →
             view (compose (first-step , second-step , third-step)))
        (C .coassociativity))
```

In each of these proofs we used `ap`. It receives a template and a proof. Here
the proof is a comonoid law where each side of the equality is a lens. Each
comonad law is its comonoid law with more structure built around each side of
the equality. When `ap` computes, it applies the template to each side of the
law as each end of the path and ensures the result is equal.

We built the structure by decomposing the lens explicitly, calling its maps, and
building up the structure with lambdas and tuples. Instead we can use `ηₚ` and
our two isomorphisms `⟦⟧-𝕐` and `⟦⟧-◁` to achieve the same thing without opening
the lens.

```agda
extract-duplicate'
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → extract C ∘ duplicate C ≡ id {A = ⟦ P ⟧ A}
extract-duplicate' {P} C =
  funext λ x →
    ap
      (λ lens → ⟦⟧-𝕐 .fst (⟦⟧-◁ {P = 𝕐} {Q = P} .fst (ηₚ lens x)))
      (C .left-counit)

map-extract-duplicate'
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → mapₚ {P = P} (extract C) ∘ duplicate C ≡ id {A = ⟦ P ⟧ A}
map-extract-duplicate' {P} C =
  funext λ x →
    ap
      (λ lens → mapₚ {P = P} (⟦⟧-𝕐 .fst) (⟦⟧-◁ {P = P} {Q = 𝕐} .fst (ηₚ lens x)))
      (C .right-counit)

duplicate-duplicate'
  : ∀{P : Poly} {A : Type}
  → (C : Comonoid monoidal-structure-◁ P)
  → duplicate C ∘ duplicate {A = A} C ≡ mapₚ {P = P} (duplicate C) ∘ duplicate C
duplicate-duplicate' {P} C =
  funext λ x →
    sym
      (ap
        (λ lens → mapₚ {P = P} (⟦⟧-◁ {P = P} {Q = P} .fst) (⟦⟧-◁ {P = P} {Q = P ◁ P} .fst (ηₚ lens x)))
        (C .coassociativity))
```
