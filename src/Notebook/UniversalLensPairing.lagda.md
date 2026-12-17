Placeholder. A followup to `Notebook.UniversalPairing`.

The goal: show that each interface `A` has a universal partner, `[ A , 𝕐 ]`,
and that Mealy is the case `A = O y^ I`.

The plan, with nothing proved yet:

1. The general pairing of `X ⇒ A` with `Y ⇒ [ A , 𝕐 ]` through `applyₚ`.
2. Its three checks, from `applyₚ-curryₚ` and `curryₚ-unique` at `R = 𝕐`.
3. `pairₘ` and `pairₚ` as two cases of the general pairing.
4. `[ P , Q ]` is the universal partner of `P ⊗ [ Q , 𝕐 ]` only when `Q` is
   isomorphic to `[ [ Q , 𝕐 ] , 𝕐 ]`.
5. A counterexample: `P = 𝕐`, `Q = y + 1`.

```agda
module Notebook.UniversalLensPairing where

open import Poly
open import Poly.Closed.Hom
open import Poly.Machine.Moore
open import Poly.Map.Iso
open import Poly.Monoidal.Tensor
open import Poly.Prelude
open import Notebook.UniversalPairing
```

# Any two lenses

The pairing generalizes to any two lenses of these shapes.

```agda
pairₚ : ∀{P Q X Y : Poly} → X ⇒ P ⊗ [ Q , 𝕐 ] → Y ⇒ [ P , Q ] → X ⊗ Y ⇒ 𝕐
pairₚ m n = m ⊗⇒ n ⨟ₚ ⊗-first ⊗-swap ⨟ₚ ⊗-assoc .bwd ⨟ₚ ⊗-second (⊗-swap ⨟ₚ applyₚ) ⨟ₚ applyₚ

pairₘ-is-pairₚ
  : ∀{S T I O : Type}
  → (moore : Moore S I O)
  → (mealy : T y^ T ⇒ [ O y^ ⊤ , I y^ ⊤ ])
  → pairₘ moore mealy ≡ pairₚ (moore-iso .fst moore) mealy
pairₘ-is-pairₚ moore mealy = ⇒-path refl refl
```
