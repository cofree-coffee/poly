In `Notebook.UniversalPairing` we showed that an Ay^B Mealy interface is the
universal thing that interacts with a By^A Moore interface. Here we generalize
this and show that for any polynomial `X` there is a universal dual `[ X , 𝕐 ]`
which interacts with it.

```agda
module Notebook.UniversalLensPairing where

open import Poly
open import Poly.Closed.Hom
open import Poly.Closed.Hom.Properties
open import Poly.Machine.Moore
open import Poly.Map.Iso
open import Poly.Monoidal.Tensor
open import Poly.Prelude
open import Notebook.UniversalPairing
```

# The interaction

Any lens with an `X` interface can be paired with a lens having an `[ X , 𝕐 ]`
interface.

```agda
pairₗ : ∀{P Q X : Poly} → P ⇒ X → Q ⇒ [ X , 𝕐 ] → P ⊗ Q ⇒ 𝕐
pairₗ m n = ⊗-first m ⨟ₚ ⊗-swap ⨟ₚ uncurryₚ n
```

# Any other lens translates into the dual

Any lens whose interface can pair with `X` can be translated to a lens into `[ X
, 𝕐 ]`.

```agda
lens-to-dual
  : ∀{Q X Z : Poly}
  → (some-lens : Q ⇒ Z)
  → (pairing : Z ⊗ X ⇒ 𝕐)
  → Q ⇒ [ X , 𝕐 ]
lens-to-dual some-lens pairing = some-lens ⨟ₚ curryₚ pairing
```

The translated lens interacts with `X` in the same way as the original lens.

```agda
lens-to-dual-behavior
  : ∀{Q X Z : Poly}
  → (some-lens : Q ⇒ Z)
  → (pairing : Z ⊗ X ⇒ 𝕐)
  → ⊗-first some-lens ⨟ₚ pairing ≡ ⊗-first (lens-to-dual some-lens pairing) ⨟ₚ applyₚ
lens-to-dual-behavior some-lens pairing = ⇒-path refl refl
```

# The translation is unique

There is a unique translated lens that behaves the same way as the original lens.

```agda
curryₚ-natural
  : ∀{Q X Z : Poly}
  → (lens : Q ⇒ Z)
  → (pairing : Z ⊗ X ⇒ 𝕐)
  → curryₚ (⊗-first lens ⨟ₚ pairing) ≡ lens-to-dual lens pairing
curryₚ-natural lens pairing = ⇒-path (funext λ x → ⇒-path refl refl) refl

lens-to-dual-unique
  : ∀{Q X Z : Poly}
  → (some-lens : Q ⇒ Z)
  → (pairing : Z ⊗ X ⇒ 𝕐)
  → (h : Q ⇒ [ X , 𝕐 ])
  → ⊗-first some-lens ⨟ₚ pairing ≡ uncurryₚ h
  → h ≡ lens-to-dual some-lens pairing
lens-to-dual-unique some-lens pairing h prf =
  sym (curryₚ-uncurryₚ h) ∙ sym (ap (λ lens → curryₚ lens) prf) ∙ curryₚ-natural some-lens pairing
```

# Moore and Mealy again

`pairₘ` is a specialization of `pairₗ` for Moore and Mealy.

```agda
pairₘ-is-pairₗ
  : ∀{S T I O : Type}
  → (moore : Moore S I O)
  → (mealy : T y^ T ⇒ [ O y^ ⊤ , I y^ ⊤ ])
  → pairₘ moore mealy ≡ pairₗ moore (mealy ⨟ₚ moore-dual .bwd)
pairₘ-is-pairₗ moore mealy = ⇒-path refl refl
```

`machine-to-mealy` is a specialization of `lens-to-dual`.

```agda
machine-to-mealy-is-lens-to-dual
  : ∀{S I O : Type} {X : Poly}
  → (machine : S y^ S ⇒ X)
  → (pairing : X ⊗ O y^ I ⇒ 𝕐)
  → machine-to-mealy machine pairing ≡ lens-to-dual machine pairing ⨟ₚ moore-dual .fwd
machine-to-mealy-is-lens-to-dual machine pairing = ⇒-path refl refl
```
