Given a comonoid for `◁` on `P`, we can sequence two lenses out of `P`. We can
use this trick to construct a Moore machine out of two Mealy machines. A `Mealy
S ⊤ O` gives the observation and an intermediate state. A `Mealy S I ⊤` gives
the transition from that state.

```agda
module Notebook.MooreFromMealys where

open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Prelude
open import Poly.Machine.Mealy
open import Poly.Machine.Moore
open import Poly.Map.Iso
open import Poly.Monoidal.Compose.Properties
open import Poly.Monoidal.Compose
open import Poly.Data.Store
open import Poly.Data.Store.Properties
```

# A comonoid sequences two lenses

```agda
comonoid-then
  : ∀{P Q R : Poly}
  → Comonoid monoidal-structure-◁ P
  → P ⇒ Q
  → P ⇒ R
  → P ⇒ Q ◁ R
comonoid-then C f g = C .comultiply ⨟ₚ ◁-bimap f g
```

# `Mealy S ⊤ O` is a lens `store S ⇒ Oy`

```agda
observe-equiv : ∀{S O : Type} → Mealy S ⊤ O ≃ (S y^ S ⇒ O y^ ⊤)
observe-equiv .fst mealy .map-base s = mealy .map-base (s , tt)
observe-equiv .fst mealy .map-fiber s tt = mealy .map-fiber (s , tt) tt
observe-equiv .snd =
  is-iso→is-equiv
    (iso
      (λ lens → record { map-base = λ (s , tt) → lens .map-base s ; map-fiber = λ (s , tt) tt → lens .map-fiber s tt })
      (λ x → ⇒-path refl refl)
      (λ x → ⇒-path refl refl)
    )
```

# `Mealy S I ⊤` is a lens `store S ⇒ yᴵ`

```agda

transition-equiv : ∀{S I : Type} → Mealy S I ⊤ ≃ (S y^ S ⇒ ⊤ y^ I)
transition-equiv .fst mealy .map-base s = tt
transition-equiv .fst mealy .map-fiber s i = mealy .map-fiber (s , i) tt
transition-equiv .snd =
  is-iso→is-equiv
    (iso
      (λ lens → record { map-base = λ (s , i) → tt ; map-fiber = λ (s , i) tt → lens .map-fiber s i })
      (λ x → ⇒-path refl refl)
      (λ x → ⇒-path refl refl)
    )
```

# The Moore construction

```agda
interface-iso : ∀{I O : Type} → (O y^ ⊤ ◁ ⊤ y^ I) ≅ₚ (O y^ I)
interface-iso .fwd .map-base (o , _) = o
interface-iso .fwd .map-fiber _ i = tt , i
interface-iso .bwd .map-base o = o , λ _ → tt
interface-iso .bwd .map-fiber _ (_ , i) = i
interface-iso .fwd-bwd = ⇒-path refl refl
interface-iso .bwd-fwd = ⇒-path refl refl

moore-from-mealys : ∀{S I O : Type} → Mealy S ⊤ O → Mealy S I ⊤ → Moore S I O
moore-from-mealys f g = comonoid-then store-comonoid  (observe-equiv .fst f ) (transition-equiv .fst g) ⨟ₚ interface-iso .fwd
```

# The step law

At each step, the observation and next state of the Moore machine are equal to
the observation and next state from chaining the two Mealy machines.

```agda
step
  : ∀{S I O : Type}
  → (observe : Mealy S ⊤ O)
  → (transition : Mealy S I ⊤)
  → (initial-state : S)
  → (input : I)
  → let moore = moore-from-mealys observe transition
        observation = observe .map-base (initial-state , tt)
        intermediate-state = observe .map-fiber (initial-state , tt) tt
    in (step-moore input initial-state moore .fst  ≡ observation)
     × (step-moore input initial-state moore .snd ≡ transition .map-fiber (intermediate-state , input) tt)
step observe transition initial-state input = refl , refl
```
