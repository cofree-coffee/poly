module Poly.Data.Tuple where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Prelude.Fin
open import Poly
open import Poly.Functor
open import Poly.Monoidal

--------------------------------------------------------------------------------


2-tuple : Poly
2-tuple .Base = Fin 1
2-tuple .Fiber = λ _ → Fin 2

2-Tuple : Type → Type → Type
2-Tuple A B = ⟦ 2-tuple ⟧ (A × B)

-- mk-tuple : ∀{A : Set} → A → A → 2-Tuple A
-- mk-tuple a b = zero , (λ where
--   zero → a
--   (suc x) → b)

-- fst : ∀{A : Set} → 2-Tuple A → A
-- fst (_ , fiber) = fiber zero

-- snd : ∀{A : Set} → 2-Tuple A → A
-- snd (_ , fiber) = fiber (suc zero)

-- _ : ∀ {m n : ℕ} → fst (mk-tuple m n) ≡ m
-- _ = refl

-- _ : ∀ {m n : ℕ} → snd (mk-tuple m n) ≡ n
-- _ = refl
