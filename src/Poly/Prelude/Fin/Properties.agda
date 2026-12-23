module Poly.Prelude.Fin.Properties where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
import Data.Fin.Base as 1Lab
open import Poly.Prelude.Fin.Base

--------------------------------------------------------------------------------

to-1lab : ∀ {n} → Fin n → 1Lab.Fin n
to-1lab zero = 1Lab.fzero
to-1lab (suc i) = 1Lab.fsuc (to-1lab i)

from-1lab : ∀ {n} → 1Lab.Fin n → Fin n
from-1lab i with 1Lab.fin-view i
... | 1Lab.zero = zero
... | 1Lab.suc j = suc (from-1lab j)

to-from-1lab : ∀ {n} → (i : 1Lab.Fin n) → to-1lab (from-1lab i) ≡ i
to-from-1lab i with 1Lab.fin-view i
... | 1Lab.zero = refl
... | 1Lab.suc j = ap 1Lab.fsuc (to-from-1lab j)

from-to-1lab : ∀ {n} → (i : Fin n) → from-1lab (to-1lab i) ≡ i
from-to-1lab zero = refl
from-to-1lab (suc i) = ap suc (from-to-1lab i)

Fin-iso : ∀ {n} → Iso (Fin n) (1Lab.Fin n)
Fin-iso = to-1lab , iso from-1lab to-from-1lab from-to-1lab

Fin-equiv : ∀ {n} → Fin n ≃ 1Lab.Fin n
Fin-equiv = Iso→Equiv Fin-iso

Fin-path : ∀ {n} → Fin n ≡ 1Lab.Fin n
Fin-path = ua Fin-equiv

Fin-is-set : ∀ {n} → is-set (Fin n)
Fin-is-set = subst is-set (sym Fin-path) (hlevel 2)
