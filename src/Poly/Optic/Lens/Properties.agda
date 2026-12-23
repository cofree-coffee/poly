module Poly.Optic.Lens.Properties where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Optic.Lens.Base

--------------------------------------------------------------------------------

-- view l (set l v s)  ≡ v
get-set : ∀{A B : Type} → (v : A) → (s : (A × B)) → view projₗ (set projₗ v s) ≡ v
get-set v s = refl

-- set l (view l s) s  ≡ s
set-view : ∀{A B : Type} → (s : (A × B)) → (set projₗ (view projₗ s) s) ≡ s
set-view s = refl

-- set l v' (set l v s) ≡ set l v' s
set-set : ∀{A B : Type} → (v : A) → (v' : A) → (s : (A × B)) → (set projₗ v' (set projₗ v s)) ≡ set projₗ v' s
set-set v v' s = refl
