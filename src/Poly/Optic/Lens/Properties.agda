{-# OPTIONS --type-in-type #-}
module Poly.Optic.Lens.Properties where

--------------------------------------------------------------------------------

open import Data.Product 
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong)
open import Poly.Optic.Lens

--------------------------------------------------------------------------------

-- view l (set l v s)  ≡ v
get-set : ∀{A B : Set} → (v : A) → (s : (A × B)) → view projₗ (set projₗ v s) ≡ v
get-set v s = refl

-- set l (view l s) s  ≡ s
set-view : ∀{A B : Set} → (s : (A × B)) → (set projₗ (view projₗ s) s) ≡ s
set-view s = refl

-- set l v' (set l v s) ≡ set l v' s
set-set : ∀{A B : Set} → (v : A) → (v' : A) → (s : (A × B)) → (set projₗ v' (set projₗ v s)) ≡ set projₗ v' s
set-set v v' s = refl
