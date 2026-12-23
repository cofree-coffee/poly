-- | Niu and Spivak, "Polynomial Functors: A Mathematical Theory of
-- Interaction", sources/poly-book.pdf.
--
-- "Lemma 1.10 (Yoneda lemma). Given a functor F : Set → Set and a set S,
-- there is an isomorphism F(S) ≅ Set^Set(y^S, F) where the right hand
-- side is the set of natural transformations y^S → F. Moreover, (1.11)
-- is natural in both S and F."
--
-- See also: Poly.Functor.Yoneda.Properties
module Poly.Functor.Yoneda.Base where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly.Core
open import Poly.Map
open import Poly.Functor

--------------------------------------------------------------------------------

-- | A function from R to S gives a lens from 𝕐^ S to 𝕐^ R.
𝕐^⇒ : ∀ {R S : Type} → (R → S) → 𝕐^ S ⇒ 𝕐^ R
𝕐^⇒ f .map-base tt = tt
𝕐^⇒ f .map-fiber tt r = f r

-- | By the Yoneda lemma, an element of ⟦ P ⟧ S is the same data as a lens
-- from 𝕐^ S to P.
yoneda : ∀ {P : Poly} {S : Type} → ⟦ P ⟧ S ≃ (𝕐^ S ⇒ P)
yoneda .fst a .map-base tt = a .fst
yoneda .fst a .map-fiber tt dir = a .snd dir
yoneda .snd =
  is-iso→is-equiv
    (iso
      (λ lens → lens .map-base tt , λ dir → lens .map-fiber tt dir)
      (λ x → ⇒-path refl refl)
      λ x → refl)

-- | The functions from T to S are equivalent to the lenses from 𝕐^ S to
-- 𝕐^ T.
𝕐^⇒-equiv : ∀ {S T : Type} → (T → S) ≃ (𝕐^ S ⇒ 𝕐^ T)
𝕐^⇒-equiv .fst f = 𝕐^⇒ f
𝕐^⇒-equiv .snd =
  is-iso→is-equiv
    (iso
      (λ lens → lens .map-fiber tt)
      (λ x → ⇒-path refl refl)
      λ x → refl)
