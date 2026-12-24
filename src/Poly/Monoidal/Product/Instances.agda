module Poly.Monoidal.Product.Instances where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Algebra.Comonoid
open import Poly.Category.Bifunctor using (Bifunctor)
open import Poly.Category.Monoidal
open import Poly.Map.Iso
open import Poly.Monoidal.Product.Base
open import Poly.Monoidal.Product.Properties
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor

bifunctor-× : Bifunctor _×ₚ_
bifunctor-× .Bifunctor.bimap = _×⇒_
bifunctor-× .Bifunctor.identity = ×⇒-id
bifunctor-× .Bifunctor.composition {F = f} {G = g} {H = h} {J = j} = ×⇒-⨟ₚ f g h j

--------------------------------------------------------------------------------
-- Monoidal structure

monoidal-structure-× : MonoidalStructure _×ₚ_ 𝟙
monoidal-structure-× .MonoidalStructure.bifunctor = bifunctor-×
monoidal-structure-× .MonoidalStructure.unitor-l = ×-unitor-l
monoidal-structure-× .MonoidalStructure.unitor-r = ×-unitor-r
monoidal-structure-× .MonoidalStructure.associator = ×-assoc
monoidal-structure-× .MonoidalStructure.unitor-l-natural = ×-unitor-l-natural
monoidal-structure-× .MonoidalStructure.unitor-r-natural = ×-unitor-r-natural
monoidal-structure-× .MonoidalStructure.associator-natural = ×-assoc-natural
monoidal-structure-× .MonoidalStructure.triangle = ×-triangle
monoidal-structure-× .MonoidalStructure.pentagon = ×-pentagon

--------------------------------------------------------------------------------
-- Comonoid structure

×-comonoid : ∀{P : Poly} → Comonoid monoidal-structure-× P
×-comonoid .counit = ×-counit
×-comonoid .comultiply = ×-comultiply
×-comonoid .left-counit = ×-left-counit
×-comonoid .right-counit = ×-right-counit
×-comonoid .coassociativity = ×-coassociativity

×-counit-unique : ∀{P : Poly} {C : Comonoid monoidal-structure-× P} → C .counit ≡ ×-counit
×-counit-unique = ⇒-path refl (funext (λ x → funext λ ()))

×-comultiply-fst : ∀{P : Poly} (C : Comonoid monoidal-structure-× P) → C .comultiply ⨟ₚ ×ₚ-fst ≡ idₚ
×-comultiply-fst C = ⇒-path refl refl ∙ ap (λ x → x ⨟ₚ ×-unitor-r .fwd) (C .right-counit) ∙ ×-unitor-r .bwd-fwd

×-comultiply-snd : ∀{P : Poly} (C : Comonoid monoidal-structure-× P) → C .comultiply ⨟ₚ ×ₚ-snd ≡ idₚ
×-comultiply-snd C = ⇒-path refl refl ∙ ap (λ x → x ⨟ₚ ×-unitor-l .fwd) (C .left-counit) ∙ ×-unitor-l .bwd-fwd

×-comultiply-unique : ∀{P : Poly} → (C : Comonoid monoidal-structure-× P) → C .comultiply ≡ ×-comultiply
×-comultiply-unique C = sym (&&&-η (C .comultiply)) ∙ ap₂ _&&&_ (×-comultiply-fst C) (×-comultiply-snd C)

--------------------------------------------------------------------------------
-- Pairing

&&&-fanout
  : ∀{P Q R : Poly}
  → (f : R ⇒ P) → (g : R ⇒ Q)
  → f &&& g ≡ comonoid-fanout ×-comonoid f g
&&&-fanout f g = ⇒-path refl (funext (λ r-base → funext (⊎-elim (λ p-fib → refl) λ q-fib → refl)))
