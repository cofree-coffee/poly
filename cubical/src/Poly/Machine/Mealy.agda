module Poly.Machine.Mealy where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Data.List.Base using (List; _∷_; [])
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Data.Sum.Properties
open import Poly.Core
open import Poly.Map

--------------------------------------------------------------------------------

-- | Mealy Machine:
-- 
-- S × I → S
-- S × I → O
--
-- | SI · xˢ → O · x¹
Mealy : (S I O : Type) ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level I 2 ⦄ ⦃ _ : H-Level O 2 ⦄ → Type
Mealy S I O = monomial (S × I) S ⇒ monomial O ⊤

module _ {S I O : Type} ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level I 2 ⦄ ⦃ _ : H-Level O 2 ⦄ where

  mealy : (S × I → (S × O)) → Mealy S I O
  mealy f .map-base = snd ∘ f
  mealy f .map-fiber base = λ _ → (fst ∘ f) base

  -- | Evaluate one step of a Mealy Machine with a given input @I@ and
  -- | state @S@.
  step-mealy : I → S → Mealy S I O → (O × S)
  step-mealy i s bot = bot .map-base ( s , i) , bot .map-fiber (s , i) tt

  -- | Turn the crank on a Mealy Machine with a list of inputs @I@.
  process-mealy : S → List I → Mealy S I O → List O × S
  process-mealy s [] bot = [] , s 
  process-mealy s (i ∷ is) bot =
    let
      (o , s') = step-mealy i s bot
      (os , s'') = process-mealy s' is bot
    in  o ∷ os , s''

module _
  {S₁ S₂ I₁ I₂ O₁ O₂ : Type}
  ⦃ _ : H-Level S₁ 2 ⦄ ⦃ _ : H-Level S₂ 2 ⦄ ⦃ _ : H-Level I₁ 2 ⦄ ⦃ _ : H-Level I₂ 2 ⦄ ⦃ _ : H-Level O₁ 2 ⦄ ⦃ _ : H-Level O₂ 2 ⦄
  where

  mealy-+ : Mealy S₁ I₁ O₁ → Mealy S₂ I₂ O₂ → Mealy (S₁ × S₂) (I₁ ⊎ I₂) (O₁ ⊎ O₂)
  mealy-+ m n .map-base ((s₁ , s₂) , inl i₁) = inl (map-base m (s₁ , i₁))
  mealy-+ m n .map-base ((s₁ , s₂) , inr i₂) = inr (map-base n (s₂ , i₂))
  mealy-+ m n .map-fiber ((s₁ , s₂) , inl i₁) tt = (map-fiber m (s₁ , i₁) tt) , s₂ 
  mealy-+ m n .map-fiber ((s₁ , s₂) , inr i₂) tt = s₁ , (map-fiber n (s₂ , i₂) tt)

  mealy-× : Mealy S₁ I₁ O₁ → Mealy S₂ I₂ O₂ → Mealy (S₁ × S₂) (I₁ × I₂) (O₁ × O₂)
  mealy-× m n .map-base ((s₁ , s₂) , i₁ , i₂) = (map-base m (s₁ , i₁)) , (map-base n (s₂ , i₂))
  mealy-× m n .map-fiber ((s₁ , s₂) , i₁ , i₂) tt = (map-fiber m (s₁ , i₁) tt) , (map-fiber n (s₂ , i₂) tt)
