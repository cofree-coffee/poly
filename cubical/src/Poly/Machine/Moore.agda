module Poly.Machine.Moore where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Data.List.Base using (List; _∷_; [])
open import Poly.Core
open import Poly.Map
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

-- | Moore Machine:
--
-- S × I → S
-- S → O
--
-- Sxˢ → Oxᴵ
Moore : (S I O : Type) ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level I 2 ⦄ ⦃ _ : H-Level O 2 ⦄ → Type
Moore S I O = S y^ S ⇒ O y^ I

module _ {S I O : Type} ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level I 2 ⦄ ⦃ _ : H-Level O 2 ⦄ where

  -- | We can build a 'Moore' from an output function and a transition
  -- | function.
  moore : (S → O) → (S → I → S) → Moore S I O
  moore output transition .map-base = output
  moore output transition .map-fiber s = transition s

  -- | We can then recover the output and transition functions by
  -- | eta-expanding around '.map-base' and '.map-fiber'.
  disassemble-moore : Moore S I O → (S → O) × (S → I → S)
  disassemble-moore m = (λ s → m .map-base s) , λ s i → m .map-fiber s i 

  -- | Evaluate one step of a moore machine with a given input @i@ and
  -- | state @s@.
  step-moore : I → S → Moore S I O → (O × S)
  step-moore i s bot = bot .map-base s , bot .map-fiber s i

  -- | Turn the crank on a Moore Machine with a list of inputs @I@.
  process-moore' : S → List I → Moore S I O → List O × S
  process-moore' s [] bot = [] , s
  process-moore' s (i ∷ is) bot =
    let (o , s') = step-moore i s bot 
        (os , s'') = process-moore' s' is bot
    in o ∷ os , s''

  -- | Turn the crank on a Moore machine then emit the final state and
  -- | the output associated with it.
  process-moore : S → List I → Moore S I O → O × S
  process-moore s i bot =
    let (_ , s') = process-moore' s i bot
    in (bot .map-base s') , s'

moore-×
  : ∀{S₁ S₂ I₁ I₂ O₁ O₂ : Type}
  → ⦃ _ : H-Level S₁ 2 ⦄ ⦃ _ : H-Level S₂ 2 ⦄ ⦃ _ : H-Level I₁ 2 ⦄ ⦃ _ : H-Level I₂ 2 ⦄ ⦃ _ : H-Level O₁ 2 ⦄ ⦃ _ : H-Level O₂ 2 ⦄
  → Moore S₁ I₁ O₁ → Moore S₂ I₂ O₂ → Moore (S₁ × S₂) (I₁ × I₂) (O₁ × O₂)
moore-× m n = uncompute-tensor ⨟ₚ m ⊗⇒ n ⨟ₚ compute-tensor

--------------------------------------------------------------------------------

-- | A "memoryless dynamical system"
--
-- Byᴬ ⇒ Byᴬ
--
-- monomial B B ⇒ monomial B A
mds : ∀{A B : Type} ⦃ _ : H-Level A 2 ⦄ ⦃ _ : H-Level B 2 ⦄ → (A → B) → Moore B A B
mds f .map-base = id
mds f .map-fiber = λ _ a → f a
