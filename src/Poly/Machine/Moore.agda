module Poly.Machine.Moore where

--------------------------------------------------------------------------------

open import Data.Fin using (Fin; zero)
open import Data.List using (List; _∷_; [])
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (id)
open import Poly
open import Poly.Optic.Lens
open import Poly.Monoidal.Tensor
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

--------------------------------------------------------------------------------

-- | Moore Machine:
--
-- S × I → S
-- S → O
--
-- Sxˢ → Oxᴵ
Moore : Set → Set → Set → Set
Moore S I O = S y^ S ⇒ O y^ I

-- | We can build a 'Moore' from an output function and a transition
-- | function.
moore : ∀{S I O : Set} → (S → O) → (S → I → S) → Moore S I O
moore output transition .map-base = output
moore output transition .map-fiber s = transition s

Moore≡Lens : ∀{S I O : Set} → Moore S I O ≡ Lens S S O I
Moore≡Lens = refl

-- | We can then recover the output and transition functions by
-- | eta-expanding around '.map-base' and '.map-fiber'.
disassemble-moore : ∀{S I O : Set} → Moore S I O → (S → O) × (S → I → S)
disassemble-moore m = (λ s → m .map-base s) , λ s i → m .map-fiber s i 

-- | Evaluate one step of a moore machine with a given input @i@ and
-- | state @s@.
step-moore : ∀{S I O : Set} → I → S → Moore S I O → (O × S)
step-moore i s bot = bot .map-base s , bot .map-fiber s i

-- | Turn the crank on a Moore Machine with a list of inputs @I@.
process-moore' : ∀{S I O : Set} →  S → List I → Moore S I O → List O × S
process-moore' s [] bot = [] , s
process-moore' s (i ∷ is) bot =
  let (o , s') = step-moore i s bot 
      (os , s'') = process-moore' s' is bot
  in o ∷ os , s''

-- | Turn the crank on a Moore machine then emit the final state and
-- | the output associated with it.
process-moore : ∀{S I O : Set} →  S → List I → Moore S I O → O × S
process-moore s i bot =
  let (_ , s') = process-moore' s i bot
  in (bot .map-base s') , s'

moore-× : ∀{S₁ S₂ I₁ I₂ O₁ O₂ : Set} → Moore S₁ I₁ O₁ → Moore S₂ I₂ O₂ → Moore (S₁ × S₂) (I₁ × I₂) (O₁ × O₂)
moore-× m n = uncompute-tensor ⨟ₚ m ⊗⇒ n ⨟ₚ compute-tensor

--------------------------------------------------------------------------------

-- | A "memoryless dynamical system"
--
-- Byᴬ ⇒ Byᴬ
--
-- monomial B B ⇒ monomial B A
mds : ∀{A B : Set} → (A → B) → Moore B A B
mds f .map-base = id
mds f .map-fiber = λ _ a → f a

-- | An MDS given a partial function.
--
-- monomial (B ⊎ Fin 1) (B ⊎ Fin 1) ⇒ (monomial B A + monomial (Fin 1) (Fin 1))
mds-partial : ∀{A B : Set} → (A → B ⊎ Fin 1) → Moore (B ⊎ Fin 1) A (B ⊎ Fin 1)
mds-partial f .map-base = id
mds-partial f .map-fiber (inj₁ b) a = f a
mds-partial f .map-fiber (inj₂ zero) a = inj₂ zero
