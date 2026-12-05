-- | Pairing a Moore machine with a Mealy machine into a closed system.
module Notebook.Pairing where

--------------------------------------------------------------------------------

open import 1Lab.Prelude
open import Data.List.Base using (List; _∷_; [])
open import Data.Nat.Base using (Nat; suc; _*_)
open import Poly.Core
open import Poly.Map
open import Poly.Machine.Mealy
open import Poly.Machine.Moore
open import Poly.Closed.Hom
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------

drop-⊤-fiber
  : ∀ {S T : Type} ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level T 2 ⦄
  → monomial S (T × ⊤) ⇒ monomial S T
map-base drop-⊤-fiber = id
map-fiber drop-⊤-fiber _ t = t , tt

module _ {S T A B : Type} ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level T 2 ⦄ ⦃ _ : H-Level A 2 ⦄ ⦃ _ : H-Level B 2 ⦄ where

  -- | A Mealy machine is a Moore machine on the interface [By , Ay].
  curry-mealy
    : Mealy T B A -- monomial (T × B) T ⇒ monomial A ⊤
    → monomial T T ⇒ [ monomial B ⊤ , monomial A ⊤ ]
  curry-mealy mealy = ⊗-to-hom (compute-tensor ⨟ₚ drop-⊤-fiber ⨟ₚ mealy)

  -- | Run the two machines side by side. The Moore machine gives @B@
  -- | and takes @A@. The Mealy machine takes @B@ and gives @A@.
  pair-machines
    : Moore S A B -- monomial S S ⇒ monomial B A
    → Mealy T B A -- monomial (T × B) T ⇒ monomial A ⊤
    → monomial S S ⊗ monomial T T ⇒ monomial B A ⊗ [ monomial B ⊤ , monomial A ⊤ ]
  pair-machines moore mealy = moore ⊗⇒ curry-mealy mealy

-- | Turn a map @Ay ⇒ By@ into a map out of @Ayᴮ@ that answers each
-- | output with the reply of that map and observes both through @f@.
reply-with
  : ∀ { A B C : Type} ⦃ _ : H-Level A 2 ⦄ ⦃ _ : H-Level B 2 ⦄ ⦃ _ : H-Level C 2 ⦄
  → (A × B → C)
  → [ monomial A ⊤ , monomial B ⊤ ] ⇒ [ monomial A B , monomial C ⊤ ]
map-base (reply-with f) Ay⇒By = record { map-base = λ a → f (a , (Ay⇒By .map-base a)) ; map-fiber = λ a _ → Ay⇒By .map-base a }
map-fiber (reply-with _) Ay⇒By (a , tt) = a , tt

module _
  {S T A B : Type} ⦃ _ : H-Level S 2 ⦄ ⦃ _ : H-Level T 2 ⦄ ⦃ _ : H-Level A 2 ⦄ ⦃ _ : H-Level B 2 ⦄
  where

  -- | Close the loop between the two machines and observe each tick
  -- | through @f@. The Mealy machine reads the Moore output of the same
  -- | tick. The Moore machine reads the Mealy reply of the same tick.
  witness
    : ∀ {C : Type} ⦃ _ : H-Level C 2 ⦄
    → (B × A → C)
    → Moore S A B
    → Mealy T B A
    → monomial S S ⊗ monomial T T ⇒ monomial C ⊤
  witness f moore mealy = pair-machines moore mealy ⨟ₚ ⊗-second (reply-with f) ⨟ₚ eval

  -- | Close the loop and observe nothing.
  annihilate
    : Moore S A B
    → Mealy T B A
    → monomial S S ⊗ monomial T T ⇒ 𝕐
  annihilate = witness (λ _ → tt)

  -- | One tick of the closed loop.
  annihilate-step
    : (moore : Moore S A B)
    → (mealy : Mealy T B A)
    → (s : S)
    → (t : T)
    → annihilate moore mealy .map-fiber (s , t) tt
    ≡ (moore .map-fiber s (mealy .map-base (t , moore .map-base s)) , mealy .map-fiber (t , moore .map-base s) tt)
  annihilate-step moore mealy s t = refl

--------------------------------------------------------------------------------
-- Example

counter : Moore Nat ⊤ Nat -- monomial ℕ ℕ ⇒ monomial ℕ ⊤
counter .map-base = id
counter .map-fiber n tt = suc n

factorial : Mealy Nat Nat ⊤
map-base factorial (x , y) = tt
map-fiber factorial (x , y) tt = x * y

witnessed : Nat y^ Nat ⊗ Nat y^ Nat ⇒ (Nat × ⊤) y^ ⊤
witnessed = witness id counter factorial

-- | Three ticks from @(1 , 1)@. The second part of the state is the
-- | factorial of the count.
_ : process-moore' (1 , 1) (tt ∷ tt ∷ tt ∷ []) (uncompute-tensor ⨟ₚ witnessed)
  ≡ ((1 , tt) ∷ (2 , tt) ∷ (3 , tt) ∷ [] , (4 , 6))
_ = refl
