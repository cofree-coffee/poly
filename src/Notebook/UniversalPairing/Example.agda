-- | The pairing of 'Notebook.UniversalPairing' on two concrete machines.
module Notebook.UniversalPairing.Example where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.List.Base using (List; _∷_; [])
open import Poly
open import Poly.Machine.Mealy
open import Poly.Machine.Moore
open import Poly.Closed.Hom
open import Poly.Monoidal.Tensor
open import Notebook.UniversalPairing

--------------------------------------------------------------------------------
-- Observing the closed loop

-- | A library Mealy machine in the bracket form that 'pairₘ' takes.
mealy-to-bracket
  : ∀ {S I O : Type}
  → Mealy S I O
  → S y^ S ⇒ [ I y^ ⊤ , O y^ ⊤ ]
mealy-to-bracket mealy = mealy-bracket .fst (mealy-iso .fst mealy)

-- | Turn a map @Ay ⇒ By@ into a map out of @Ayᴮ@ that answers each
-- | output with the reply of that map and observes both through @f@.
reply-with
  : ∀ {A B C : Type}
  → (A × B → C)
  → [ A y^ ⊤ , B y^ ⊤ ] ⇒ [ A y^ B , C y^ ⊤ ]
reply-with f .map-base Ay⇒By = record { map-base = λ a → f (a , (Ay⇒By .map-base a)) ; map-fiber = λ a _ → Ay⇒By .map-base a }
reply-with _ .map-fiber Ay⇒By (a , tt) = a , tt

-- | Close the loop between the two machines and observe each tick
-- | through @f@. The Mealy machine reads the Moore output of the same
-- | tick. The Moore machine reads the Mealy reply of the same tick.
witness
  : ∀ {S T I O C : Type}
  → (O × I → C)
  → Moore S I O
  → (mealy : T y^ T ⇒ [ O y^ ⊤ , I y^ ⊤ ])
  → S y^ S ⊗ T y^ T ⇒ C y^ ⊤
witness f moore mealy = moore ⊗⇒ mealy ⨟ₚ ⊗-second (reply-with f) ⨟ₚ ⊗-swap ⨟ₚ applyₚ

-- | 'pairₘ' is 'witness' with nothing to observe.
witness-pairₘ
  : ∀ {S T I O : Type}
  → (moore : Moore S I O)
  → (mealy : T y^ T ⇒ [ O y^ ⊤ , I y^ ⊤ ])
  → witness (λ _ → tt) moore mealy ≡ pairₘ moore mealy
witness-pairₘ moore mealy = ⇒-path refl refl

--------------------------------------------------------------------------------
-- Example

counter : Moore Nat ⊤ Nat
counter .map-base = id
counter .map-fiber n tt = suc n

factorial : Mealy Nat Nat ⊤
factorial .map-base (x , y) = tt
factorial .map-fiber (x , y) tt = x * y

witnessed : Nat y^ Nat ⊗ Nat y^ Nat ⇒ (Nat × ⊤) y^ ⊤
witnessed = witness id counter (mealy-to-bracket factorial)

-- | Three ticks from @(1 , 1)@. The second part of the state is the
-- | factorial of the count.
_ : process-moore' (1 , 1) (tt ∷ tt ∷ tt ∷ []) (uncompute-tensor ⨟ₚ witnessed)
  ≡ ((1 , tt) ∷ (2 , tt) ∷ (3 , tt) ∷ [] , (4 , 6))
_ = refl

-- | The same three ticks with 'pairₘ', which observes nothing.
_ : process-moore' (1 , 1) (tt ∷ tt ∷ tt ∷ []) (uncompute-tensor ⨟ₚ pairₘ counter (mealy-to-bracket factorial))
  ≡ (tt ∷ tt ∷ tt ∷ [] , (4 , 6))
_ = refl
