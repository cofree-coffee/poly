-- | The pairing of 'Poly.Machine.Pairing' for any two interfaces.
--
-- A machine on @P ⊗ [ Q , 𝕐 ]@ gives @P@ and takes @Q@. A machine on
-- @[ P , Q ]@ takes @P@ and gives @Q@. The two close into a system on
-- @𝕐@.
module Poly.Machine.Close where

--------------------------------------------------------------------------------

open import Data.Product using (_,_)
open import Data.Unit using (⊤; tt)
open import Poly
open import Poly.Map.Iso
open import Poly.Closed.Hom
open import Poly.Monoidal.Tensor

--------------------------------------------------------------------------------
-- The closing map

-- | Feed @P@ to @[ P , Q ]@, then feed the @Q@ that comes back to
-- | @[ Q , 𝕐 ]@.
close : ∀ {P Q : Poly} → P ⊗ [ Q , 𝕐 ] ⊗ [ P , Q ] ⇒ 𝕐
close .map-base _ = tt
close .map-fiber (p , σ , f) tt =
  let q = f .map-base p
      d = σ .map-fiber q tt
  in f .map-fiber p d , (q , tt) , (p , d)

-- | 'close' is two uses of 'eval'.
close-eval : ∀ {P Q : Poly} → P ⊗ [ Q , 𝕐 ] ⊗ [ P , Q ] ⇒ 𝕐
close-eval {P} {Q} =
  ⊗-second ⊗-swap ⨟ₚ ⊗-assoc .fwd ⨟ₚ ⊗-first (eval {P} {Q}) ⨟ₚ eval {Q} {𝕐}

-- | Pair a machine that gives @P@ and takes @Q@ with a machine that
-- | takes @P@ and gives @Q@.
pair : ∀ {X Y P Q : Poly} → X ⇒ P ⊗ [ Q , 𝕐 ] → Y ⇒ [ P , Q ] → X ⊗ Y ⇒ 𝕐
pair m n = (m ⊗⇒ n) ⨟ₚ ⊗-assoc .bwd ⨟ₚ close

--------------------------------------------------------------------------------
-- 'annihilate' is 'pair' at P = By and Q = Ay

-- | The Moore interface @Byᴬ@ in the form @P ⊗ [ Q , 𝕐 ]@.
moore-interface : ∀ {A B : Set} → monomial B A ⇒ monomial B ⊤ ⊗ [ monomial A ⊤ , 𝕐 ]
moore-interface .map-base b = b , record { map-base = λ _ → tt ; map-fiber = λ _ _ → tt }
moore-interface .map-fiber b (tt , (a , tt)) = a
