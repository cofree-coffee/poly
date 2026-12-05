module Poly.Data.Maybe where

--------------------------------------------------------------------------------

open import Poly.Prelude
open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly.Prelude.Fin
open import Poly
open import Poly.Functor
open import Poly.Algebra.Monoid
open import Poly.Monoidal.Compose
open import Poly.Monoidal.Coproduct
open import Poly.Monoidal.Product

--------------------------------------------------------------------------------

{-# TERMINATING #-}
freeₚ : Poly → Poly
freeₚ P = 𝕐 + (P ◁ freeₚ P)

iden : Poly
iden = freeₚ 𝟘

_ : ⟦ iden ⟧ (Fin 2)
_ = inl tt , λ x → zero

_ : ⟦ freeₚ 𝟙 ⟧ (Fin 2)
_ = (inr (tt , (λ x → inr (tt , λ x₁ → inl tt)))) , (λ x → suc zero)


maybeₚ : Poly
maybeₚ = 𝟙 + 𝕐

nothing : 𝟙 ⇒ maybeₚ
nothing = leftₚ

justₚ : 𝕐 ⇒ maybeₚ
justₚ = rightₚ

Maybe : Type → Type
Maybe = ⟦ maybeₚ ⟧

--Maybe→AMaybe : ∀{A : Set} → Maybe A → Agda.Maybe A
--Maybe→AMaybe (zero , fib) = Agda.nothing
--Maybe→AMaybe (suc zero , fib) = Agda.just (fib zero)

Just : ∀{A : Type} → A → Maybe A
Just a = ηₚ justₚ (tt , (λ _ → a))

Nothing : ∀{A : Type} → Maybe A
Nothing = ηₚ nothing (tt , (λ ()))

case-maybe : ∀{A B : Type} → B → (A → B) → Maybe A → B
case-maybe cnothing cjust (inl x , fiber) = cnothing
case-maybe cnothing cjust (inr y , fiber) = cjust (fiber tt)

andᶠ : Fin 2 → Fin 2 → Fin 2
andᶠ zero y = zero
andᶠ (suc zero) zero = zero
andᶠ (suc zero) (suc zero) = suc zero

first-monoid : ProposedMonoid (_×ₚ_) 𝟙
P first-monoid = maybeₚ
ε first-monoid = nothing
map-base (_⋆_ first-monoid) (inl tt , inl tt) = inl tt
map-base (_⋆_ first-monoid) (inl tt , inr tt) = inr tt
map-base (_⋆_ first-monoid) (inr tt , inl tt) = inr tt
map-base (_⋆_ first-monoid) (inr tt , inr tt) = inr tt
map-fiber (_⋆_ first-monoid) (inl tt , inr tt) tt = inr tt
map-fiber (_⋆_ first-monoid) (inr tt , inl tt) tt = inl tt
map-fiber (_⋆_ first-monoid) (inr tt , inr tt) tt = inl tt

last-monoid : ProposedMonoid (_×ₚ_) 𝟙
P last-monoid = maybeₚ
ε last-monoid = nothing
map-base (_⋆_ last-monoid) (inl tt , inl tt) = inl tt
map-base (_⋆_ last-monoid) (inl tt , inr tt) = inr tt
map-base (_⋆_ last-monoid) (inr tt , inl tt) = inr tt
map-base (_⋆_ last-monoid) (inr tt , inr tt) = inr tt
map-fiber (_⋆_ last-monoid) (inl tt , inr tt) tt = inr tt
map-fiber (_⋆_ last-monoid) (inr tt , inl tt) tt = inl tt
map-fiber (_⋆_ last-monoid) (inr tt , inr tt) tt = inr tt

-- lemma : (f : maybeₚ .Fiber (inj₂ tt) → maybeₚ .Base) → Σ-syntax (maybeₚ .Fiber (inj₂ tt)) (λ pfib → maybeₚ .Fiber (f pfib))
-- lemma f = tt , {!!}

-- ◁-monoid : ProposedMonoid (_◁_) 𝕐
-- P ◁-monoid = maybeₚ
-- map-base (ε ◁-monoid) tt = inj₁ tt
-- map-fiber (ε ◁-monoid) tt ()
-- map-base (_⋆_ ◁-monoid) (inj₁ tt , f) = inj₁ tt
-- map-base (_⋆_ ◁-monoid) (inj₂ tt , f) with f tt
-- ... | inj₁ _ = inj₁ tt
-- ... | inj₂ _ = inj₂ tt
-- map-fiber (_⋆_ ◁-monoid) (inj₂ tt , f) x = {!!}
-- map-fiber (_⋆_ ◁-monoid) (inj₂ tt , f) x with f tt 
-- ... | inj₂ tt  = tt , {!!}



