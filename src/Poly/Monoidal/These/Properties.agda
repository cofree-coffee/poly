module Poly.Monoidal.These.Properties where

--------------------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inl; inr)
open import Poly
open import Poly.Map.Iso
open import Poly.Monoidal.These.Base
open import Poly.Prelude

--------------------------------------------------------------------------------
-- Bifunctor
-- _⋎_

⋎⇒-id : ∀{P Q : Poly} → idₚ {P = P} ⋎⇒ idₚ {P = Q} ≡ idₚ
⋎⇒-id =
  ⇒-path
    (funext
      (⊎-elim
        (λ p-base → refl)
        (⊎-elim (λ (p-base , r-base) → refl) (λ r-base → refl))))
    (funextP
      (⊎-elim
        (λ p-base → refl)
        (⊎-elim (λ (p-base , r-base) → funextP λ a → refl) (λ r-base → refl))))

⋎⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ⋎⇒ (h ⨟ₚ j) ≡ f ⋎⇒ h ⨟ₚ g ⋎⇒ j
⋎⇒-⨟ₚ f g h j =
  ⇒-path
    (funext
      (⊎-elim
        (λ p-base → refl)
        (⊎-elim (λ (p-base , r-base) → refl) (λ r-base → refl))))
    (funextP
      (⊎-elim
        (λ p-base → refl)
        (⊎-elim (λ (p-base , r-base) → funextP λ a → refl) (λ r-base → refl))))

--------------------------------------------------------------------------------
-- Bifunctor
-- _Ⓥ_

Ⓥ⇒-id : ∀{P Q : Poly} → idₚ {P = P} Ⓥ⇒ idₚ {P = Q} ≡ idₚ
Ⓥ⇒-id =
  ⇒-path
    refl
    (funextP
      (λ (p-fib , r-fib) →
        funext
          λ { (inl p-fib) → refl
            ; (inr (inl (p-fib , q-fib))) → refl
            ; (inr (inr q-fib)) → refl }))

Ⓥ⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) Ⓥ⇒ (h ⨟ₚ j) ≡ f Ⓥ⇒ h ⨟ₚ g Ⓥ⇒ j
Ⓥ⇒-⨟ₚ f g h j =
  ⇒-path
    refl
    (funextP
      λ (p-fib , r-fib) →
        funext
          λ { (inl r-fib) → refl
            ; (inr (inl (p-fib , q-fib))) → refl
            ; (inr (inr q-fib)) → refl })

--------------------------------------------------------------------------------
-- Bifunctor
-- _⊘_

⊘⇒-id : ∀{P Q : Poly} → idₚ {P = P} ⊘⇒ idₚ {P = Q} ≡ idₚ
⊘⇒-id =
  ⇒-path
    (funext
      (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → refl) λ q-base → refl)))
    (funextP
      (⊎-elim
        (λ p-base → refl)
        (⊎-elim
          (λ (p-base , q-base) → funext (⊎-elim (λ x → refl) λ y → refl))
          λ q-base → refl)))

⊘⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ⊘⇒ (h ⨟ₚ j) ≡ f ⊘⇒ h ⨟ₚ g ⊘⇒ j
⊘⇒-⨟ₚ f g h j =
  ⇒-path
    (funext
      (⊎-elim (λ p-base → refl) (⊎-elim (λ (p-base , q-base) → refl) λ q-base → refl)))
    (funextP
      (⊎-elim
        (λ p-base → refl)
        (⊎-elim
          (λ (p-base , q-base) → funext (⊎-elim (λ x → refl) λ y → refl))
          λ q-base → refl)))

--------------------------------------------------------------------------------
-- Bifunctor
-- _⊛_

⊛⇒-id : ∀{P Q : Poly} → idₚ {P = P} ⊛⇒ idₚ {P = Q} ≡ idₚ
⊛⇒-id =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ base → refl) λ q-base → refl)))
    (funextP
      (⊎-elim
        (λ x → funextP λ a → refl)
        (⊎-elim
          (λ (p-base , q-base) →
            funext λ { (inl x) → refl ; (inr (inl x)) → refl ; (inr (inr x)) → refl })
          λ y → refl)))

⊛⇒-⨟ₚ
  : ∀{P Q R X Y Z : Poly}
  → (f : P ⇒ Q) → (g : Q ⇒ R)
  → (h : X ⇒ Y) → (j : Y ⇒ Z)
  → (f ⨟ₚ g) ⊛⇒ (h ⨟ₚ j) ≡ f ⊛⇒ h ⨟ₚ g ⊛⇒ j
⊛⇒-⨟ₚ f g h j =
  ⇒-path
    (funext (⊎-elim (λ p-base → refl) (⊎-elim (λ base → refl) λ q-base → refl)))
    (funextP
      (⊎-elim
        (λ x → funextP λ a → refl)
        (⊎-elim
          (λ (p-base , q-base) →
            funext λ { (inl x) → refl ; (inr (inl x)) → refl ; (inr (inr x)) → refl })
          λ y → refl)))

--------------------------------------------------------------------------------
-- Monoidal structure
-- _⋎_

⋎-unitor-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⋎-unitor-l .fwd ⨟ₚ f ≡ ⋎-second f ⨟ₚ ⋎-unitor-l .fwd
⋎-unitor-l-natural f =
  ⇒-path
    (funext (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))
    (funextP (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))

⋎-unitor-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⋎-unitor-r .fwd ⨟ₚ f ≡ ⋎-first f ⨟ₚ ⋎-unitor-r .fwd
⋎-unitor-r-natural f =
  ⇒-path
    (funext (⊎-elim (λ _ → refl) (⊎-elim (λ ()) (λ ()))))
    (funextP (⊎-elim (λ _ → refl) (⊎-elim (λ ()) (λ ()))))

⋎-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ⋎⇒ (g ⋎⇒ h) ⨟ₚ ⋎-assoc .fwd ≡ ⋎-assoc .fwd ⨟ₚ (f ⋎⇒ g) ⋎⇒ h
⋎-assoc-natural f g h =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
          (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
          (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))

⋎-triangle
  : ∀{P Q : Poly}
  → ⋎-second {P = P} (⋎-unitor-l {P = Q} .fwd) ≡ ⋎-assoc .fwd ⨟ₚ ⋎-first (⋎-unitor-r .fwd)
⋎-triangle =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ ()) (λ _ → ⊎-elim (λ ()) (λ _ → refl)))
          (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ ()) (λ _ → ⊎-elim (λ ()) (λ _ → refl)))
          (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))))

⋎-pentagon
  : ∀{P Q R S : Poly}
  → ⋎-assoc {P = P} {Q = Q} {R = R ⋎ S} .fwd ⨟ₚ ⋎-assoc .fwd
  ≡ ⋎-second (⋎-assoc .fwd) ⨟ₚ ⋎-assoc .fwd ⨟ₚ ⋎-first (⋎-assoc .fwd)
⋎-pentagon =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → refl)
            (λ _ →
              ⊎-elim
                (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim
              (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
              (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → refl)
            (λ _ →
              ⊎-elim
                (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim
              (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
              (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))))

--------------------------------------------------------------------------------
-- Monoidal structure
-- _Ⓥ_

Ⓥ-unitor-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → Ⓥ-unitor-l .fwd ⨟ₚ f ≡ Ⓥ-second f ⨟ₚ Ⓥ-unitor-l .fwd
Ⓥ-unitor-l-natural f = ⇒-path refl refl

Ⓥ-unitor-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → Ⓥ-unitor-r .fwd ⨟ₚ f ≡ Ⓥ-first f ⨟ₚ Ⓥ-unitor-r .fwd
Ⓥ-unitor-r-natural f = ⇒-path refl refl

Ⓥ-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f Ⓥ⇒ (g Ⓥ⇒ h) ⨟ₚ Ⓥ-assoc .fwd ≡ Ⓥ-assoc .fwd ⨟ₚ (f Ⓥ⇒ g) Ⓥ⇒ h
Ⓥ-assoc-natural f g h =
  ⇒-path
    refl
    (funext
      (λ base →
        funext
          (⊎-elim
            (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
            (⊎-elim
              (⊎-×-elim (λ _ → (λ _ → refl)) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
              (λ _ → refl)))))

Ⓥ-triangle
  : ∀{P Q : Poly}
  → Ⓥ-second {P = P} (Ⓥ-unitor-l {P = Q} .fwd) ≡ Ⓥ-assoc .fwd ⨟ₚ Ⓥ-first (Ⓥ-unitor-r .fwd)
Ⓥ-triangle =
  ⇒-path
    refl
    (funext (λ base → funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))))

Ⓥ-pentagon
  : ∀{P Q R S : Poly}
  → Ⓥ-assoc {P = P} {Q = Q} {R = R Ⓥ S} .fwd ⨟ₚ Ⓥ-assoc .fwd
  ≡ Ⓥ-second (Ⓥ-assoc .fwd) ⨟ₚ Ⓥ-assoc .fwd ⨟ₚ Ⓥ-first (Ⓥ-assoc .fwd)
Ⓥ-pentagon =
  ⇒-path
    refl
    (funext
      (λ base →
        funext
          (⊎-elim
            (⊎-elim
              (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
              (⊎-elim
                (⊎-×-elim (λ _ → (λ _ → refl)) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                (λ _ → refl)))
            (⊎-elim
              (⊎-×-elim
                (λ _ → (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
                (λ _ →
                  ⊎-elim
                    (⊎-×-elim
                      (λ _ → (λ _ → refl))
                      (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                    (λ _ → refl)))
              (λ _ → refl)))))

--------------------------------------------------------------------------------
-- Monoidal structure
-- _⊘_

⊘-unitor-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊘-unitor-l .fwd ⨟ₚ f ≡ ⊘-second f ⨟ₚ ⊘-unitor-l .fwd
⊘-unitor-l-natural f =
  ⇒-path
    (funext (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))
    (funextP (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))

⊘-unitor-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊘-unitor-r .fwd ⨟ₚ f ≡ ⊘-first f ⨟ₚ ⊘-unitor-r .fwd
⊘-unitor-r-natural f =
  ⇒-path
    (funext (⊎-elim (λ _ → refl) (⊎-elim (λ ()) (λ ()))))
    (funextP (⊎-elim (λ _ → refl) (⊎-elim (λ ()) (λ ()))))

⊘-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ⊘⇒ (g ⊘⇒ h) ⨟ₚ ⊘-assoc .fwd ≡ ⊘-assoc .fwd ⨟ₚ (f ⊘⇒ g) ⊘⇒ h
⊘-assoc-natural f g h =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
          (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))
            (λ _ →
              ⊎-elim
                (λ _ → funext (⊎-elim (⊎-elim (λ _ → refl) (λ _ → refl)) (λ _ → refl)))
                (λ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim (λ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl))) (λ _ → refl))))))

⊘-triangle
  : ∀{P Q : Poly}
  → ⊘-second {P = P} (⊘-unitor-l {P = Q} .fwd) ≡ ⊘-assoc .fwd ⨟ₚ ⊘-first (⊘-unitor-r .fwd)
⊘-triangle =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ ()) (λ _ → ⊎-elim (λ ()) (λ _ → refl)))
          (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ ())
            (λ _ → ⊎-elim (λ ()) (λ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))))
          (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))))

⊘-pentagon
  : ∀{P Q R S : Poly}
  → ⊘-assoc {P = P} {Q = Q} {R = R ⊘ S} .fwd ⨟ₚ ⊘-assoc .fwd
  ≡ ⊘-second (⊘-assoc .fwd) ⨟ₚ ⊘-assoc .fwd ⨟ₚ ⊘-first (⊘-assoc .fwd)
⊘-pentagon =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → refl)
            (λ _ →
              ⊎-elim
                (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim
              (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
              (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))
            (λ _ →
              ⊎-elim
                (×-⊎-elim
                  (λ _ _ →
                    funext (⊎-elim (⊎-elim (λ _ → refl) (λ _ → refl)) (λ _ → refl)))
                  (λ _ →
                    ⊎-elim
                      (λ _ →
                        funext
                          (⊎-elim
                            (⊎-elim (⊎-elim (λ _ → refl) (λ _ → refl)) (λ _ → refl))
                            (λ _ → refl)))
                      (λ _ →
                        funext
                          (⊎-elim (⊎-elim (λ _ → refl) (λ _ → refl)) (λ _ → refl)))))
                (⊎-elim
                  (λ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))
                  (⊎-elim
                    (λ _ →
                      funext (⊎-elim (⊎-elim (λ _ → refl) (λ _ → refl)) (λ _ → refl)))
                    (λ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim
              (×-⊎-elim
                (λ _ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))
                (λ _ →
                  ⊎-elim
                    (λ _ →
                      funext (⊎-elim (⊎-elim (λ _ → refl) (λ _ → refl)) (λ _ → refl)))
                    (λ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))))
              (⊎-elim
                (λ _ → refl)
                (⊎-elim
                  (λ _ → funext (⊎-elim (λ _ → refl) (λ _ → refl)))
                  (λ _ → refl))))))))

--------------------------------------------------------------------------------
-- Monoidal structure
-- _⊛_

⊛-unitor-l-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊛-unitor-l .fwd ⨟ₚ f ≡ ⊛-second f ⨟ₚ ⊛-unitor-l .fwd
⊛-unitor-l-natural f =
  ⇒-path
    (funext (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))
    (funextP (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))

⊛-unitor-r-natural
  : ∀{P Q : Poly}
  → (f : P ⇒ Q)
  → ⊛-unitor-r .fwd ⨟ₚ f ≡ ⊛-first f ⨟ₚ ⊛-unitor-r .fwd
⊛-unitor-r-natural f =
  ⇒-path
    (funext (⊎-elim (λ _ → refl) (⊎-elim (λ ()) (λ ()))))
    (funextP (⊎-elim (λ _ → refl) (⊎-elim (λ ()) (λ ()))))

⊛-assoc-natural
  : ∀{P P' Q Q' R R' : Poly}
  → (f : P ⇒ P') → (g : Q ⇒ Q') → (h : R ⇒ R')
  → f ⊛⇒ (g ⊛⇒ h) ⨟ₚ ⊛-assoc .fwd ≡ ⊛-assoc .fwd ⨟ₚ (f ⊛⇒ g) ⊛⇒ h
⊛-assoc-natural f g h =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
          (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
            (λ _ →
              ⊎-elim
                (λ _ →
                  funext
                    (⊎-elim
                      (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
                      (⊎-elim
                        (⊎-×-elim
                          (λ _ → (λ _ → refl))
                          (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                        (λ _ → refl))))
                (λ _ →
                  funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim
              (λ _ → funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
              (λ _ → refl))))))

⊛-triangle
  : ∀{P Q : Poly}
  → ⊛-second {P = P} (⊛-unitor-l {P = Q} .fwd) ≡ ⊛-assoc .fwd ⨟ₚ ⊛-first (⊛-unitor-r .fwd)
⊛-triangle =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim (λ _ ()) (λ _ → ⊎-elim (λ ()) (λ _ → refl)))
          (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ ())
            (λ _ →
              ⊎-elim
                (λ ())
                (λ _ →
                  funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))
          (⊎-elim (λ ()) (⊎-elim (λ ()) (λ _ → refl))))))

⊛-pentagon
  : ∀{P Q R S : Poly}
  → ⊛-assoc {P = P} {Q = Q} {R = R ⊛ S} .fwd ⨟ₚ ⊛-assoc .fwd
  ≡ ⊛-second (⊛-assoc .fwd) ⨟ₚ ⊛-assoc .fwd ⨟ₚ ⊛-first (⊛-assoc .fwd)
⊛-pentagon =
  ⇒-path
    (funext
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → refl)
            (λ _ →
              ⊎-elim
                (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim
              (×-⊎-elim (λ _ _ → refl) (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
              (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))))
    (funextP
      (⊎-elim
        (λ _ → refl)
        (⊎-elim
          (×-⊎-elim
            (λ _ _ → funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
            (λ _ →
              ⊎-elim
                (×-⊎-elim
                  (λ _ _ →
                    funext
                      (⊎-elim
                        (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
                        (⊎-elim
                          (⊎-×-elim
                            (λ _ → (λ _ → refl))
                            (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                          (λ _ → refl))))
                  (λ _ →
                    ⊎-elim
                      (λ _ →
                        funext
                          (⊎-elim
                            (⊎-elim
                              (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
                              (⊎-elim
                                (⊎-×-elim
                                  (λ _ → (λ _ → refl))
                                  (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                                (λ _ → refl)))
                            (⊎-elim
                              (⊎-×-elim
                                (λ _ →
                                  (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
                                (λ _ →
                                  ⊎-elim
                                    (⊎-×-elim
                                      (λ _ → (λ _ → refl))
                                      (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                                    (λ _ → refl)))
                              (λ _ → refl))))
                      (λ _ →
                        funext
                          (⊎-elim
                            (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
                            (⊎-elim
                              (⊎-×-elim
                                (λ _ → (λ _ → refl))
                                (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                              (λ _ → refl))))))
                (⊎-elim
                  (λ _ →
                    funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
                  (⊎-elim
                    (λ _ →
                      funext
                        (⊎-elim
                          (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
                          (⊎-elim
                            (⊎-×-elim
                              (λ _ → (λ _ → refl))
                              (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                            (λ _ → refl))))
                    (λ _ →
                      funext
                        (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))))
          (⊎-elim
            (λ _ → refl)
            (⊎-elim
              (×-⊎-elim
                (λ _ _ →
                  funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
                (λ _ →
                  ⊎-elim
                    (λ _ →
                      funext
                        (⊎-elim
                          (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl)))
                          (⊎-elim
                            (⊎-×-elim
                              (λ _ → (λ _ → refl))
                              (λ _ → ⊎-elim (λ _ → refl) (λ _ → refl)))
                            (λ _ → refl))))
                    (λ _ →
                      funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))))
              (⊎-elim
                (λ _ → refl)
                (⊎-elim
                  (λ _ →
                    funext (⊎-elim (λ _ → refl) (⊎-elim (λ _ → refl) (λ _ → refl))))
                  (λ _ → refl))))))))
