module Poly.Sketch.Lott where


--------------------------------------------------------------------------------

open import Poly.Prelude
open import Poly

--------------------------------------------------------------------------------
-- Δ : ℕ → 

lott : Poly
lott .Base = Nat
lott .Fiber n = Σ[ p ∈ Δ n ] jj
