-- | Import everything to easily compile it.
module Poly.Tour where

--------------------------------------------------------------------------------
-- Poly

open import Poly
import Poly.Core
import Poly.Prelude
import Poly.Prelude.Fin
import Poly.Prelude.Fin.Base
import Poly.Prelude.Fin.Properties

--------------------------------------------------------------------------------
-- Poly.Map

import Poly.Map
import Poly.Map.Base
import Poly.Map.Properties
import Poly.Map.Iso
import Poly.Map.Iso.Base
import Poly.Map.Iso.Properties

--------------------------------------------------------------------------------
-- Poly.Category

import Poly.Category
import Poly.Category.Bifunctor
import Poly.Category.Monoidal

--------------------------------------------------------------------------------
-- Poly.Functor

import Poly.Functor
import Poly.Functor.Base
import Poly.Functor.Properties
import Poly.Functor.Yoneda
import Poly.Functor.Yoneda.Base
import Poly.Functor.Yoneda.Properties

--------------------------------------------------------------------------------
-- Poly.Algebra

import Poly.Algebra.Monoid
import Poly.Algebra.Comonoid

--------------------------------------------------------------------------------
-- Poly.Monoidal

open import Poly.Monoidal
import Poly.Monoidal.Coproduct
import Poly.Monoidal.Coproduct.Base
import Poly.Monoidal.Coproduct.Properties
import Poly.Monoidal.Coproduct.Instances
import Poly.Monoidal.Product
import Poly.Monoidal.Product.Base
import Poly.Monoidal.Product.Properties
import Poly.Monoidal.Product.Instances
import Poly.Monoidal.Tensor
import Poly.Monoidal.Tensor.Base
import Poly.Monoidal.Tensor.Properties
import Poly.Monoidal.Tensor.Instances
import Poly.Monoidal.Compose
import Poly.Monoidal.Compose.Base
import Poly.Monoidal.Compose.Properties
import Poly.Monoidal.Compose.Instances
import Poly.Monoidal.Compose.Comonad
import Poly.Monoidal.Compose.Comonad.Base
import Poly.Monoidal.Compose.Comonad.Properties
import Poly.Monoidal.These
import Poly.Monoidal.These.Base
import Poly.Monoidal.These.Properties
import Poly.Monoidal.These.Instances
import Poly.Monoidal.Lifted
import Poly.Monoidal.Indexed
import Poly.Monoidal.Indexed.Base
import Poly.Monoidal.Indexed.Properties
import Poly.Monoidal.Interchange

--------------------------------------------------------------------------------
-- Poly.Closed

open import Poly.Closed
import Poly.Closed.Hom
import Poly.Closed.Hom.Base
import Poly.Closed.Hom.Properties
import Poly.Closed.Exponential
import Poly.Closed.Exponential.Base
import Poly.Closed.Exponential.Properties

--------------------------------------------------------------------------------
-- Poly.Data

import Poly.Data.Identity
import Poly.Data.Identity.Base
import Poly.Data.Identity.Properties
import Poly.Data.Identity.Instances
import Poly.Data.Void
import Poly.Data.Void.Base
import Poly.Data.Void.Properties
import Poly.Data.Void.Instances
import Poly.Data.Maybe
import Poly.Data.List
import Poly.Data.Vector
import Poly.Data.Map
import Poly.Data.Tuple
import Poly.Data.Store
import Poly.Data.Store.Base
import Poly.Data.Store.Properties
import Poly.Data.Store.Instances
import Poly.Data.State
import Poly.Data.State.Base
import Poly.Data.State.Properties

--------------------------------------------------------------------------------
-- Poly.Optic

import Poly.Optic.Lens
import Poly.Optic.Lens.Base
import Poly.Optic.Lens.Properties

--------------------------------------------------------------------------------
-- Poly.Machine

open import Poly.Machine
import Poly.Machine.Moore
import Poly.Machine.Moore.Base
import Poly.Machine.Moore.Properties
import Poly.Machine.Mealy

--------------------------------------------------------------------------------
-- Poly.Wiring

import Poly.Wiring.Diagram

--------------------------------------------------------------------------------
-- Poly.Example

import Poly.Example.Polynomial
import Poly.Example.Machine.TwosComplement
import Poly.Example.Machine.Automaton
import Poly.Example.Machine.Turing
import Poly.Example.Machine.Counter
import Poly.Example.Machine.Gate
import Poly.Example.Wiring.Basic
import Poly.Example.Wiring.Fibonacci


--------------------------------------------------------------------------------
-- Notebook

import Notebook.MooreFromMealys
import Notebook.UniversalPairing
import Notebook.UniversalPairing.Example
import Notebook.UniversalLensPairing
import Notebook.ComonoidToComonad

--------------------------------------------------------------------------------
-- Book

import Book.Chapter1
import Book.Chapter2
import Book.Chapter3
