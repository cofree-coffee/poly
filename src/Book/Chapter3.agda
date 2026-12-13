-- | Niu and Spivak, "Polynomial Functors: A Mathematical Theory of
-- Interaction", sources/poly-book.pdf.
--
-- Chapter 3. The category of polynomial functors.
module Book.Chapter3 where

--------------------------------------------------------------------------------

open import Poly.Prelude

--------------------------------------------------------------------------------
-- 3.1 Dependent lenses between polynomial functors

-- Definition 3.1 (Dependent lens, Poly), page 41.
-- A lens is a natural transformation, and Poly is their category.

-- Exercise 3.2, page 42.
-- A lens from y^S to q is an element of q(S).

-- Proposition 3.3, page 42.
-- Poly has all small coproducts, the same as for functors.

-- Corollary 3.5, page 42.
-- Each polynomial is the coproduct of its representable summands.

-- Proposition 3.6, page 43.
-- A lens is a map on positions and a map back on directions.

-- Definition 3.9 (On-positions function, on-directions map and function), page 44.
-- The names for the two parts of a lens.

--------------------------------------------------------------------------------
-- 3.2 Dependent lenses as interaction protocols

-- Example 3.10 (Modeling an interaction protocol with a lens), page 44.
-- A lens into the coin jar as an interaction protocol.

--------------------------------------------------------------------------------
-- 3.3 Corolla forest pictures of dependent lenses

-- Example 3.11, page 46.
-- A lens from y^3 + 2y to y^4 + y^2 + 2, drawn with corolla forests.

-- Exercise 3.12, page 47.
-- Draw three forests and a lens, and explain why no lens p → r exists.

-- 1.

-- 2.

-- 3.

-- 4.

--------------------------------------------------------------------------------
-- 3.4 Polybox pictures of dependent lenses

-- Example 3.14 (Modeling with a lens in polyboxes), page 48.
-- Caroline and her parents exchange money, as a lens in polyboxes.

--------------------------------------------------------------------------------
-- 3.5 Computations with dependent lenses

-- Example 3.15 (Enumerating lenses), page 49.
-- Count the lenses from y^3 + 2y to y^4 + y^2 + 2.

-- Exercise 3.16, page 49.
-- Count the lenses y^2 → p and compare with p(2).

-- 1.

-- 2.

-- 3.

-- Exercise 3.17, page 50.
-- Count the lenses p → q for five pairs of p and q.

-- 1.

-- 2.

-- 3.

-- 4.

-- 5.

-- Exercise 3.18, page 50.
-- Two more formulas for the set of lenses p → q.

-- 1.

-- 2.

-- 3.

-- Exercise 3.21, page 50.
-- Lenses out of a sum, verified with the lens formula.

-- Example 3.22 (Derivatives), page 51.
-- The derivative of a polynomial, and lenses into it.

-- Exercise 3.23, page 51.
-- Six questions about lenses to and from the derivative.

-- 1.

-- 2.

-- 3.

-- 4.

-- 5.

-- 6.

-- Exercise 3.25, page 52.
-- The positions of the derivative are all directions of p.

--------------------------------------------------------------------------------
-- 3.6 Dependent lenses between special polynomials

-- Example 3.26 (Lenses from linear polynomials), page 52.
-- A lens from I y is its function on positions.

-- Exercise 3.27 (Lenses from 0 and y), page 52.
-- 0 is initial, and lenses y → p are positions of p.

-- 1.

-- 2.

-- Exercise 3.28 (Lenses to linear polynomials), page 52.
-- Characterize the lenses p → I y.

-- Example 3.29 (Lenses to constants), page 53.
-- A lens to a constant I is its function on positions.

-- Exercise 3.30 (Lenses to 1 and 0), page 53.
-- 1 is terminal, and the one lens with codomain 0.

-- 1.

-- 2.

-- Exercise 3.31 (Lenses from constants such as 1), page 53.
-- Characterize the lenses I → p, and the lenses 1 → p.

-- 1.

-- 2.

-- Example 3.32 (Lenses to representables), page 53.
-- A lens to y^A is its map on directions.

-- Example 3.33 (Lenses to y), page 54.
-- A lens p → y picks a direction at each position.

-- Definition 3.36 (Section; bundle), page 54.
-- A section of p is a lens p → y, and the bundle of p.

-- Example 3.38 (Modeling with sections), page 55.
-- How Caroline spends her money, as a section.

-- Proposition 3.39, page 55.
-- The sections functor sends 0 to 1 and a sum to a product.

-- Exercise 3.40, page 55.
-- Prove Proposition 3.39.

-- Example 3.41 (Lenses between monomials are bimorphic lenses), page 56.
-- A lens between monomials as a pair of plain functions.

-- Example 3.43 (Very well-behaved lenses), page 56.
-- Lenses out of S y^S that satisfy the lens laws.

--------------------------------------------------------------------------------
-- 3.7 Translating between natural transformations and lenses

-- Proposition 3.44, page 58.
-- The natural transformation that a pair (f1, f#) gives.

-- Example 3.45, page 58.
-- The X-component of the lens from Example 3.11, for a set of five.

-- Corollary 3.47, page 59.
-- The lens that a natural transformation gives.

--------------------------------------------------------------------------------
-- 3.8 Identity lenses and lens composition

-- Exercise 3.48 (Identity lenses), page 60.
-- The two parts of the identity lens.

-- Exercise 3.49 (Composing lenses), page 60.
-- The two parts of a composite lens.

-- Proposition 3.50, page 61.
-- A triangle of lenses commutes when both of its parts commute.

-- Exercise 3.51, page 61.
-- The universal property of the coproduct p + q, with lenses.

-- Exercise 3.53 (A functor Top → Poly), page 62.
-- A polynomial from a topological space, and a functor Top → Poly.

-- 1.

-- 2.

-- 3.

--------------------------------------------------------------------------------
-- 3.9 Polybox pictures of lens composition

-- Remark 3.54, page 63.
-- How rigorous the polybox pictures are.

-- Example 3.55 (Modeling with a composite lens in polyboxes), page 64.
-- The composite of the lenses from Examples 3.14 and 3.38.

--------------------------------------------------------------------------------
-- 3.10 Symmetric monoidal products of polynomial functors

-- Proposition 3.56, page 65.
-- Poly has all products, the same as for functors.

-- Corollary 3.58, page 65.
-- Poly is completely distributive.

-- Exercise 3.59, page 65.
-- Lenses into a product, verified with the lens formula.

-- Exercise 3.60, page 65.
-- The product of y + 1, y + 2, and y^2 by the formula.

-- Example 3.62, page 66.
-- The product of two polynomials, drawn with corolla forests.

-- Exercise 3.63, page 66.
-- The product of two monomials, and of two sums of monomials.

-- 1.

-- 2.

-- Exercise 3.64, page 66.
-- The universal property of the product p q, with lenses.

-- Definition 3.65 (Parallel product of polynomials), page 67.
-- The parallel product p ⊗ q, also named the Dirichlet product.

-- Exercise 3.67, page 67.
-- The parallel product of two monomials, and of two sums.

-- 1.

-- 2.

-- Exercise 3.68, page 67.
-- The parallel product of constants, of linears, and its positions.

-- 1.

-- 2.

-- 3.

-- Exercise 3.69, page 67.
-- Compare p × q and p ⊗ q with a product of Dirichlet series.

-- 1.

-- 2.

-- 3.

-- 4.

-- Example 3.70, page 68.
-- The parallel product of two polynomials, drawn with forests.

-- Exercise 3.71, page 68.
-- Draw p, q, p × q, and p ⊗ q as corolla forests.

-- 1.

-- 2.

-- 3.

-- Exercise 3.72, page 68.
-- The unit, associativity, and symmetry isomorphisms of ⊗.

-- 1.

-- 2.

-- 3.

-- Proposition 3.73, page 68.
-- Poly is symmetric monoidal with unit y and product ⊗.

-- Exercise 3.74, page 69.
-- The parallel product with a constant polynomial.

-- 1.

-- 2.

-- Exercise 3.75, page 69.
-- Which of seven classes are closed under ⊗ and contain y.

-- 1.

-- 2.

-- 3.

-- 4.

-- 5.

-- 6.

-- 7.

-- Exercise 3.76, page 69.
-- The smallest class that is closed under ⊗ and contains y.

-- Exercise 3.77, page 69.
-- The parallel product distributes over a sum.

-- Remark 3.78, page 69.
-- Monoids in Poly for the parallel product.

-- Proposition 3.79, page 70.
-- A monoidal structure on Set gives one on Poly by Day convolution.

-- Exercise 3.82, page 70.
-- The monoidal structure on Poly from A + AB + B on Set.

-- 1.

-- 2.

-- 3.
