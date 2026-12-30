{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Evaluated Floyd–Warshall and star examples at Loss (least cost) and MinMax
-- (bottleneck).  Each expected matrix is worked out by hand in the comment
-- and checked by refl, i.e. by the typechecker's evaluator.  The same three
-- graphs as tropical-types' Resource/FloydWarshallExamples.lean (g4,
-- empty3, b3).  g4 and b3 have unreachable vertices; empty3 has no edge.
-- These are sanity checks of the functions, not evidence for the general
-- theorem (FloydWarshall.agda, floydWarshall-≈-star).
module FloydWarshallTest where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Finite
open import ResourceAlgebra.Instances.Loss using (Grade; fin; inf)
open import ResourceAlgebra.MatrixInstances

-- The position of an index.
toℕ : ∀ n → Fin n → Nat
toℕ zero    ()
toℕ (suc n) (inj₁ _) = zero
toℕ (suc n) (inj₂ i) = suc (toℕ n i)

lookup : {A : Set} → A → List A → Nat → A
lookup d []       _       = d
lookup d (x ∷ xs) zero    = x
lookup d (x ∷ xs) (suc k) = lookup d xs k

-- A matrix from its rows (missing entries are inf: no edge).
fromRows : ∀ n → List (List Grade) → Fin n → Fin n → Grade
fromRows n rows i j = lookup inf (lookup [] rows (toℕ n i)) (toℕ n j)

-- A matrix as its rows.
toRows : ∀ n → (Fin n → Fin n → Grade) → List (List Grade)
toRows n M = map (λ i → map (λ j → M i j) (allFin n)) (allFin n)

----------------------------------------------------------------------
-- Loss, 4 vertices; vertex 3 is isolated.
--   0 →(1) 1,  1 →(2) 2,  0 →(5) 2,  2 →(1) 0
-- Least costs: from 0: 0, 1, 3 (via 1, beating the direct 5), unreachable
--              from 1: 3 (1→2→0), 0, 2, unreachable
--              from 2: 1, 2 (2→0→1), 0, unreachable
--              from 3: only itself.
g4 : Fin 4 → Fin 4 → Grade
g4 = fromRows 4
  ( (inf   ∷ fin 1 ∷ fin 5 ∷ inf ∷ [])
  ∷ (inf   ∷ inf   ∷ fin 2 ∷ inf ∷ [])
  ∷ (fin 1 ∷ inf   ∷ inf   ∷ inf ∷ [])
  ∷ (inf   ∷ inf   ∷ inf   ∷ inf ∷ [])
  ∷ [] )

g4-expected : List (List Grade)
g4-expected =
    (fin 0 ∷ fin 1 ∷ fin 3 ∷ inf   ∷ [])
  ∷ (fin 3 ∷ fin 0 ∷ fin 2 ∷ inf   ∷ [])
  ∷ (fin 1 ∷ fin 2 ∷ fin 0 ∷ inf   ∷ [])
  ∷ (inf   ∷ inf   ∷ inf   ∷ fin 0 ∷ [])
  ∷ []

floydWarshall-g4 : toRows 4 (LossMatrix.floydWarshall 4 g4) ≡ g4-expected
floydWarshall-g4 = refl

star-g4 : toRows 4 (LossMatrix.matStar 4 g4) ≡ g4-expected
star-g4 = refl

----------------------------------------------------------------------
-- Loss, 3 vertices, no edges: the closure is the identity.
empty3 : Fin 3 → Fin 3 → Grade
empty3 _ _ = inf

empty3-expected : List (List Grade)
empty3-expected =
    (fin 0 ∷ inf   ∷ inf   ∷ [])
  ∷ (inf   ∷ fin 0 ∷ inf   ∷ [])
  ∷ (inf   ∷ inf   ∷ fin 0 ∷ [])
  ∷ []

floydWarshall-empty3 : toRows 3 (LossMatrix.floydWarshall 3 empty3) ≡ empty3-expected
floydWarshall-empty3 = refl

----------------------------------------------------------------------
-- MinMax, 3 vertices; vertex 2 has no outgoing edge.
--   0 →(5) 1,  1 →(3) 2,  0 →(9) 2
-- Bottlenecks: from 0: 0, 5, 5 (0→1→2 has worst hop 5, beating the direct 9)
--              from 1: unreachable, 0, 3
--              from 2: only itself.
b3 : Fin 3 → Fin 3 → Grade
b3 = fromRows 3
  ( (inf ∷ fin 5 ∷ fin 9 ∷ [])
  ∷ (inf ∷ inf   ∷ fin 3 ∷ [])
  ∷ (inf ∷ inf   ∷ inf   ∷ [])
  ∷ [] )

b3-expected : List (List Grade)
b3-expected =
    (fin 0 ∷ fin 5 ∷ fin 5 ∷ [])
  ∷ (inf   ∷ fin 0 ∷ fin 3 ∷ [])
  ∷ (inf   ∷ inf   ∷ fin 0 ∷ [])
  ∷ []

floydWarshall-b3 : toRows 3 (MinMaxMatrix.floydWarshall 3 b3) ≡ b3-expected
floydWarshall-b3 = refl

star-b3 : toRows 3 (MinMaxMatrix.matStar 3 b3) ≡ b3-expected
star-b3 = refl
