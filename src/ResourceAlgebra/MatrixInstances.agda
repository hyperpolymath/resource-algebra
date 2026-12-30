{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- The matrix layer at the two instances whose unit is the greatest grade:
-- Loss (min-plus: least cost) and MinMax (bottleneck).  Both are
-- annihilating dioids with 𝟙 = fin 0 on top, so at both the truncated star
-- is the least solution of X ≈ I ⊕ A·X and Floyd–Warshall computes it.
--
-- Agda leg of tropical-types' minplus_unitAbsorbs / minmax_unitAbsorbs and
-- minplus_star_fixpoint / minmax_star_fixpoint.  tropical-types calls
-- Loss "MinPlus".  MaxPlus is absent on purpose: its unit is not the
-- greatest grade and it has no star (Star.agda, MaxPlus-no-star).
module ResourceAlgebra.MatrixInstances where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Core
open import ResourceAlgebra.Finite
open import ResourceAlgebra.Instances.Loss
  using (Loss; Loss-dioid; Loss-annihilating; fin; inf; _⊓g_)
open import ResourceAlgebra.Instances.MinMax
  using (MinMax; MinMax-dioid; MinMax-annihilating)
open import ResourceAlgebra.Star using (Loss-unit-top)
import ResourceAlgebra.FloydWarshall

-- MinMax shares Loss's carrier, alternatives and unit, so the same proof
-- shows its unit is the greatest grade.
MinMax-unit-top : ∀ a → a ⊓g fin 0 ≡ fin 0
MinMax-unit-top = Loss-unit-top

module LossMatrix (n : Nat) =
  ResourceAlgebra.FloydWarshall.FW Loss Loss-dioid Loss-annihilating n Loss-unit-top

module MinMaxMatrix (n : Nat) =
  ResourceAlgebra.FloydWarshall.FW MinMax MinMax-dioid MinMax-annihilating n MinMax-unit-top

-- The two headline statements, spelled out at Loss.
Loss-star-fixpoint : ∀ n (A : LossMatrix.Matrix n)
  → LossMatrix._≈_ n (LossMatrix.matStar n A)
      (LossMatrix.matAdd n (LossMatrix.matId n)
        (LossMatrix.matMul n A (LossMatrix.matStar n A)))
Loss-star-fixpoint n = LossMatrix.star-fixpoint n

Loss-floydWarshall : ∀ n (A : LossMatrix.Matrix n)
  → LossMatrix._≈_ n (LossMatrix.floydWarshall n A) (LossMatrix.matStar n A)
Loss-floydWarshall n = LossMatrix.floydWarshall-≈-star n

-- And at MinMax.
MinMax-star-fixpoint : ∀ n (A : MinMaxMatrix.Matrix n)
  → MinMaxMatrix._≈_ n (MinMaxMatrix.matStar n A)
      (MinMaxMatrix.matAdd n (MinMaxMatrix.matId n)
        (MinMaxMatrix.matMul n A (MinMaxMatrix.matStar n A)))
MinMax-star-fixpoint n = MinMaxMatrix.star-fixpoint n

MinMax-floydWarshall : ∀ n (A : MinMaxMatrix.Matrix n)
  → MinMaxMatrix._≈_ n (MinMaxMatrix.floydWarshall n A) (MinMaxMatrix.matStar n A)
MinMax-floydWarshall n = MinMaxMatrix.floydWarshall-≈-star n
