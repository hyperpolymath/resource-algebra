{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module FloydWarshallKeepsDirectEdge where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Finite
open import ResourceAlgebra.Instances.Loss using (Grade; fin; inf)
open import ResourceAlgebra.MatrixInstances

-- Three vertices at Loss (least cost): 0 →(1) 1, 1 →(2) 2, 0 →(5) 2.
row : Grade → Grade → Grade → Fin 3 → Grade
row a b c = either (λ _ → a) (either (λ _ → b) (either (λ _ → c) (λ ())))

m : Fin 3 → Fin 3 → Grade
m = either (λ _ → row inf (fin 1) (fin 5))
      (either (λ _ → row inf inf (fin 2))
        (either (λ _ → row inf inf inf) (λ ())))

-- Must fail: the closure takes the cheaper two-hop route 0 → 1 → 2 at
-- cost 3, not the direct edge at cost 5.  Accepting this would mean
-- floydWarshall returns its input's entry and closes nothing.
-- EXPECT: 3 != 5 of type Nat
invalid : LossMatrix.floydWarshall 3 m (inj₁ tt) (inj₂ (inj₂ (inj₁ tt))) ≡ fin 5
invalid = refl
