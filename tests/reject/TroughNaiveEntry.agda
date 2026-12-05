{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module TroughNaiveEntry where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Trough

-- Must fail: the (max, min, max) summary of "lose 1 or gain 1" keeps drift
-- +1 and trough −1, so after a suffix that loses 2 it reports trough
-- min (−1) (1 − 2) = −1, entry 1.  The run "lose 1, lose 2" needs entry 3,
-- and the trough grade says 3 (entries-differ).
-- EXPECT: 3 != 1 of type Nat
invalid : entry (lose-or-gain ⊗T lose-two) ≡ 1
invalid = refl
