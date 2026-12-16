{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module ResetRemembersLevel where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Drift
open import ResourceAlgebra.Instances.SignedHWM
open import ResourceAlgebra.Instances.Reset

-- Must fail: a reset to 5 from level 9 leaves the level at 5, not 9
-- (reset-level, reset-forgets).  The peak 9 is kept (reset-peak).
-- EXPECT: 5 != 9 of type Nat
invalid : drift (act (level 9) (reset 0 5)) ≡ pk 9
invalid = refl
