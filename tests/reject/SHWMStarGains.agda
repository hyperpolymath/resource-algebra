{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module SHWMStarGains where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.SignedHWM
open import ResourceAlgebra.Star

-- Must fail: the loop grade of D-9 covers bodies that do not gain.  A body
-- that gains 1 (alloc-one) has no fixed point (D-10), so star-s is not
-- one: one more turn after it climbs to peak 2.
-- EXPECT: 2 != 1 of type Nat
invalid : 𝟙s ⊕s (alloc-one ⊗s star-s alloc-one) ≡ star-s alloc-one
invalid = refl
