{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module TroughTripleSuffices where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.Trough

-- Must fail: lose-or-gain and gain-or-dip have the same (peak, drift,
-- entry) triple (same-triple), yet after losing 2 more they need different
-- entries (T-3).  A summary that kept only the triple would equate them.
-- EXPECT: 3 != 2 of type Nat
invalid : entry (lose-or-gain ⊗T lose-two) ≡ entry (gain-or-dip ⊗T lose-two)
invalid = refl
