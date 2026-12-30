{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- STATUS: DESIGNED.  The signed high-water mark with resets: Affine SHWM.
--
-- A state is a signed grade read absolutely: the peak so far and the
-- current level.  Two kinds of step act on it.
--
--   grow d      the level rises by d.  The linear part of the algebra.
--   reset s r   the level first rises by s (the work of resetting), then
--               becomes r whatever it was.  The constant part.  Its linear
--               component has drift −∞: nothing after the reset is reached
--               from the entry level.
--
-- Proved: what each step does to the peak and to the level (R-1, R-2);
-- when a reset fits under a bound (R-3); a history is graded segment by
-- segment (R-4).
-- The peak is never forgotten by a reset; the level is.
--
-- Not occupancy-types' algebra, and not adopted downstream.  First use:
-- hyperpolymath/thread-steward, where a reset is a context compaction.
module ResourceAlgebra.Instances.Reset where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Core
open import ResourceAlgebra.Drift
open import ResourceAlgebra.Instances.SignedHWM
open import ResourceAlgebra.Affine
open Ext SHWM SHWM-dioid SHWM-absorbˡ public

Reset : ResourceAlgebra
Reset = Affine

Reset-dioid : IsDioid Reset
Reset-dioid = Affine-dioid

-- The state with peak P and level u.
state : (P u : Nat) → u ≤ P → Grade
state P u b = shwm P (pk u) (_≤_.unle b)

-- A level reached from nothing: it is its own peak.
level : Nat → Grade
level u = state u u (≤-refl u)

grow : Nat → Aff
grow d = lin (level d)

reset : (s r : Nat) → Aff
reset s r = shwm s −∞ tt , level r

----------------------------------------------------------------------
-- R-1: growing by d
grow-peak : ∀ P u b d → peak (act (state P u b) (grow d)) ≡ max P (u + d)
grow-peak P u b d =
  trans (max-zeroʳ _) (cong clamp (sym (pk-max P (u + d))))

grow-level : ∀ P u b d → drift (act (state P u b) (grow d)) ≡ pk (u + d)
grow-level P u b d = refl

----------------------------------------------------------------------
-- R-2: resetting to r with overhead s
reset-peak : ∀ P u b s r
           → peak (act (state P u b) (reset s r)) ≡ max (max P (u + s)) r
reset-peak P u b s r =
  cong (λ z → max z r) (cong clamp (sym (pk-max P (u + s))))

reset-level : ∀ P u b s r → drift (act (state P u b) (reset s r)) ≡ pk r
reset-level P u b s r = refl

-- Two growths are one growth: the linear part is a monoid embedding.
grow-+ : ∀ d e → drift (fst (grow d ⊗a grow e)) ≡ pk (d + e)
grow-+ d e = refl

-- After a reset, what came before it does not move the level.
reset-forgets : ∀ P u b P' u' b' s r
              → drift (act (state P u b) (reset s r))
              ≡ drift (act (state P' u' b') (reset s r))
reset-forgets P u b P' u' b' s r = refl

----------------------------------------------------------------------
-- R-3: when a reset fits under a bound W.  The peak after it is below W
-- exactly when the old peak, the level plus the overhead, and the residue
-- all are.
reset-fits : ∀ P u b s r W → P ≤ W → u + s ≤ W → r ≤ W
           → peak (act (state P u b) (reset s r)) ≤ W
reset-fits P u b s r W pw uw rw =
  subst (_≤ W) (sym (reset-peak P u b s r)) (max-lub (max-lub pw uw) rw)

reset-needs : ∀ P u b s r W
            → peak (act (state P u b) (reset s r)) ≤ W → u + s ≤ W
reset-needs P u b s r W h =
  ≤-trans (≤-max-right P (u + s))
  (≤-trans (≤-max-left (max P (u + s)) r)
           (subst (_≤ W) (reset-peak P u b s r) h))

----------------------------------------------------------------------
-- R-4: a history is a list of steps; its grade is their product, and the
-- grade of a concatenation is the product of the grades.  So a history
-- may be summarised segment by segment, in any grouping.
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_
_++_ : List Aff → List Aff → List Aff
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

run : List Aff → Aff
run []       = 𝟙a
run (x ∷ xs) = x ⊗a run xs

run-++ : ∀ xs ys → run (xs ++ ys) ≡ run xs ⊗a run ys
run-++ []       ys = sym (⊗a-unitˡ (run ys))
run-++ (x ∷ xs) ys =
  trans (cong (x ⊗a_) (run-++ xs ys)) (sym (⊗a-assoc x (run xs) (run ys)))

-- Acting with a history is acting with its steps in order.
act-run : ∀ x f fs → act x (run (f ∷ fs)) ≡ act (act x f) (run fs)
act-run x f fs = act-⊗ x f (run fs)
