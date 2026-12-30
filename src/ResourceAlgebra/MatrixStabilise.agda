{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Walks, cycle-cutting, and stabilisation of the truncated Kleene star.
--
--   stabilises      if 𝟙 is the greatest grade, the partial sums of an n × n
--                   matrix stop growing at n:  S(n+1) ≈ S(n)
--   star-fixpoint   so matStar A ≈ I ⊕ A·matStar A, and (star-fixpointʳ)
--                   matStar A ≈ I ⊕ matStar A·A, and matStar A is the least
--                   solution (star-least-fixpoint)
--
-- The standard theorem that the Kleene star of an n × n matrix over a
-- dioid whose unit is its top exists and equals I ⊕ A ⊕ … ⊕ A^(n-1) (only
-- walks without a repeated vertex matter); the algebra behind
-- Bellman–Ford and Floyd–Warshall for non-negative weights.  Not new.
--
-- Agda leg of tropical-types' Resource/Walks.lean, Resource/CycleCut.lean
-- and Resource/Stabilise.lean (matPowSum_stabilises,
-- matStar_fixpoint_of_unitAbsorbs, matStar_fixpoint_right,
-- matStar_least_fixpoint, matPowSum_eq_matStar).  Differences the two
-- interfaces force, beyond those listed in Matrix.agda:
--
--   * The hypothesis is `greatest : ∀ a → a ≼ 𝟙` (a ⊕ 𝟙 ≡ 𝟙), the form
--     Star.agda's unit-top-star already uses.  Lean's UnitAbsorbs is
--     `one ⊞ c = one`; the two differ by commutativity of ⊕ only.
--   * The walks characterisation is stated in the order, not as a sum over
--     an enumeration: walk-≼-pow (every walk of length p is below A^p) and
--     pow-lub (A^p is the least such bound).  Lean's matPow_eq_walkSum is
--     an equation with a sum over the list allSeqs n p.  With idempotent ⊕
--     the two say the same; no list of all sequences is built here.
--   * Cycle-cutting drops the walk up to a repeated vertex (cut-here,
--     shortcut) and returns the shorter walk with the comparison, where
--     Lean splits the list as w₁ ++ c ++ w₂ (exists_cycle_of_not_nodup)
--     and compares open weights (cycle_cut, walkWeight_eq_openWeight).
--     openWeight and endVertex have no counterpart here.
--   * Strong induction on the walk length is by a fuel argument.
open import ResourceAlgebra.Core

module ResourceAlgebra.MatrixStabilise
  (R : ResourceAlgebra) (D : IsDioid R) (Z : IsAnnihilating R) where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Finite
open import ResourceAlgebra.MatrixStar R D Z public

----------------------------------------------------------------------
-- ℕ comparisons used below
≤-suc : ∀ m → m ≤ suc m
≤-suc zero    = z≤n
≤-suc (suc m) = s≤s (≤-suc m)

s≰z : ∀ {m} {C : Set} → suc m ≤ zero → C
s≰z (le ())

lt-or-ge : ∀ a b → (suc a ≤ b) ⊎ (b ≤ a)
lt-or-ge a       zero    = inj₂ z≤n
lt-or-ge zero    (suc b) = inj₁ (s≤s z≤n)
lt-or-ge (suc a) (suc b) =
  either (λ p → inj₁ (s≤s p)) (λ q → inj₂ (s≤s q)) (lt-or-ge a b)

≤-split : ∀ p q → p ≤ q → (p ≡ q) ⊎ (suc p ≤ q)
≤-split zero    zero    _ = inj₁ refl
≤-split zero    (suc q) _ = inj₂ (s≤s z≤n)
≤-split (suc p) zero    (le ())
≤-split (suc p) (suc q) h =
  either (λ e → inj₁ (cong suc e)) (λ l → inj₂ (s≤s l)) (≤-split p q (≤-pred h))

----------------------------------------------------------------------
module Walks (n : Nat) where
  open Star n public

  -- Weight of the walk i → w₀ → w₁ → …, required to end at j.
  walkWeight : Matrix → Fin n → List (Fin n) → Fin n → Grade
  walkWeight A i []       j = matId i j
  walkWeight A i (k ∷ ks) j = A i k ⊗ walkWeight A k ks j

  -- Every walk of length p is below A^p …
  walk-≼-pow : ∀ A w i j → walkWeight A i w j ≼ matPow A (length w) i j
  walk-≼-pow A []       i j = ≼-refl _
  walk-≼-pow A (k ∷ ks) i j =
    ≼-trans (⊗-monoˡ (A i k) (walk-≼-pow A ks k j))
            (entry-≼-matMul A (matPow A (length ks)) i k j)

  -- … and A^p is the least bound of the walks of length p (stated with a
  -- left factor x, which the induction needs).
  pow-lub : ∀ A p x k j c
          → (∀ w → length w ≡ p → (x ⊗ walkWeight A k w j) ≼ c)
          → (x ⊗ matPow A p k j) ≼ c
  pow-lub A zero    x k j c h = h [] refl
  pow-lub A (suc p) x k j c h =
    subst (λ z → z ≼ c)
      (sym (sum-distribˡ n x (λ l → A k l ⊗ matPow A p l j)))
      (sum-least n (λ l → x ⊗ (A k l ⊗ matPow A p l j)) c
        (λ l → subst (λ z → z ≼ c) (S.assoc x (A k l) (matPow A p l j))
          (pow-lub A p (x ⊗ A k l) l j c
            (λ w e → subst (λ z → z ≼ c)
                       (sym (S.assoc x (A k l) (walkWeight A l w j)))
                       (h (l ∷ w) (cong suc e))))))

  -- A partial sum is above each power it contains.
  pow-≼-powSum : ∀ A p q → suc p ≤ q → matPow A p ≼ₘ matPowSum A q
  pow-≼-powSum A p zero    (le ())
  pow-≼-powSum A p (suc q) lt i j =
    either
      (λ e → subst (λ v → matPow A v i j ≼ matPowSum A (suc q) i j) (sym e)
               (⊕-upperˡ _ _))
      (λ l → ≼-trans (pow-≼-powSum A p q l i j) (⊕-upperʳ _ _))
      (≤-split p q (≤-pred lt))

----------------------------------------------------------------------
module Stabilise (n : Nat) (greatest : ∀ a → ResourceAlgebra._≼_ R a (ResourceAlgebra.𝟙 R)) where
  open Walks n public

  -- When 𝟙 is the greatest grade, a left factor only lowers a product.
  ⊗-dropˡ : ∀ c y → (c ⊗ y) ≼ y
  ⊗-dropˡ c y = subst (λ z → (c ⊗ y) ≼ z) (S.unitˡ y) (⊗-monoʳ y (greatest c))

  -- The rest of a walk after an occurrence of i.
  after : (i : Fin n) (w : List (Fin n)) → i ∈ w → List (Fin n)
  after i []       ()
  after i (k ∷ ks) (inj₁ _) = ks
  after i (k ∷ ks) (inj₂ p) = after i ks p

  length-after : ∀ i w p → suc (length (after i w p)) ≤ length w
  length-after i []       ()
  length-after i (k ∷ ks) (inj₁ _) = ≤-refl _
  length-after i (k ∷ ks) (inj₂ p) =
    ≤-trans (length-after i ks p) (≤-suc (length ks))

  -- Cycle-cutting: a walk from s that passes through i is below the walk
  -- that starts at i and follows the rest.
  cut-here : ∀ A s i w (p : i ∈ w) j
           → walkWeight A s w j ≼ walkWeight A i (after i w p) j
  cut-here A s i []       ()
  cut-here A s i (k ∷ ks) (inj₁ e) j =
    subst (λ v → (A s k ⊗ walkWeight A k ks j) ≼ walkWeight A v ks j) (sym e)
      (⊗-dropˡ (A s k) (walkWeight A k ks j))
  cut-here A s i (k ∷ ks) (inj₂ p) j =
    ≼-trans (⊗-dropˡ (A s k) (walkWeight A k ks j)) (cut-here A k i ks p j)

  -- A strictly shorter walk from i that is above the walk along w.
  Shorter : Matrix → Fin n → List (Fin n) → Set
  Shorter A i w =
    Σ (List (Fin n)) (λ w' →
      (suc (length w') ≤ length w) ×
      (∀ j → walkWeight A i w j ≼ walkWeight A i w' j))

  private
    extend : ∀ A i k ks → Shorter A k ks → Shorter A i (k ∷ ks)
    extend A i k ks (w' , lt , h) =
      (k ∷ w') , s≤s lt , (λ j → ⊗-monoˡ (A i k) (h j))

  -- A walk whose vertices (start included) repeat can be shortened.
  shortcut : ∀ A i w → Dup (i ∷ w) → Shorter A i w
  shortcut A i w        (inj₁ p) = after i w p , length-after i w p , cut-here A i i w p
  shortcut A i []       (inj₂ ())
  shortcut A i (k ∷ ks) (inj₂ d) = extend A i k ks (shortcut A k ks d)

  -- Every walk, of any length, is below the truncated star: a walk shorter
  -- than n is below a power the sum contains; a longer one repeats a vertex
  -- (pigeonhole) and is below a shorter walk.  The fuel bounds the length.
  absorbed : ∀ A i j fuel w → length w ≤ fuel
           → walkWeight A i w j ≼ matPowSum A n i j
  absorbed-step : ∀ A i j fuel w → length w ≤ fuel → Shorter A i w
                → walkWeight A i w j ≼ matPowSum A n i j

  absorbed A i j fuel w lew =
    either
      (λ lt → ≼-trans (walk-≼-pow A w i j) (pow-≼-powSum A (length w) n lt i j))
      (λ ge → absorbed-step A i j fuel w lew
                (shortcut A i w (pigeonhole n (i ∷ w) (s≤s ge))))
      (lt-or-ge (length w) n)

  absorbed-step A i j zero    w lew (w' , lt , h) = s≰z (≤-trans lt lew)
  absorbed-step A i j (suc f) w lew (w' , lt , h) =
    ≼-trans (h j) (absorbed A i j f w' (≤-pred (≤-trans lt lew)))

  -- Stabilisation.
  stabilises : ∀ A → matPowSum A (suc n) ≈ matPowSum A n
  stabilises A i j =
    subst (λ z → z ≼ matPowSum A n i j) (S.unitˡ _)
      (pow-lub A n 𝟙 i j (matPowSum A n i j)
        (λ w _ → subst (λ z → z ≼ matPowSum A n i j) (sym (S.unitˡ _))
                   (absorbed A i j (length w) w (≤-refl _))))

  -- The star solves both unfolding equations …
  star-fixpoint : ∀ A → matStar A ≈ matAdd matId (matMul A (matStar A))
  star-fixpoint A = fixpoint A n (stabilises A)

  star-fixpointʳ : ∀ A → matStar A ≈ matAdd matId (matMul (matStar A) A)
  star-fixpointʳ A = fixpointʳ A n (stabilises A)

  -- … the partial sums are constant from n on …
  powSum-eq-star : ∀ A k → matPowSum A (k + n) ≈ matStar A
  powSum-eq-star A = stable A n (stabilises A)

  -- … and it is the least solution.
  star-least-fixpoint : ∀ A
    → (matStar A ≈ matAdd matId (matMul A (matStar A)))
    × (∀ X → matAdd matId (matMul A X) ≼ₘ X → matStar A ≼ₘ X)
  star-least-fixpoint A = star-fixpoint A , star-least A
