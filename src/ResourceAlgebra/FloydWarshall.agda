{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Floyd–Warshall over a dioid whose unit is its greatest grade.
--
--   fwStep k D          D'(i,j) = D(i,j) ⊕ D(i,k) ⊗ D(k,j)
--   floydWarshall A     start from I ⊕ A, eliminate every vertex once
--   floydWarshall-≈-star   floydWarshall A ≈ matStar A
--
-- The classical correctness theorem for Floyd–Warshall (Roy 1959, Floyd
-- 1962, Warshall 1962) in its semiring form (Carré; Lehmann 1977;
-- Gondran–Minoux), for dioids whose unit is the top, where the pivot's
-- own star is 𝟙 and drops out of the step.  Not new.  The general step
-- with the pivot star, in-place update and complexity are not covered.
--
-- Agda leg of tropical-types' Resource/FloydWarshall.lean
-- (floydWarshall_eq_matStar), by the same proof: antisymmetry of ≼; the
-- star is a transitive upper bound that every step respects; the result
-- is transitive through every eliminated pivot (fwRun-trans), hence a
-- pre-fixed point above the least one.  Differences forced here, beyond
-- Matrix.agda's: the statement is pointwise (≈); fwRun is a recursion on
-- the pivot list (Lean: List.foldl, the same function); the pivot set of
-- the invariant is a type family with ⊎ where Lean has Prop and ∨.
-- Lean's refutation at max-plus (floydWarshall_ne_matStar_maxplus) is not
-- ported: Star.agda's MaxPlus-no-star already records that max-plus has
-- no star.
open import ResourceAlgebra.Core

module ResourceAlgebra.FloydWarshall
  (R : ResourceAlgebra) (D : IsDioid R) (Z : IsAnnihilating R) where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Finite
open import ResourceAlgebra.MatrixStabilise R D Z public

----------------------------------------------------------------------
-- A product of two binary joins is below T when its four terms are.
prod4 : ∀ {a b c d T} → (a ⊗ c) ≼ T → (a ⊗ d) ≼ T → (b ⊗ c) ≼ T → (b ⊗ d) ≼ T
      → ((a ⊕ b) ⊗ (c ⊕ d)) ≼ T
prod4 {a} {b} {c} {d} {T} t1 t2 t3 t4 =
  subst (λ z → z ≼ T)
    (sym (trans (distribʳ a b (c ⊕ d)) (cong₂ _⊕_ (distribˡ a c d) (distribˡ b c d))))
    (⊕-least (⊕-least t1 t2) (⊕-least t3 t4))

mul4 : ∀ x y z w → (x ⊗ y) ⊗ (z ⊗ w) ≡ x ⊗ ((y ⊗ z) ⊗ w)
mul4 x y z w = trans (S.assoc x y (z ⊗ w)) (cong (x ⊗_) (sym (S.assoc y z w)))

----------------------------------------------------------------------
module FW (n : Nat) (greatest : ∀ a → ResourceAlgebra._≼_ R a (ResourceAlgebra.𝟙 R)) where
  open Stabilise n greatest public

  -- One elimination step with pivot k.
  fwStep : Fin n → Matrix → Matrix
  fwStep k D i j = D i j ⊕ (D i k ⊗ D k j)

  -- Eliminate the pivots of a list, in order.
  fwRun : List (Fin n) → Matrix → Matrix
  fwRun []       D = D
  fwRun (k ∷ ks) D = fwRun ks (fwStep k D)

  -- Floyd–Warshall: start from I ⊕ A, eliminate every vertex once.
  floydWarshall : Matrix → Matrix
  floydWarshall A = fwRun (allFin n) (matAdd matId A)

  --------------------------------------------------------------------
  -- Steps only increase
  ≼-fwRun : ∀ ks D → D ≼ₘ fwRun ks D
  ≼-fwRun []       D i j = ≼-refl _
  ≼-fwRun (k ∷ ks) D i j = ≼-trans (⊕-upperˡ _ _) (≼-fwRun ks (fwStep k D) i j)

  --------------------------------------------------------------------
  -- Steps stay below any transitive upper bound
  Transitive : Matrix → Set
  Transitive T = ∀ i k j → (T i k ⊗ T k j) ≼ T i j

  fwStep-≼ : ∀ T → Transitive T → ∀ k D → D ≼ₘ T → fwStep k D ≼ₘ T
  fwStep-≼ T hT k D hD i j =
    ⊕-least (hD i j) (≼-trans (⊗-mono (hD i k) (hD k j)) (hT i k j))

  fwRun-≼ : ∀ T → Transitive T → ∀ ks D → D ≼ₘ T → fwRun ks D ≼ₘ T
  fwRun-≼ T hT []       D hD = hD
  fwRun-≼ T hT (k ∷ ks) D hD = fwRun-≼ T hT ks (fwStep k D) (fwStep-≼ T hT k D hD)

  --------------------------------------------------------------------
  -- The invariant: transitivity through the eliminated pivots
  TransThrough : (Fin n → Set) → Matrix → Set
  TransThrough P D = ∀ l → P l → ∀ i j → (D i l ⊗ D l j) ≼ D i j

  ⊗-drop-mid : ∀ x c y → (x ⊗ (c ⊗ y)) ≼ (x ⊗ y)
  ⊗-drop-mid x c y = ⊗-monoˡ x (⊗-dropˡ c y)

  -- After eliminating k the matrix is transitive through k.
  step-pivot : ∀ k D i j → (fwStep k D i k ⊗ fwStep k D k j) ≼ fwStep k D i j
  step-pivot k D i j =
    prod4 hu
      (≼-trans (⊗-drop-mid (D i k) (D k k) (D k j)) hu)
      (subst (λ z → z ≼ T) (sym (S.assoc (D i k) (D k k) (D k j)))
         (≼-trans (⊗-drop-mid (D i k) (D k k) (D k j)) hu))
      (subst (λ z → z ≼ T) (sym (mul4 (D i k) (D k k) (D k k) (D k j)))
         (≼-trans (⊗-drop-mid (D i k) (D k k ⊗ D k k) (D k j)) hu))
    where
    T : Grade
    T = D i j ⊕ (D i k ⊗ D k j)
    hu : (D i k ⊗ D k j) ≼ T
    hu = ⊕-upperʳ (D i j) (D i k ⊗ D k j)

  -- Eliminating k keeps transitivity through a vertex that already had it.
  step-old : ∀ k D l → (∀ x y → (D x l ⊗ D l y) ≼ D x y)
           → ∀ i j → (fwStep k D i l ⊗ fwStep k D l j) ≼ fwStep k D i j
  step-old k D l h i j =
    prod4 (≼-trans (h i j) (⊕-upperˡ (D i j) (D i k ⊗ D k j)))
      (subst (λ z → z ≼ T) (S.assoc (D i l) (D l k) (D k j))
         (≼-trans (⊗-monoʳ (D k j) (h i k)) hu))
      (subst (λ z → z ≼ T) (sym (S.assoc (D i k) (D k l) (D l j)))
         (≼-trans (⊗-monoˡ (D i k) (h k j)) hu))
      (subst (λ z → z ≼ T) (sym (mul4 (D i k) (D k l) (D l k) (D k j)))
         (≼-trans (⊗-monoˡ (D i k) (⊗-monoʳ (D k j) (h k k)))
                  (≼-trans (⊗-drop-mid (D i k) (D k k) (D k j)) hu)))
    where
    T : Grade
    T = D i j ⊕ (D i k ⊗ D k j)
    hu : (D i k ⊗ D k j) ≼ T
    hu = ⊕-upperʳ (D i j) (D i k ⊗ D k j)

  fwStep-trans : ∀ k P D → TransThrough P D
               → TransThrough (λ l → (l ≡ k) ⊎ P l) (fwStep k D)
  fwStep-trans k P D hD l (inj₁ e) i j =
    subst (λ v → (fwStep k D i v ⊗ fwStep k D v j) ≼ fwStep k D i j) (sym e)
      (step-pivot k D i j)
  fwStep-trans k P D hD l (inj₂ p) i j = step-old k D l (hD l p) i j

  private
    reassoc : ∀ {X Y W : Set} → (X ⊎ Y) ⊎ W → Y ⊎ (X ⊎ W)
    reassoc (inj₁ (inj₁ x)) = inj₂ (inj₁ x)
    reassoc (inj₁ (inj₂ y)) = inj₁ y
    reassoc (inj₂ w)        = inj₂ (inj₂ w)

  -- After eliminating the pivots ks, the matrix is transitive through
  -- every one of them, in whatever order.
  fwRun-trans : ∀ ks P D → TransThrough P D
              → TransThrough (λ l → (l ∈ ks) ⊎ P l) (fwRun ks D)
  fwRun-trans []       P D hD l (inj₁ ())
  fwRun-trans []       P D hD l (inj₂ p) = hD l p
  fwRun-trans (k ∷ ks) P D hD l m =
    fwRun-trans ks (λ l → (l ≡ k) ⊎ P l) (fwStep k D) (fwStep-trans k P D hD)
      l (reassoc m)

  --------------------------------------------------------------------
  -- The star is transitive
  star-pre : ∀ A → matAdd matId (matMul A (matStar A)) ≼ₘ matStar A
  star-pre A i j =
    subst (λ z → z ≼ matStar A i j) (star-fixpoint A i j) (≼-refl (matStar A i j))

  star-step : ∀ A → matMul A (matStar A) ≼ₘ matStar A
  star-step A i j = ≼-trans (⊕-upperʳ (matId i j) (matMul A (matStar A) i j)) (star-pre A i j)

  star-unit : ∀ A → matId ≼ₘ matStar A
  star-unit A i j = ≼-trans (⊕-upperˡ (matId i j) (matMul A (matStar A) i j)) (star-pre A i j)

  powSum-star-≼ : ∀ A p → matMul (matPowSum A p) (matStar A) ≼ₘ matStar A
  powSum-star-≼ A zero    i j =
    subst (λ z → z ≼ matStar A i j) (sym (matMul-zeroˡ (matStar A) i j)) (𝟘-least _)
  powSum-star-≼ A (suc p) i j =
    subst (λ z → z ≼ matStar A i j) (sym eq)
      (⊕-least (≼-refl _)
         (≼-trans (matMul-monoˡ (matPowSum A p) (star-step A) i j)
                  (powSum-star-≼ A p i j)))
    where
    eq : matMul (matPowSum A (suc p)) (matStar A) i j
         ≡ matStar A i j ⊕ matMul (matPowSum A p) (matMul A (matStar A)) i j
    eq = trans (matMul-congˡ (matStar A) (bellmanʳ A p) i j)
         (trans (matMul-distribʳ matId (matMul (matPowSum A p) A) (matStar A) i j)
                (cong₂ _⊕_ (matMul-idˡ (matStar A) i j)
                           (matMul-assoc (matPowSum A p) A (matStar A) i j)))

  -- A* · A* ≼ A*
  star-transitive : ∀ A → matMul (matStar A) (matStar A) ≼ₘ matStar A
  star-transitive A = powSum-star-≼ A n

  --------------------------------------------------------------------
  -- Correctness
  floydWarshall-≼-star : ∀ A → floydWarshall A ≼ₘ matStar A
  floydWarshall-≼-star A =
    fwRun-≼ (matStar A)
      (λ i k j → ≼-trans (entry-≼-matMul (matStar A) (matStar A) i k j)
                         (star-transitive A i j))
      (allFin n) (matAdd matId A)
      (λ i j → ⊕-least (star-unit A i j)
                 (subst (λ z → z ≼ matStar A i j) (matMul-idʳ A i j)
                    (≼-trans (matMul-monoˡ A (star-unit A) i j) (star-step A i j))))

  star-≼-floydWarshall : ∀ A → matStar A ≼ₘ floydWarshall A
  star-≼-floydWarshall A = star-least A F pre
    where
    F : Matrix
    F = floydWarshall A
    I≼F : matId ≼ₘ F
    I≼F i j = ≼-trans (⊕-upperˡ (matId i j) (A i j))
                (≼-fwRun (allFin n) (matAdd matId A) i j)
    A≼F : A ≼ₘ F
    A≼F i j = ≼-trans (⊕-upperʳ (matId i j) (A i j))
                (≼-fwRun (allFin n) (matAdd matId A) i j)
    tr : TransThrough (λ l → (l ∈ allFin n) ⊎ ⊥) F
    tr = fwRun-trans (allFin n) (λ _ → ⊥) (matAdd matId A) (λ l ())
    pre : matAdd matId (matMul A F) ≼ₘ F
    pre i j =
      ⊕-least (I≼F i j)
        (sum-least n (λ k → A i k ⊗ F k j) (F i j)
           (λ k → ≼-trans (⊗-monoʳ (F k j) (A≼F i k))
                          (tr k (inj₁ (∈-allFin n k)) i j)))

  -- Floyd–Warshall computes the Kleene star.
  floydWarshall-≈-star : ∀ A → floydWarshall A ≈ matStar A
  floydWarshall-≈-star A i j =
    ≼-antisym (floydWarshall-≼-star A i j) (star-≼-floydWarshall A i j)
