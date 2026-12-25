{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Matrix powers, their partial sums, and the truncated Kleene star
--   matStar A = I ⊕ A ⊕ … ⊕ A^(n-1)        for an n × n matrix A.
--
-- Agda leg of tropical-types' Resource/MatAlgebra.lean (matPowSum_succ),
-- Resource/MatIdentity.lean (matPow_add, matPow_succ_right),
-- Resource/StarFixpoint.lean, Resource/StarRight.lean and
-- Resource/StarLeast.lean.  Statement by statement:
--
--   bellman          matPowSum_succ         S(p+1) ≈ I ⊕ A·S(p)
--   bellmanʳ         matPowSum_succ_right   S(p+1) ≈ I ⊕ S(p)·A
--   matPow-add       matPow_add             A^(p+q) ≈ A^p · A^q
--   matPow-succʳ     matPow_succ_right      A^(p+1) ≈ A^p · A
--   stable           matPowSum_stable       one repeated step stabilises
--   fixpoint(ʳ)      matPowSum_fixpoint(_right)
--   fixpoint-unfold  fixpoint_unfold        X ≈ S(p) ⊕ A^p·X for a solution X
--   powSum-least     matPowSum_le_of_prefixpoint
--   star-least       matStar_le_of_prefixpoint
--
-- Differences forced by the interfaces (Matrix.agda lists the general
-- ones): `stable` is indexed k + p where Lean has p + k, so that the
-- recursion follows Agda's _+_; and the leastness results need no
-- idempotence hypothesis here because Core's ⊕ is always idempotent (Lean
-- takes it as a hypothesis and refutes the statement without it, which
-- cannot be stated over this interface).
open import ResourceAlgebra.Core

module ResourceAlgebra.MatrixStar
  (R : ResourceAlgebra) (D : IsDioid R) (Z : IsAnnihilating R) where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Finite
open import ResourceAlgebra.Matrix R D Z public

module Star (n : Nat) where
  open MatLaws n public

  matPow : Matrix → Nat → Matrix
  matPow A zero    = matId
  matPow A (suc p) = matMul A (matPow A p)

  -- I ⊕ A ⊕ … ⊕ A^(p-1); the empty sum is the zero matrix.
  matPowSum : Matrix → Nat → Matrix
  matPowSum A zero    = matZero
  matPowSum A (suc p) = matAdd (matPow A p) (matPowSum A p)

  -- The truncated Kleene star.
  matStar : Matrix → Matrix
  matStar A = matPowSum A n

  --------------------------------------------------------------------
  -- Powers
  matPow-succʳ : ∀ A p → matPow A (suc p) ≈ matMul (matPow A p) A
  matPow-succʳ A zero    i j = trans (matMul-idʳ A i j) (sym (matMul-idˡ A i j))
  matPow-succʳ A (suc p) i j =
    trans (matMul-congʳ A (matPow-succʳ A p) i j)
          (sym (matMul-assoc A (matPow A p) A i j))

  matPow-add : ∀ A p q → matPow A (p + q) ≈ matMul (matPow A p) (matPow A q)
  matPow-add A zero    q i j = sym (matMul-idˡ (matPow A q) i j)
  matPow-add A (suc p) q i j =
    trans (matMul-congʳ A (matPow-add A p q) i j)
          (sym (matMul-assoc A (matPow A p) (matPow A q) i j))

  --------------------------------------------------------------------
  -- The Bellman recurrences
  bellman : ∀ A p → matPowSum A (suc p) ≈ matAdd matId (matMul A (matPowSum A p))
  bellman A zero    i j = cong (matId i j ⊕_) (sym (matMul-zeroʳ A i j))
  bellman A (suc p) i j =
    trans (cong (matPow A (suc p) i j ⊕_) (bellman A p i j))
    (trans (⊕-swapˡ _ _ _)
           (cong (matId i j ⊕_)
                 (sym (matMul-distribˡ A (matPow A p) (matPowSum A p) i j))))

  bellmanʳ : ∀ A p → matPowSum A (suc p) ≈ matAdd matId (matMul (matPowSum A p) A)
  bellmanʳ A zero    i j = cong (matId i j ⊕_) (sym (matMul-zeroˡ A i j))
  bellmanʳ A (suc p) i j =
    trans (cong (matPow A (suc p) i j ⊕_) (bellmanʳ A p i j))
    (trans (⊕-swapˡ _ _ _)
           (cong (matId i j ⊕_)
                 (trans (cong (_⊕ matMul (matPowSum A p) A i j) (matPow-succʳ A p i j))
                        (sym (matMul-distribʳ (matPow A p) (matPowSum A p) A i j)))))

  --------------------------------------------------------------------
  -- One repeated step stabilises the partial sums
  stable-step : ∀ A p → matPowSum A (suc p) ≈ matPowSum A p
              → matPowSum A (suc (suc p)) ≈ matPowSum A (suc p)
  stable-step A p h i j =
    trans (bellman A (suc p) i j)
    (trans (cong (matId i j ⊕_) (matMul-congʳ A h i j))
           (sym (bellman A p i j)))

  stable-steps : ∀ A p → matPowSum A (suc p) ≈ matPowSum A p
               → ∀ k → matPowSum A (suc (k + p)) ≈ matPowSum A (k + p)
  stable-steps A p h zero    = h
  stable-steps A p h (suc k) = stable-step A (k + p) (stable-steps A p h k)

  stable : ∀ A p → matPowSum A (suc p) ≈ matPowSum A p
         → ∀ k → matPowSum A (k + p) ≈ matPowSum A p
  stable A p h zero    i j = refl
  stable A p h (suc k) i j = trans (stable-steps A p h k i j) (stable A p h k i j)

  fixpoint : ∀ A p → matPowSum A (suc p) ≈ matPowSum A p
           → matPowSum A p ≈ matAdd matId (matMul A (matPowSum A p))
  fixpoint A p h i j = trans (sym (h i j)) (bellman A p i j)

  fixpointʳ : ∀ A p → matPowSum A (suc p) ≈ matPowSum A p
            → matPowSum A p ≈ matAdd matId (matMul (matPowSum A p) A)
  fixpointʳ A p h i j = trans (sym (h i j)) (bellmanʳ A p i j)

  --------------------------------------------------------------------
  -- Solutions of X ≈ I ⊕ A·X
  fixpoint-unfold : ∀ A X → X ≈ matAdd matId (matMul A X)
                  → ∀ p → X ≈ matAdd (matPowSum A p) (matMul (matPow A p) X)
  fixpoint-unfold A X hX zero    i j = sym (trans (A.unitˡ _) (matMul-idˡ X i j))
  fixpoint-unfold A X hX (suc p) i j =
    trans (fixpoint-unfold A X hX p i j)
    (trans (cong (matPowSum A p i j ⊕_) h1)
    (trans (sym (A.assoc _ _ _)) (cong (_⊕ matMul (matPow A (suc p)) X i j) (A.comm _ _))))
    where
    h1 : matMul (matPow A p) X i j
         ≡ matPow A p i j ⊕ matMul (matPow A (suc p)) X i j
    h1 = trans (matMul-congʳ (matPow A p) hX i j)
         (trans (matMul-distribˡ (matPow A p) matId (matMul A X) i j)
                (cong₂ _⊕_ (matMul-idʳ (matPow A p) i j)
                   (trans (sym (matMul-assoc (matPow A p) A X i j))
                          (matMul-congˡ X (λ a b → sym (matPow-succʳ A p a b)) i j))))

  -- Every partial sum, and so the star, is below every pre-fixed point.
  powSum-least : ∀ A X → matAdd matId (matMul A X) ≼ₘ X → ∀ p → matPowSum A p ≼ₘ X
  powSum-least A X hX zero    i j = 𝟘-least _
  powSum-least A X hX (suc p) i j =
    subst (λ z → z ≼ X i j) (sym (bellman A p i j))
      (⊕-least (≼-trans (⊕-upperˡ (matId i j) (matMul A X i j)) (hX i j))
               (≼-trans (matMul-monoˡ A (powSum-least A X hX p) i j)
                        (≼-trans (⊕-upperʳ (matId i j) (matMul A X i j)) (hX i j))))

  star-least : ∀ A X → matAdd matId (matMul A X) ≼ₘ X → matStar A ≼ₘ X
  star-least A X hX = powSum-least A X hX n
