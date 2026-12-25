{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Square matrices over an annihilating dioid: sums over Fin n, the matrix
-- operations, and the semiring laws.
--
-- Agda leg of tropical-types' Resource/Closure.lean (definitions),
-- Resource/MatAlgebra.lean and Resource/MatIdentity.lean.  Differences the
-- two interfaces force:
--
--   * Equality of matrices is POINTWISE here (A ≈ B is ∀ i j → A i j ≡ B i j).
--     Lean states A = B and uses function extensionality (propext/Quot.sound);
--     --safe --without-K Agda has none, so every law is an entry law and
--     matMul needs explicit congruence lemmas (matMul-congˡ/ʳ).
--   * The carrier is an idempotent dioid with an annihilating 𝟘 (Core's
--     ResourceAlgebra + IsDioid + IsAnnihilating).  Lean's ResourceSemiring
--     has distributivity and annihilation built in and no idempotence, so
--     the Lean laws hold for every semiring; these hold for dioids only.
--   * Sums run over Fin n by recursion on n (sum), not over a list of
--     indices (Lean's lsum over allFins).
--   * The order is Core's _≼_ (a ⊕ b ≡ b), entrywise; Lean's Closure uses the
--     interface's own preorder ⊑ and its later modules the canonical order.
open import ResourceAlgebra.Core

module ResourceAlgebra.Matrix
  (R : ResourceAlgebra) (D : IsDioid R) (Z : IsAnnihilating R) where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Finite

open ResourceAlgebra R public
open IsDioid D public
open IsOrdered (IsDioid.ordered D) public
open IsAnnihilating Z public
module A = IsAltMonoid alt
module S = IsSeqMonoid seq

----------------------------------------------------------------------
-- ⊕ rearrangement
⊕-swapˡ : ∀ x y z → x ⊕ (y ⊕ z) ≡ y ⊕ (x ⊕ z)
⊕-swapˡ x y z =
  trans (sym (A.assoc x y z)) (trans (cong (_⊕ z) (A.comm x y)) (A.assoc y x z))

----------------------------------------------------------------------
-- Finite sums
sum : ∀ n → (Fin n → Grade) → Grade
sum zero    f = 𝟘
sum (suc n) f = f (inj₁ tt) ⊕ sum n (λ k → f (inj₂ k))

sum-cong : ∀ n {f g : Fin n → Grade} → (∀ k → f k ≡ g k) → sum n f ≡ sum n g
sum-cong zero    h = refl
sum-cong (suc n) h = cong₂ _⊕_ (h (inj₁ tt)) (sum-cong n (λ k → h (inj₂ k)))

sum-𝟘 : ∀ n → sum n (λ _ → 𝟘) ≡ 𝟘
sum-𝟘 zero    = refl
sum-𝟘 (suc n) = trans (A.unitˡ _) (sum-𝟘 n)

sum-⊕ : ∀ n (f g : Fin n → Grade)
      → sum n (λ k → f k ⊕ g k) ≡ sum n f ⊕ sum n g
sum-⊕ zero    f g = sym (A.unitˡ 𝟘)
sum-⊕ (suc n) f g =
  trans (cong ((f (inj₁ tt) ⊕ g (inj₁ tt)) ⊕_)
              (sum-⊕ n (λ k → f (inj₂ k)) (λ k → g (inj₂ k))))
        (⊕-interchange _ _ _ _)

sum-distribˡ : ∀ n x (f : Fin n → Grade)
             → x ⊗ sum n f ≡ sum n (λ k → x ⊗ f k)
sum-distribˡ zero    x f = annihilʳ x
sum-distribˡ (suc n) x f =
  trans (distribˡ x _ _)
        (cong ((x ⊗ f (inj₁ tt)) ⊕_) (sum-distribˡ n x (λ k → f (inj₂ k))))

sum-distribʳ : ∀ n (f : Fin n → Grade) x
             → sum n f ⊗ x ≡ sum n (λ k → f k ⊗ x)
sum-distribʳ zero    f x = annihilˡ x
sum-distribʳ (suc n) f x =
  trans (distribʳ _ _ x)
        (cong ((f (inj₁ tt) ⊗ x) ⊕_) (sum-distribʳ n (λ k → f (inj₂ k)) x))

-- Fubini: two iterated sums can be exchanged.
sum-swap : ∀ m n (f : Fin m → Fin n → Grade)
         → sum m (λ a → sum n (λ b → f a b)) ≡ sum n (λ b → sum m (λ a → f a b))
sum-swap zero    n f = sym (sum-𝟘 n)
sum-swap (suc m) n f =
  trans (cong (sum n (f (inj₁ tt)) ⊕_) (sum-swap m n (λ a → f (inj₂ a))))
        (sym (sum-⊕ n (f (inj₁ tt)) (λ b → sum m (λ a → f (inj₂ a) b))))

-- Each term is below the sum, and the sum is the least such bound.
term-≼-sum : ∀ n (f : Fin n → Grade) k → f k ≼ sum n f
term-≼-sum zero    f ()
term-≼-sum (suc n) f (inj₁ tt) = ⊕-upperˡ _ _
term-≼-sum (suc n) f (inj₂ k)  =
  ≼-trans (term-≼-sum n (λ k → f (inj₂ k)) k) (⊕-upperʳ _ _)

sum-least : ∀ n (f : Fin n → Grade) c → (∀ k → f k ≼ c) → sum n f ≼ c
sum-least zero    f c h = 𝟘-least c
sum-least (suc n) f c h =
  ⊕-least (h (inj₁ tt)) (sum-least n (λ k → f (inj₂ k)) c (λ k → h (inj₂ k)))

sum-mono : ∀ n {f g : Fin n → Grade} → (∀ k → f k ≼ g k) → sum n f ≼ sum n g
sum-mono n {f} {g} h = trans (sym (sum-⊕ n f g)) (sum-cong n h)

----------------------------------------------------------------------
-- Matrices of side n
module Mat (n : Nat) where

  Matrix : Set
  Matrix = Fin n → Fin n → Grade

  infix 4 _≈_ _≼ₘ_
  _≈_ : Matrix → Matrix → Set
  A ≈ B = ∀ i j → A i j ≡ B i j

  -- Entrywise order.
  _≼ₘ_ : Matrix → Matrix → Set
  A ≼ₘ B = ∀ i j → A i j ≼ B i j

  matZero : Matrix
  matZero _ _ = 𝟘

  matAdd : Matrix → Matrix → Matrix
  matAdd A B i j = A i j ⊕ B i j

  matMul : Matrix → Matrix → Matrix
  matMul A B i j = sum n (λ k → A i k ⊗ B k j)

----------------------------------------------------------------------
-- The identity matrix and the Kronecker delta sums
δ : ∀ n → Fin n → Fin n → Grade
δ zero    ()
δ (suc n) (inj₁ _) (inj₁ _) = 𝟙
δ (suc n) (inj₁ _) (inj₂ _) = 𝟘
δ (suc n) (inj₂ _) (inj₁ _) = 𝟘
δ (suc n) (inj₂ i) (inj₂ j) = δ n i j

sum-δˡ : ∀ n i (f : Fin n → Grade) → sum n (λ k → δ n i k ⊗ f k) ≡ f i
sum-δˡ zero    ()
sum-δˡ (suc n) (inj₁ tt) f =
  trans (cong₂ _⊕_ (S.unitˡ _)
          (trans (sum-cong n (λ k → annihilˡ (f (inj₂ k)))) (sum-𝟘 n)))
        (A.unitʳ _)
sum-δˡ (suc n) (inj₂ i) f =
  trans (cong₂ _⊕_ (annihilˡ _) (sum-δˡ n i (λ k → f (inj₂ k)))) (A.unitˡ _)

sum-δʳ : ∀ n (f : Fin n → Grade) j → sum n (λ k → f k ⊗ δ n k j) ≡ f j
sum-δʳ zero    f ()
sum-δʳ (suc n) f (inj₁ tt) =
  trans (cong₂ _⊕_ (S.unitʳ _)
          (trans (sum-cong n (λ k → annihilʳ (f (inj₂ k)))) (sum-𝟘 n)))
        (A.unitʳ _)
sum-δʳ (suc n) f (inj₂ j) =
  trans (cong₂ _⊕_ (annihilʳ _) (sum-δʳ n (λ k → f (inj₂ k)) j)) (A.unitˡ _)

----------------------------------------------------------------------
-- The semiring laws, entrywise
module MatLaws (n : Nat) where
  open Mat n public

  matId : Matrix
  matId = δ n

  ≈-refl : ∀ A → A ≈ A
  ≈-refl A i j = refl

  ≈-sym : ∀ {A B} → A ≈ B → B ≈ A
  ≈-sym h i j = sym (h i j)

  ≈-trans : ∀ {A B C} → A ≈ B → B ≈ C → A ≈ C
  ≈-trans h k i j = trans (h i j) (k i j)

  matAdd-cong : ∀ {A A' B B'} → A ≈ A' → B ≈ B' → matAdd A B ≈ matAdd A' B'
  matAdd-cong h k i j = cong₂ _⊕_ (h i j) (k i j)

  matMul-congˡ : ∀ {A A'} B → A ≈ A' → matMul A B ≈ matMul A' B
  matMul-congˡ B h i j = sum-cong n (λ k → cong (_⊗ B k j) (h i k))

  matMul-congʳ : ∀ A {B B'} → B ≈ B' → matMul A B ≈ matMul A B'
  matMul-congʳ A h i j = sum-cong n (λ k → cong (A i k ⊗_) (h k j))

  matAdd-assoc : ∀ A B C → matAdd (matAdd A B) C ≈ matAdd A (matAdd B C)
  matAdd-assoc A B C i j = A.assoc _ _ _

  matAdd-comm : ∀ A B → matAdd A B ≈ matAdd B A
  matAdd-comm A B i j = A.comm _ _

  matAdd-idem : ∀ A → matAdd A A ≈ A
  matAdd-idem A i j = A.idem _

  matAdd-zeroˡ : ∀ A → matAdd matZero A ≈ A
  matAdd-zeroˡ A i j = A.unitˡ _

  matAdd-zeroʳ : ∀ A → matAdd A matZero ≈ A
  matAdd-zeroʳ A i j = A.unitʳ _

  -- Matrix multiplication is associative.
  matMul-assoc : ∀ A B C → matMul (matMul A B) C ≈ matMul A (matMul B C)
  matMul-assoc A B C i j =
    trans (sum-cong n (λ k → sum-distribʳ n (λ l → A i l ⊗ B l k) (C k j)))
    (trans (sum-cong n (λ k → sum-cong n (λ l → S.assoc (A i l) (B l k) (C k j))))
    (trans (sum-swap n n (λ k l → A i l ⊗ (B l k ⊗ C k j)))
           (sum-cong n (λ l → sym (sum-distribˡ n (A i l) (λ k → B l k ⊗ C k j))))))

  matMul-distribˡ : ∀ A B C → matMul A (matAdd B C) ≈ matAdd (matMul A B) (matMul A C)
  matMul-distribˡ A B C i j =
    trans (sum-cong n (λ k → distribˡ (A i k) (B k j) (C k j)))
          (sum-⊕ n (λ k → A i k ⊗ B k j) (λ k → A i k ⊗ C k j))

  matMul-distribʳ : ∀ A B C → matMul (matAdd A B) C ≈ matAdd (matMul A C) (matMul B C)
  matMul-distribʳ A B C i j =
    trans (sum-cong n (λ k → distribʳ (A i k) (B i k) (C k j)))
          (sum-⊕ n (λ k → A i k ⊗ C k j) (λ k → B i k ⊗ C k j))

  matMul-zeroʳ : ∀ A → matMul A matZero ≈ matZero
  matMul-zeroʳ A i j = trans (sum-cong n (λ k → annihilʳ (A i k))) (sum-𝟘 n)

  matMul-zeroˡ : ∀ A → matMul matZero A ≈ matZero
  matMul-zeroˡ A i j = trans (sum-cong n (λ k → annihilˡ (A k j))) (sum-𝟘 n)

  -- The identity laws.
  matMul-idˡ : ∀ A → matMul matId A ≈ A
  matMul-idˡ A i j = sum-δˡ n i (λ k → A k j)

  matMul-idʳ : ∀ A → matMul A matId ≈ A
  matMul-idʳ A i j = sum-δʳ n (λ k → A i k) j

  -- Multiplication is monotone for the entrywise order.
  matMul-monoˡ : ∀ M {P Q} → P ≼ₘ Q → matMul M P ≼ₘ matMul M Q
  matMul-monoˡ M h i j = sum-mono n (λ k → ⊗-monoˡ (M i k) (h k j))

  matMul-monoʳ : ∀ M {P Q} → P ≼ₘ Q → matMul P M ≼ₘ matMul Q M
  matMul-monoʳ M h i j = sum-mono n (λ k → ⊗-monoʳ (M k j) (h i k))

  -- Each product of entries is below the entry of the product.
  entry-≼-matMul : ∀ A B i k j → (A i k ⊗ B k j) ≼ matMul A B i j
  entry-≼-matMul A B i k j = term-≼-sum n (λ k → A i k ⊗ B k j) k
