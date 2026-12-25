{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Finite index sets, lists, and the pigeonhole principle, for the matrix
-- layer (Matrix.agda and the modules above it).  Builtins only.
--
-- Everything here is defined by recursion on ℕ or on a list, never as an
-- indexed family (Prelude, _≤_, says why): Fin n is a sum type computed
-- from n, membership and "has a duplicate" are types computed from the
-- list.  So every case split is on a ℕ, a list or a sum, and the canonical
-- profile checks without a warning.
--
--   pigeonhole   a list over Fin n that is longer than n has a duplicate
--
-- Agda leg of tropical-types' Resource/Walks.lean `not_nodup_of_length_gt`
-- (stated there as ¬ Nodup; here constructively, as a Dup witness, which
-- is what the cycle-cutting step consumes).  Proved without decidable
-- equality: the list is compared against an enumeration by removing one
-- position at a time.
module ResourceAlgebra.Finite where

open import ResourceAlgebra.Prelude

----------------------------------------------------------------------
-- Sums: the eliminator
either : {A B C : Set} → (A → C) → (B → C) → A ⊎ B → C
either f g (inj₁ a) = f a
either f g (inj₂ b) = g b

----------------------------------------------------------------------
-- Fin n, by recursion on n
Fin : Nat → Set
Fin zero    = ⊥
Fin (suc n) = ⊤ ⊎ Fin n

----------------------------------------------------------------------
-- Lists
infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

length : {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length-map : {A B : Set} (f : A → B) (xs : List A) → length (map f xs) ≡ length xs
length-map f []       = refl
length-map f (x ∷ xs) = cong suc (length-map f xs)

-- Membership, computed from the list.
infix 4 _∈_
_∈_ : {A : Set} → A → List A → Set
x ∈ []       = ⊥
x ∈ (y ∷ ys) = (x ≡ y) ⊎ (x ∈ ys)

∈-map : {A B : Set} (f : A → B) (x : A) (xs : List A) → x ∈ xs → f x ∈ map f xs
∈-map f x []       ()
∈-map f x (y ∷ ys) (inj₁ e) = inj₁ (cong f e)
∈-map f x (y ∷ ys) (inj₂ p) = inj₂ (∈-map f x ys p)

-- Some element occurs twice.
Dup : {A : Set} → List A → Set
Dup []       = ⊥
Dup (x ∷ xs) = (x ∈ xs) ⊎ Dup xs

----------------------------------------------------------------------
-- Removing the position a membership proof points at
remove : {A : Set} (x : A) (m : List A) → x ∈ m → List A
remove x []       ()
remove x (y ∷ ys) (inj₁ _) = ys
remove x (y ∷ ys) (inj₂ p) = y ∷ remove x ys p

length-remove : {A : Set} (x : A) (m : List A) (p : x ∈ m)
              → suc (length (remove x m p)) ≡ length m
length-remove x []       ()
length-remove x (y ∷ ys) (inj₁ _) = refl
length-remove x (y ∷ ys) (inj₂ p) = cong suc (length-remove x ys p)

-- A member of m is the removed element or is still there.
∈-remove : {A : Set} (x y : A) (m : List A) (p : x ∈ m)
         → y ∈ m → (y ≡ x) ⊎ (y ∈ remove x m p)
∈-remove x y []       ()
∈-remove x y (z ∷ zs) (inj₁ e) (inj₁ e') = inj₁ (trans e' (sym e))
∈-remove x y (z ∷ zs) (inj₁ e) (inj₂ q)  = inj₂ q
∈-remove x y (z ∷ zs) (inj₂ p) (inj₁ e') = inj₂ (inj₁ e')
∈-remove x y (z ∷ zs) (inj₂ p) (inj₂ q)  =
  either inj₁ (λ r → inj₂ (inj₂ r)) (∈-remove x y zs p q)

-- If every member of xs is x or lies in m', then x is in xs or xs ⊆ m'.
private
  ∈-cons-elim : {A : Set} {C : Set} (y z : A) (zs : List A)
              → (y ≡ z → C) → (y ∈ zs → C) → y ∈ (z ∷ zs) → C
  ∈-cons-elim y z zs f g = either f g

split-sub : {A : Set} (x : A) (xs m' : List A)
          → (∀ y → y ∈ xs → (y ≡ x) ⊎ (y ∈ m'))
          → (x ∈ xs) ⊎ (∀ y → y ∈ xs → y ∈ m')
split-sub x []       m' h = inj₂ (λ y ())
split-sub x (z ∷ zs) m' h =
  either
    (λ e → inj₁ (inj₁ (sym e)))
    (λ r → either
             (λ p → inj₁ (inj₂ p))
             (λ f → inj₂ (λ y → ∈-cons-elim y z zs
                                   (λ e → subst (λ w → w ∈ m') (sym e) r)
                                   (f y)))
             (split-sub x zs m' (λ y q → h y (inj₂ q))))
    (h z (inj₁ refl))

----------------------------------------------------------------------
-- Pigeonhole, against any list that contains every member
pigeonhole-list : {A : Set} (l m : List A)
                → (∀ y → y ∈ l → y ∈ m) → suc (length m) ≤ length l → Dup l
pigeonhole-list []       m sub (le ())
pigeonhole-list (x ∷ xs) m sub lt =
  either inj₁
    (λ sub' → inj₂ (pigeonhole-list xs (remove x m p) sub'
                      (subst (λ z → z ≤ length xs)
                             (sym (length-remove x m p)) (≤-pred lt))))
    (split-sub x xs (remove x m p)
       (λ y q → ∈-remove x y m p (sub y (inj₂ q))))
  where
  p : x ∈ m
  p = sub x (inj₁ refl)

----------------------------------------------------------------------
-- Every index of Fin n, as a list
allFin : ∀ n → List (Fin n)
allFin zero    = []
allFin (suc n) = inj₁ tt ∷ map inj₂ (allFin n)

length-allFin : ∀ n → length (allFin n) ≡ n
length-allFin zero    = refl
length-allFin (suc n) =
  cong suc (trans (length-map inj₂ (allFin n)) (length-allFin n))

∈-allFin : ∀ n (i : Fin n) → i ∈ allFin n
∈-allFin zero    ()
∈-allFin (suc n) (inj₁ tt) = inj₁ refl
∈-allFin (suc n) (inj₂ i)  = inj₂ (∈-map inj₂ i (allFin n) (∈-allFin n i))

-- A list over Fin n that is longer than n has a duplicate.
pigeonhole : ∀ n (l : List (Fin n)) → suc n ≤ length l → Dup l
pigeonhole n l lt =
  pigeonhole-list l (allFin n) (λ y _ → ∈-allFin n y)
    (subst (λ z → suc z ≤ length l) (sym (length-allFin n)) lt)
