{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- The product of two resource algebras: pairs of grades, every operation
-- componentwise.  Its order is the componentwise order, it is a dioid
-- (ordered) when both factors are, and both projections are strict
-- morphisms.  Instances.Trough is the product of SHWM with itself.
module ResourceAlgebra.Product where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Core
open import ResourceAlgebra.Morphism using (Hom)

module _ (A B : ResourceAlgebra) where
  private
    module A  = ResourceAlgebra A
    module B  = ResourceAlgebra B
    module AA = IsAltMonoid A.alt
    module BA = IsAltMonoid B.alt
    module AS = IsSeqMonoid A.seq
    module BS = IsSeqMonoid B.seq

  Prod : ResourceAlgebra
  Prod = record
    { Grade = A.Grade × B.Grade
    ; _⊕_ = λ x y → (fst x A.⊕ fst y) , (snd x B.⊕ snd y)
    ; _⊗_ = λ x y → (fst x A.⊗ fst y) , (snd x B.⊗ snd y)
    ; 𝟘 = A.𝟘 , B.𝟘
    ; 𝟙 = A.𝟙 , B.𝟙
    ; alt = record
        { assoc = λ x y z → cong₂ _,_ (AA.assoc (fst x) (fst y) (fst z))
                                      (BA.assoc (snd x) (snd y) (snd z))
        ; comm  = λ x y → cong₂ _,_ (AA.comm (fst x) (fst y)) (BA.comm (snd x) (snd y))
        ; idem  = λ x → cong₂ _,_ (AA.idem (fst x)) (BA.idem (snd x))
        ; unitˡ = λ x → cong₂ _,_ (AA.unitˡ (fst x)) (BA.unitˡ (snd x))
        }
    ; seq = record
        { assoc = λ x y z → cong₂ _,_ (AS.assoc (fst x) (fst y) (fst z))
                                      (BS.assoc (snd x) (snd y) (snd z))
        ; unitˡ = λ x → cong₂ _,_ (AS.unitˡ (fst x)) (BS.unitˡ (snd x))
        ; unitʳ = λ x → cong₂ _,_ (AS.unitʳ (fst x)) (BS.unitʳ (snd x))
        }
    }

  private
    module P = ResourceAlgebra Prod

  -- The order is componentwise.
  ≼-pair : ∀ {x y} → fst x A.≼ fst y → snd x B.≼ snd y → x P.≼ y
  ≼-pair p q = cong₂ _,_ p q

  ≼-fst : ∀ {x y} → x P.≼ y → fst x A.≼ fst y
  ≼-fst = cong fst

  ≼-snd : ∀ {x y} → x P.≼ y → snd x B.≼ snd y
  ≼-snd = cong snd

  Prod-dioid : IsDioid A → IsDioid B → IsDioid Prod
  Prod-dioid dA dB = record
    { distribˡ = λ x y z → cong₂ _,_ (IsDioid.distribˡ dA (fst x) (fst y) (fst z))
                                     (IsDioid.distribˡ dB (snd x) (snd y) (snd z))
    ; distribʳ = λ x y z → cong₂ _,_ (IsDioid.distribʳ dA (fst x) (fst y) (fst z))
                                     (IsDioid.distribʳ dB (snd x) (snd y) (snd z))
    }

  Prod-ordered : IsOrdered A → IsOrdered B → IsOrdered Prod
  Prod-ordered oA oB = record
    { ⊗-monoˡ = λ c p → ≼-pair (IsOrdered.⊗-monoˡ oA (fst c) (≼-fst p))
                               (IsOrdered.⊗-monoˡ oB (snd c) (≼-snd p))
    ; ⊗-monoʳ = λ c p → ≼-pair (IsOrdered.⊗-monoʳ oA (fst c) (≼-fst p))
                               (IsOrdered.⊗-monoʳ oB (snd c) (≼-snd p))
    }

  π₁ : Hom Prod A
  π₁ = record { map = fst ; map-𝟘 = refl ; map-𝟙 = refl
              ; map-⊕ = λ _ _ → refl ; map-⊗ = λ _ _ → refl }

  π₂ : Hom Prod B
  π₂ = record { map = snd ; map-𝟘 = refl ; map-𝟙 = refl
              ; map-⊕ = λ _ _ → refl ; map-⊗ = λ _ _ → refl }
