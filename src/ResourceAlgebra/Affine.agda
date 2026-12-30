{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- STATUS: DESIGNED.  The affine extension of a resource algebra.
--
-- A grade of R says how a run moves a level relative to where it starts.
-- It cannot say "whatever the level was, it is now r": that is a constant
-- map, and no grade of R acts as one.  A reset (a cache flush, a context
-- compaction, a restart) is such a step.
--
-- Affine R has grades (a , b), read as the map  x ↦ (x ⊗ a) ⊕ b  on
-- grades of R used as states: a is the part that continues the entry
-- state, b the part that does not depend on it.  Sequencing is
-- composition of those maps, in the order the run happens:
--
--   (a₁ , b₁) ⊗ (a₂ , b₂) = (a₁ ⊗ a₂ , (b₁ ⊗ a₂) ⊕ b₂)
--
-- It needs R to be a dioid (right distributivity gives associativity) and
-- 𝟘 to absorb on the left (which gives the left unit).  SignedHWM has
-- both.  HWM has not: there 𝟘 ≡ 𝟙.
--
-- Proved: Affine R is a resource algebra (A-1) and a dioid (A-2); the
-- action on states is a monoid action (A-3); R embeds by a ↦ (a , 𝟘),
-- preserving 𝟙 and ⊗ (A-4).
module ResourceAlgebra.Affine where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Core

module Ext (R : ResourceAlgebra) (D : IsDioid R)
           (absorbˡ : ∀ a → ResourceAlgebra._⊗_ R (ResourceAlgebra.𝟘 R) a ≡ ResourceAlgebra.𝟘 R)
           where
  private
    module R  = ResourceAlgebra R
    module RA = IsAltMonoid R.alt
    module RS = IsSeqMonoid R.seq
    module RD = IsDioid D
  open R using (_⊕_; _⊗_; 𝟘; 𝟙)

  Aff : Set
  Aff = R.Grade × R.Grade

  infixl 7 _⊗a_
  _⊗a_ : Aff → Aff → Aff
  x ⊗a y = (fst x ⊗ fst y) , ((snd x ⊗ fst y) ⊕ snd y)

  infixl 6 _⊕a_
  _⊕a_ : Aff → Aff → Aff
  x ⊕a y = (fst x ⊕ fst y) , (snd x ⊕ snd y)

  𝟘a 𝟙a : Aff
  𝟘a = 𝟘 , 𝟘
  𝟙a = 𝟙 , 𝟘

  --------------------------------------------------------------------
  -- A-1: the resource algebra
  ⊗a-assoc : ∀ x y z → (x ⊗a y) ⊗a z ≡ x ⊗a (y ⊗a z)
  ⊗a-assoc (a₁ , b₁) (a₂ , b₂) (a₃ , b₃) =
    cong₂ _,_ (RS.assoc a₁ a₂ a₃)
      (trans (cong (_⊕ b₃) (RD.distribʳ (b₁ ⊗ a₂) b₂ a₃))
      (trans (cong (λ z → (z ⊕ (b₂ ⊗ a₃)) ⊕ b₃) (RS.assoc b₁ a₂ a₃))
             (RA.assoc (b₁ ⊗ (a₂ ⊗ a₃)) (b₂ ⊗ a₃) b₃)))

  ⊗a-unitˡ : ∀ x → 𝟙a ⊗a x ≡ x
  ⊗a-unitˡ (a , b) =
    cong₂ _,_ (RS.unitˡ a) (trans (cong (_⊕ b) (absorbˡ a)) (RA.unitˡ b))

  ⊗a-unitʳ : ∀ x → x ⊗a 𝟙a ≡ x
  ⊗a-unitʳ (a , b) =
    cong₂ _,_ (RS.unitʳ a) (trans (RA.unitʳ (b ⊗ 𝟙)) (RS.unitʳ b))

  Affine : ResourceAlgebra
  Affine = record
    { Grade = Aff
    ; _⊕_ = _⊕a_
    ; _⊗_ = _⊗a_
    ; 𝟘 = 𝟘a
    ; 𝟙 = 𝟙a
    ; alt = record
        { assoc = λ x y z → cong₂ _,_ (RA.assoc (fst x) (fst y) (fst z))
                                      (RA.assoc (snd x) (snd y) (snd z))
        ; comm  = λ x y → cong₂ _,_ (RA.comm (fst x) (fst y)) (RA.comm (snd x) (snd y))
        ; idem  = λ x → cong₂ _,_ (RA.idem (fst x)) (RA.idem (snd x))
        ; unitˡ = λ x → cong₂ _,_ (RA.unitˡ (fst x)) (RA.unitˡ (snd x))
        }
    ; seq = record { assoc = ⊗a-assoc ; unitˡ = ⊗a-unitˡ ; unitʳ = ⊗a-unitʳ }
    }

  --------------------------------------------------------------------
  -- A-2: it is a dioid
  Affine-dioid : IsDioid Affine
  Affine-dioid = record { distribˡ = dl ; distribʳ = dr }
    where
    dl : ∀ x y z → x ⊗a (y ⊕a z) ≡ (x ⊗a y) ⊕a (x ⊗a z)
    dl (a , b) (a' , b') (a'' , b'') =
      cong₂ _,_ (RD.distribˡ a a' a'')
        (trans (cong (_⊕ (b' ⊕ b'')) (RD.distribˡ b a' a''))
               (R.⊕-interchange (b ⊗ a') (b ⊗ a'') b' b''))

    dr : ∀ x y z → (x ⊕a y) ⊗a z ≡ (x ⊗a z) ⊕a (y ⊗a z)
    dr (a , b) (a' , b') (a'' , b'') =
      cong₂ _,_ (RD.distribʳ a a' a'')
        (trans (cong (_⊕ b'') (RD.distribʳ b b' a''))
        (trans (cong (((b ⊗ a'') ⊕ (b' ⊗ a'')) ⊕_) (sym (RA.idem b'')))
               (R.⊕-interchange (b ⊗ a'') (b' ⊗ a'') b'' b'')))

  Affine-ordered : IsOrdered Affine
  Affine-ordered = IsDioid.ordered Affine-dioid

  --------------------------------------------------------------------
  -- A-3: the action on states.  A state is a grade of R; a run sends the
  -- state x to (x ⊗ a) ⊕ b.
  act : R.Grade → Aff → R.Grade
  act x f = (x ⊗ fst f) ⊕ snd f

  act-𝟙 : ∀ x → act x 𝟙a ≡ x
  act-𝟙 x = trans (RA.unitʳ (x ⊗ 𝟙)) (RS.unitʳ x)

  act-⊗ : ∀ x f g → act x (f ⊗a g) ≡ act (act x f) g
  act-⊗ x (a , b) (a' , b') =
    trans (sym (RA.assoc (x ⊗ (a ⊗ a')) (b ⊗ a') b'))
    (trans (cong (λ z → (z ⊕ (b ⊗ a')) ⊕ b') (sym (RS.assoc x a a')))
           (cong (_⊕ b') (sym (RD.distribʳ (x ⊗ a) b a'))))

  -- Alternatives act pointwise.
  act-⊕ : ∀ x f g → act x (f ⊕a g) ≡ act x f ⊕ act x g
  act-⊕ x (a , b) (a' , b') =
    trans (cong (_⊕ (b ⊕ b')) (RD.distribˡ x a a'))
          (R.⊕-interchange (x ⊗ a) (x ⊗ a') b b')

  --------------------------------------------------------------------
  -- A-4: R sits inside as the maps with no constant part.
  lin : R.Grade → Aff
  lin a = a , 𝟘

  lin-𝟙 : lin 𝟙 ≡ 𝟙a
  lin-𝟙 = refl

  lin-⊗ : ∀ a b → lin (a ⊗ b) ≡ lin a ⊗a lin b
  lin-⊗ a b = cong (λ z → (a ⊗ b) , z)
                (sym (trans (RA.unitʳ (𝟘 ⊗ b)) (absorbˡ b)))

  lin-⊕ : ∀ a b → lin (a ⊕ b) ≡ lin a ⊕a lin b
  lin-⊕ a b = cong (λ z → (a ⊕ b) , z) (sym (RA.idem 𝟘))

  -- A constant map: the state after it does not continue the entry state.
  const : R.Grade → Aff
  const b = 𝟘 , b
