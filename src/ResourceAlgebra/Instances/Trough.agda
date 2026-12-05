{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- STATUS: DESIGNED.  The trough of a signed run (option B, T-1 .. T-5).
--
-- A term that consumes needs live state on entry.  SHWM records how far a
-- run climbs above its entry level, not how far it falls below it.  The
-- trough grade is a pair of SHWM grades: the run itself, and its mirror
-- (every step negated).  The peak of the mirror is the entry requirement:
-- how far below its entry level the run ever goes.  The drift of the
-- mirror is minus the lowest drift over the alternatives.
--
-- Why a pair and not the triple (peak, trough, drift):  under
-- alternatives the triple keeps only the highest drift, and a suffix
-- after the lowest one can fall further.  T-3 shows that no sequence
-- operation on triples is sound: two grades with the same triple need
-- different entries after the same suffix.  The pair keeps the lowest
-- drift as well (in the mirror), and T-5 shows the entry it gives is
-- sound for every run of a program with alternatives.
--
-- Instances.HWM and Instances.SignedHWM are unchanged.  The run half is a
-- strict projection onto SHWM, and HWM is reached from there by the lax
-- clamp (to-HWM).  Entry safety as a typing rule belongs to
-- occupancy-types (IS-NOT): this module states the algebra and its
-- soundness, nothing about how a type system would use it.
module ResourceAlgebra.Instances.Trough where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Core
open import ResourceAlgebra.Drift
open import ResourceAlgebra.Product
open import ResourceAlgebra.Morphism using (Hom; LaxHom; lax; _∘l_; clamp-lax)
open import ResourceAlgebra.Instances.HWM as H using (HWM)
open import ResourceAlgebra.Instances.SignedHWM as SH
  using (SHWM; SHWM-dioid; SHWM-ordered; shwm; _⊗s_; _⊕s_; 𝟙s)
open import Agda.Builtin.List using (List; []; _∷_)

private
  module D  = ResourceAlgebra Drift-RA
  module DO = IsOrdered (IsDioid.ordered Drift-dioid)
  module S  = ResourceAlgebra SHWM

----------------------------------------------------------------------
-- T-1: the instance
Trough : ResourceAlgebra
Trough = Prod SHWM SHWM

Trough-dioid : IsDioid Trough
Trough-dioid = Prod-dioid SHWM SHWM SHWM-dioid SHWM-dioid

Trough-ordered : IsOrdered Trough
Trough-ordered = IsDioid.ordered Trough-dioid

open ResourceAlgebra Trough public
  using () renaming (Grade to TGrade; _⊕_ to _⊕T_; _⊗_ to _⊗T_; _≼_ to _≼T_; 𝟙 to 𝟙T)

private
  module T  = ResourceAlgebra Trough
  module TS = IsSeqMonoid T.seq
  module TO = IsOrdered Trough-ordered

-- The run, and the entry it needs.
run : TGrade → SH.Grade
run = fst

entry : TGrade → Nat
entry g = SH.peak (snd g)

----------------------------------------------------------------------
-- T-2: the maps back
run-hom : Hom Trough SHWM
run-hom = π₁ SHWM SHWM

mirror-hom : Hom Trough SHWM
mirror-hom = π₂ SHWM SHWM

-- Forget the mirror, then clamp the drift at 0.  Lax, as clamp is (D-3).
to-HWM : LaxHom Trough HWM
to-HWM = clamp-lax ∘l lax Trough SHWM run-hom

----------------------------------------------------------------------
-- Walks: a run as its list of steps
private
  _++_ : List Int → List Int → List Int
  []      ++ v = v
  (x ∷ u) ++ v = x ∷ (u ++ v)

  mapℤ : (Int → Int) → List Int → List Int
  mapℤ f []      = []
  mapℤ f (x ∷ w) = f x ∷ mapℤ f w

  map-++ : ∀ f u v → mapℤ f (u ++ v) ≡ mapℤ f u ++ mapℤ f v
  map-++ f []      v = refl
  map-++ f (x ∷ u) v = cong (f x ∷_) (map-++ f u v)

infixr 5 _++ʷ_
_++ʷ_ : List Int → List Int → List Int
_++ʷ_ = _++_

sum : List Int → Int
sum []      = pos 0
sum (x ∷ w) = x +ℤ sum w

-- One step of x: peak max 0 x, drift x.
stepS : Int → SH.Grade
stepS x = shwm (clamp (maxd (pk 0) (fin x))) (fin x)
               (≼→≤ᵈ (fin x) _ (subst (λ z → fin x ≼d z) (sym (pk-clamp 0 (fin x)))
                                      (D.⊕-upperʳ (pk 0) (fin x))))

foldS : List Int → SH.Grade
foldS []      = 𝟙s
foldS (x ∷ w) = stepS x ⊗s foldS w

step : Int → TGrade
step x = stepS x , stepS (negℤ x)

walk : List Int → TGrade
walk []      = 𝟙T
walk (x ∷ w) = step x ⊗T walk w

walk-split : ∀ w → walk w ≡ (foldS w , foldS (mapℤ negℤ w))
walk-split []      = refl
walk-split (x ∷ w) = cong (step x ⊗T_) (walk-split w)

walk-++ : ∀ u v → walk (u ++ v) ≡ walk u ⊗T walk v
walk-++ []      v = sym (TS.unitˡ (walk v))
walk-++ (x ∷ u) v =
  trans (cong (step x ⊗T_) (walk-++ u v)) (sym (TS.assoc (step x) (walk u) (walk v)))

----------------------------------------------------------------------
-- T-4: a walk never climbs above its peak, nor falls below its entry
private
  peak-⊗ : ∀ a b → pk (SH.peak (a ⊗s b)) ≡ maxd (pk (SH.peak a)) (SH.drift a +d pk (SH.peak b))
  peak-⊗ (shwm p n _) (shwm q m _) = pk-clamp p (n +d pk q)

  sum-neg : ∀ w → sum (mapℤ negℤ w) ≡ negℤ (sum w)
  sum-neg []      = refl
  sum-neg (x ∷ w) = trans (cong (negℤ x +ℤ_) (sum-neg w)) (sym (negℤ-+ℤ x (sum w)))

-- Every prefix sum is at most the peak.
peak-bound : ∀ u v → fin (sum u) ≼d pk (SH.peak (foldS (u ++ v)))
peak-bound []      v = pk-mono z≤n
peak-bound (x ∷ u) v =
  subst (λ z → fin (sum (x ∷ u)) ≼d z) (sym (peak-⊗ (stepS x) (foldS (u ++ v))))
    (D.≼-trans {fin x +d fin (sum u)} {fin x +d pk (SH.peak (foldS (u ++ v)))}
               (DO.⊗-monoˡ (fin x) {fin (sum u)} {pk (SH.peak (foldS (u ++ v)))} (peak-bound u v))
               (D.⊕-upperʳ (pk (SH.peak (stepS x))) (fin x +d pk (SH.peak (foldS (u ++ v))))))

-- Every prefix ends at least entry below where the walk started.
entry-bound : ∀ u v → fin (negℤ (sum u)) ≼d pk (entry (walk (u ++ v)))
entry-bound u v =
  subst (λ z → fin (negℤ (sum u)) ≼d pk (entry z)) (sym (walk-split (u ++ v)))
    (subst (λ z → fin (negℤ (sum u)) ≼d pk (SH.peak (foldS z))) (sym (map-++ negℤ u v))
      (subst (λ z → fin z ≼d pk (SH.peak (foldS (mapℤ negℤ u ++ mapℤ negℤ v))))
             (sum-neg u)
             (peak-bound (mapℤ negℤ u) (mapℤ negℤ v))))

----------------------------------------------------------------------
-- T-3: the triple (peak, drift, entry) is not enough
triple : TGrade → Nat × (Drift × Nat)
triple g = SH.peak (run g) , (SH.drift (run g) , entry g)

-- It does follow alternatives: each part is a max.
triple-⊕ : ∀ g h → triple (g ⊕T h)
                 ≡ (max (SH.peak (run g)) (SH.peak (run h)) ,
                    (maxd (SH.drift (run g)) (SH.drift (run h)) , max (entry g) (entry h)))
triple-⊕ ((shwm p n _) , (shwm e m _)) ((shwm p' n' _) , (shwm e' m' _)) = refl

-- Lose 1 or gain 1; or gain 1, or lose 1 then gain 1.  The same triple
-- (peak 1, drift 1, entry 1), but the first can end 1 below entry and the
-- second cannot.
lose-or-gain gain-or-dip lose-two : TGrade
lose-or-gain = step (negsuc 0) ⊕T step (pos 1)
gain-or-dip  = step (pos 1) ⊕T walk (negsuc 0 ∷ pos 1 ∷ [])
lose-two     = step (negsuc 1)

same-triple : triple lose-or-gain ≡ triple gain-or-dip
same-triple = refl

-- After losing 2 more, one needs entry 3 and the other entry 2.
entries-differ : (entry (lose-or-gain ⊗T lose-two) ≡ 3) × (entry (gain-or-dip ⊗T lose-two) ≡ 2)
entries-differ = refl , refl

no-triple-seq : ¬ (Σ (Nat × (Drift × Nat) → Nat × (Drift × Nat) → Nat × (Drift × Nat))
                     (λ op → ∀ g h → triple (g ⊗T h) ≡ op (triple g) (triple h)))
no-triple-seq (op , f) with
  trans (f lose-or-gain lose-two)
        (trans (cong (λ t → op t (triple lose-two)) same-triple)
               (sym (f gain-or-dip lose-two)))
... | e with cong (λ t → snd (snd t)) e
... | ()

----------------------------------------------------------------------
-- T-5: programs with alternatives; the grade is sound for every run
infixr 6 _⨾_
infixr 5 _or_
data Prog : Set where
  skip : Prog
  act  : Int → Prog
  _⨾_  : Prog → Prog → Prog
  _or_ : Prog → Prog → Prog

grade : Prog → TGrade
grade skip     = 𝟙T
grade (act x)  = step x
grade (P ⨾ Q)  = grade P ⊗T grade Q
grade (P or Q) = grade P ⊕T grade Q

data Runs : Prog → List Int → Set where
  r-skip  : Runs skip []
  r-act   : ∀ x → Runs (act x) (x ∷ [])
  r-seq   : ∀ {P Q u v} → Runs P u → Runs Q v → Runs (P ⨾ Q) (u ++ v)
  r-left  : ∀ {P Q w} → Runs P w → Runs (P or Q) w
  r-right : ∀ {P Q w} → Runs Q w → Runs (P or Q) w

run-sound : ∀ {P w} → Runs P w → walk w ≼T grade P
run-sound r-skip      = T.≼-refl 𝟙T
run-sound (r-act x)   = subst (λ z → z ≼T step x) (sym (TS.unitʳ (step x))) (T.≼-refl (step x))
run-sound (r-seq {P} {Q} {u} {v} r s) =
  subst (λ z → z ≼T (grade P ⊗T grade Q)) (sym (walk-++ u v))
        (TO.⊗-mono (run-sound r) (run-sound s))
run-sound (r-left  {P} {Q} r) = T.≼-trans (run-sound r) (T.⊕-upperˡ (grade P) (grade Q))
run-sound (r-right {P} {Q} r) = T.≼-trans (run-sound r) (T.⊕-upperʳ (grade P) (grade Q))

private
  peak-mono : ∀ {a b} → a S.≼ b → pk (SH.peak a) ≼d pk (SH.peak b)
  peak-mono {shwm p _ _} {shwm q _ _} e = pk-mono (max-≡→≤ (cong SH.peak e))

-- Entry safety: started with at least entry (grade P), no run of P goes
-- below zero at any point.  Peak safety is the same bound the other way.
safe-entry : ∀ {P} u v → Runs P (u ++ v) → fin (negℤ (sum u)) ≼d pk (entry (grade P))
safe-entry {P} u v r =
  D.≼-trans {fin (negℤ (sum u))} {pk (entry (walk (u ++ v)))} {pk (entry (grade P))} (entry-bound u v) (peak-mono (≼-snd SHWM SHWM (run-sound r)))

safe-peak : ∀ {P} u v → Runs P (u ++ v) → fin (sum u) ≼d pk (SH.peak (run (grade P)))
safe-peak {P} u v r =
  D.≼-trans {fin (sum u)} {pk (SH.peak (run (walk (u ++ v))))} {pk (SH.peak (run (grade P)))} (subst (λ z → fin (sum u) ≼d pk (SH.peak z)) (sym (cong fst (walk-split (u ++ v))))
                   (peak-bound u v))
            (peak-mono (≼-fst SHWM SHWM (run-sound r)))
