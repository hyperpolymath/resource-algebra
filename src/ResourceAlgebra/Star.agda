{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- The loop grade, as a layer over a resource algebra.
--
--   IsStar R star   star a is the grade of "a, any number of times": it is
--                   a fixed point of x ↦ 𝟙 ⊕ (a ⊗ x) and the least one, on
--                   both sides (Kozen's axioms for a Kleene algebra).
--
-- Which algebras have one:
--
--   unit-top-star   if 𝟙 is the greatest grade, star a = 𝟙 for every a:
--                   a loop grades as doing nothing.  Loss is the case here
--                   (the best run of a loop takes no turn).
--   no-star         a grade a with no fixed point at all rules a star out.
--                   MaxPlus (val 1) and HWM (hwm 1 1) have one: the costs
--                   of 1, 2, 3, ... turns have no bound in the carrier.
--                   SHWM (signed drift) has no star for the same reason
--                   (D-6).
--   MaxPlusTop      MaxPlus with a top (+∞) has a star: bot and val 0 loop
--                   for nothing, every dearer body loops to top.  MaxPlus
--                   embeds in it by a strict, injective morphism (lift-hom).
module ResourceAlgebra.Star where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Core
open import ResourceAlgebra.Morphism using (Hom)
open import ResourceAlgebra.Instances.Loss       as L using (Loss; fin; inf; _⊓g_)
open import ResourceAlgebra.Instances.MaxPlus    as M using (MaxPlus; Tropical; tAdd; tMul)
open import ResourceAlgebra.Instances.HWM        as H using (HWM; hwm; _⊕h_; _⊗h_; 𝟘h; drift)
open import ResourceAlgebra.Instances.MaxPlusTop as T
  using (MaxPlusTop; bot; val; top; _⊕t_; _⊗t_; ⊗t-unitˡ; ⊗t-comm)

----------------------------------------------------------------------
-- The layer
module _ (R : ResourceAlgebra) where
  open ResourceAlgebra R
  private
    module A = IsAltMonoid alt
    module S = IsSeqMonoid seq

  record IsStar (star : Grade → Grade) : Set where
    field
      unfold : ∀ a → 𝟙 ⊕ (a ⊗ star a) ≡ star a
      leastˡ : ∀ a b x → (b ⊕ (a ⊗ x)) ≼ x → (star a ⊗ b) ≼ x
      leastʳ : ∀ a b x → (b ⊕ (x ⊗ a)) ≼ x → (b ⊗ star a) ≼ x

    -- The loop grade bounds no turn and one more turn.
    star-𝟙 : ∀ a → 𝟙 ≼ star a
    star-𝟙 a = subst (λ z → 𝟙 ≼ z) (unfold a) (⊕-upperˡ 𝟙 (a ⊗ star a))

    star-step : ∀ a → (a ⊗ star a) ≼ star a
    star-step a =
      subst (λ z → (a ⊗ star a) ≼ z) (unfold a) (⊕-upperʳ 𝟙 (a ⊗ star a))

  -- If 𝟙 is the greatest grade, every loop grades as 𝟙.
  unit-top-star : (∀ a → a ≼ 𝟙) → IsStar (λ _ → 𝟙)
  unit-top-star greatest = record
    { unfold = λ a → trans (A.comm 𝟙 (a ⊗ 𝟙)) (greatest (a ⊗ 𝟙))
    ; leastˡ = λ a b x h →
        subst (λ z → z ≼ x) (sym (S.unitˡ b)) (≼-trans (⊕-upperˡ b (a ⊗ x)) h)
    ; leastʳ = λ a b x h →
        subst (λ z → z ≼ x) (sym (S.unitʳ b)) (≼-trans (⊕-upperˡ b (x ⊗ a)) h)
    }

  -- A loop grade on part of the algebra: the same laws, for the bodies
  -- that satisfy P.  IsStar is the case P = everything.
  record IsStarOn (P : Grade → Set) (star : Grade → Grade) : Set where
    field
      unfold : ∀ a → P a → 𝟙 ⊕ (a ⊗ star a) ≡ star a
      leastˡ : ∀ a b x → P a → (b ⊕ (a ⊗ x)) ≼ x → (star a ⊗ b) ≼ x
      leastʳ : ∀ a b x → P a → (b ⊕ (x ⊗ a)) ≼ x → (b ⊗ star a) ≼ x

  -- A grade whose loop equation has no solution rules a star out.
  NoFixpoint : Grade → Set
  NoFixpoint a = ∀ s → (𝟙 ⊕ (a ⊗ s)) ≢ s

  no-star : ∀ a → NoFixpoint a → (star : Grade → Grade) → ¬ IsStar star
  no-star a nf star st = nf (star a) (IsStar.unfold st a)

----------------------------------------------------------------------
-- ℕ lemmas used below
suc≢ : ∀ n → suc n ≢ n
suc≢ zero    ()
suc≢ (suc n) e = suc≢ n (suc-injective e)

suc≰ : ∀ m → ¬ (suc m ≤ m)
suc≰ zero    (le ())
suc≰ (suc m) p = suc≰ m (≤-pred p)

-- max (suc n + k) k is never k.
max-suc-+ : ∀ n k → max (suc (n + k)) k ≢ k
max-suc-+ n k e = suc≰ (n + k) (≤-trans (max-≡→≤ e) (≤-+ˡ n k))

----------------------------------------------------------------------
-- Loss: 𝟙 = fin 0 is the greatest grade
Loss-unit-top : ∀ a → a ⊓g fin 0 ≡ fin 0
Loss-unit-top (fin a) = cong fin (min-zeroʳ a)
Loss-unit-top inf     = refl

Loss-star : IsStar Loss (λ _ → fin 0)
Loss-star = unit-top-star Loss Loss-unit-top

----------------------------------------------------------------------
-- MaxPlus and HWM: no star
-- A body of cost 1: s would have to equal max 0 (1 + s).  The control is
-- tests/reject/MaxPlusLoopBounded.agda.
MaxPlus-no-fixpoint : NoFixpoint MaxPlus (M.val 1)
MaxPlus-no-fixpoint (M.val n) e = suc≢ n (M.val-injective e)
MaxPlus-no-fixpoint M.bot     ()

MaxPlus-no-star : (star : Tropical → Tropical) → ¬ IsStar MaxPlus star
MaxPlus-no-star = no-star MaxPlus (M.val 1) MaxPlus-no-fixpoint

-- A body that allocates 1 and keeps it: every turn adds 1 to the drift.
HWM-no-fixpoint : NoFixpoint HWM (hwm 1 1 (le tt))
HWM-no-fixpoint (hwm p n _) e = suc≢ n (cong drift e)

HWM-no-star : (star : H.Grade → H.Grade) → ¬ IsStar HWM star
HWM-no-star = no-star HWM (hwm 1 1 (le tt)) HWM-no-fixpoint

----------------------------------------------------------------------
-- MaxPlusTop: the star
star-t : T.Grade → T.Grade
star-t bot           = val 0
star-t (val zero)    = val 0
star-t (val (suc _)) = top
star-t top           = top

MaxPlusTop-star : IsStar MaxPlusTop star-t
MaxPlusTop-star = record { unfold = unfold ; leastˡ = leastˡ ; leastʳ = leastʳ }
  where
  open ResourceAlgebra MaxPlusTop using (_≼_; ≼-trans; ⊕-upperˡ; ⊕-upperʳ)

  unfold : ∀ a → val 0 ⊕t (a ⊗t star-t a) ≡ star-t a
  unfold bot           = refl
  unfold (val zero)    = refl
  unfold (val (suc _)) = refl
  unfold top           = refl

  -- From b ≼ x and a ⊗t x ≼ x.  A body that costs something, sequenced
  -- before a possible x, forces x to be top.
  go : ∀ a b x → b ≼ x → (a ⊗t x) ≼ x → (star-t a ⊗t b) ≼ x
  go bot           b       x       hb _  = subst (λ z → z ≼ x) (sym (⊗t-unitˡ b)) hb
  go (val zero)    b       x       hb _  = subst (λ z → z ≼ x) (sym (⊗t-unitˡ b)) hb
  go (val (suc n)) bot     x       _  _  = refl
  go (val (suc n)) (val m) bot     () _
  go (val (suc n)) (val m) (val k) _  ha with max-suc-+ n k (T.val-injective ha)
  ... | ()
  go (val (suc n)) (val m) top     _  _  = refl
  go (val (suc n)) top     bot     () _
  go (val (suc n)) top     (val k) () _
  go (val (suc n)) top     top     _  _  = refl
  go top           bot     x       _  _  = refl
  go top           (val m) bot     () _
  go top           (val m) (val k) _  ()
  go top           (val m) top     _  _  = refl
  go top           top     bot     () _
  go top           top     (val k) () _
  go top           top     top     _  _  = refl

  leastˡ : ∀ a b x → (b ⊕t (a ⊗t x)) ≼ x → (star-t a ⊗t b) ≼ x
  leastˡ a b x h =
    go a b x (≼-trans (⊕-upperˡ b (a ⊗t x)) h) (≼-trans (⊕-upperʳ b (a ⊗t x)) h)

  -- Sequence commutes here, so the right law is the left one.
  leastʳ : ∀ a b x → (b ⊕t (x ⊗t a)) ≼ x → (b ⊗t star-t a) ≼ x
  leastʳ a b x h =
    subst (λ z → z ≼ x) (⊗t-comm (star-t a) b)
      (leastˡ a b x (subst (λ z → (b ⊕t z) ≼ x) (⊗t-comm x a) h))

----------------------------------------------------------------------
-- MaxPlus embeds in MaxPlusTop
lift : Tropical → T.Grade
lift (M.val n) = val n
lift M.bot     = bot

lift-hom : Hom MaxPlus MaxPlusTop
lift-hom = record
  { map = lift ; map-𝟘 = refl ; map-𝟙 = refl ; map-⊕ = ⊕-case ; map-⊗ = ⊗-case }
  where
  ⊕-case : ∀ a b → lift (tAdd a b) ≡ lift a ⊕t lift b
  ⊕-case (M.val a) (M.val b) = refl
  ⊕-case (M.val a) M.bot     = refl
  ⊕-case M.bot     b         = refl

  ⊗-case : ∀ a b → lift (tMul a b) ≡ lift a ⊗t lift b
  ⊗-case (M.val a) (M.val b) = refl
  ⊗-case (M.val a) M.bot     = refl
  ⊗-case M.bot     b         = refl

lift-injective : ∀ a b → lift a ≡ lift b → a ≡ b
lift-injective (M.val a) (M.val b) e = cong M.val (T.val-injective e)
lift-injective (M.val a) M.bot     ()
lift-injective M.bot     (M.val b) ()
lift-injective M.bot     M.bot     _ = refl

----------------------------------------------------------------------
-- D-6: signed-drift HWM has no star either
--
-- The body that allocates 1 and keeps it: each turn adds 1 to the peak
-- above the entry level, whatever the drift of the rest.
module _ where
  open import ResourceAlgebra.Drift using (pk)
  open import ResourceAlgebra.Instances.SignedHWM as SH using (SHWM; shwm)

  SHWM-no-fixpoint : NoFixpoint SHWM (shwm 1 (pk 1) tt)
  SHWM-no-fixpoint (shwm p n _) e =
    suc≢ p (trans (cong suc (sym (+-identityʳ p))) (cong SH.peak e))

  SHWM-no-star : (star : SH.Grade → SH.Grade) → ¬ IsStar SHWM star
  SHWM-no-star = no-star SHWM (shwm 1 (pk 1) tt) SHWM-no-fixpoint

----------------------------------------------------------------------
-- D-9: signed drift has a loop grade for every body that does not gain
--
-- A body whose drift is at most 0 can run any number of times: the run
-- never climbs above the body's own peak, and doing nothing ends at 0.
-- So its loop grade is 𝟙 ⊕ cap p, where cap p reaches the body's peak p
-- and never finishes (drift −∞): peak p, drift 0.  No top is needed.
--
-- D-10: and for no other body.  A body with drift above 0 has no fixed
-- point at all (D-6 is the case drift 1), so the loop grade is defined
-- exactly where any fixed point exists (SHWM-fixpoint-iff).
module _ where
  open import ResourceAlgebra.Drift
    using (Int; pos; negsuc; Drift; −∞; fin; pk; 0d; maxd; _+d_; _≼d_;
           Drift-RA; Drift-dioid; pk-clamp; pk-injective; ≼d-cancelʳ)
  open import ResourceAlgebra.Instances.SignedHWM as SH
    using (SHWM; SHWM-dioid; shwm; shwm-≡; _⊗s_; _⊕s_; 𝟙s; alloc-one)
  private
    module S  = ResourceAlgebra SHWM
    module SA = IsAltMonoid (ResourceAlgebra.alt SHWM)
    module SS = IsSeqMonoid (ResourceAlgebra.seq SHWM)
    module SD = IsDioid SHWM-dioid
    module SO = IsOrdered SH.SHWM-ordered
    module D  = ResourceAlgebra Drift-RA
    module DA = IsAltMonoid (ResourceAlgebra.alt Drift-RA)
    module DS = IsSeqMonoid (ResourceAlgebra.seq Drift-RA)
    module DO = IsOrdered (IsDioid.ordered Drift-dioid)

  -- A body that does not gain.
  NoGain : SH.Grade → Set
  NoGain a = SH.drift a ≼d 0d

  -- Reach p, and never finish.
  cap : Nat → SH.Grade
  cap p = shwm p −∞ tt

  star-s : SH.Grade → SH.Grade
  star-s a = 𝟙s ⊕s cap (SH.peak a)

  cap-≼ : ∀ a → cap (SH.peak a) S.≼ a
  cap-≼ (shwm p n _) = shwm-≡ (max-idem p) refl

  -- What never finishes ignores what comes after it.
  cap-seqˡ : ∀ p b → cap p ⊗s b ≡ cap p
  cap-seqˡ p (shwm q m _) = shwm-≡ refl refl

  -- After a body that does not gain, its own peak is not exceeded again.
  seq-cap : ∀ a → NoGain a → a ⊗s cap (SH.peak a) ≡ cap (SH.peak a)
  seq-cap (shwm p −∞      _) h = shwm-≡ refl refl
  seq-cap (shwm p (fin x) _) h =
    shwm-≡ (pk-injective
             (trans (pk-clamp p (fin x +d pk p))
             (trans (DA.comm (pk p) (fin x +d pk p))
                    (subst (λ z → (fin x +d pk p) ≼d z) (DS.unitˡ (pk p))
                           (DO.⊗-monoʳ (pk p) {fin x} {0d} h)))))
           refl

  unit-cap : ∀ a → NoGain a → 𝟙s ⊕s a ≡ 𝟙s ⊕s cap (SH.peak a)
  unit-cap (shwm p n _) h = shwm-≡ refl (trans (DA.comm 0d n) h)

  SHWM-star-on : IsStarOn SHWM NoGain star-s
  SHWM-star-on = record { unfold = unfold ; leastˡ = leastˡ ; leastʳ = leastʳ }
    where
    unfold : ∀ a → NoGain a → 𝟙s ⊕s (a ⊗s star-s a) ≡ star-s a
    unfold a h =
      trans (cong (𝟙s ⊕s_) (SD.distribˡ a 𝟙s c))
      (trans (cong (𝟙s ⊕s_) (cong₂ _⊕s_ (SS.unitʳ a) (seq-cap a h)))
      (trans (sym (SA.assoc 𝟙s a c))
      (trans (cong (_⊕s c) (unit-cap a h))
      (trans (SA.assoc 𝟙s c c)
             (cong (𝟙s ⊕s_) (SA.idem c))))))
      where
      c = cap (SH.peak a)

    leastˡ : ∀ a b x → NoGain a → (b ⊕s (a ⊗s x)) S.≼ x → (star-s a ⊗s b) S.≼ x
    leastˡ a b x _ h =
      subst (λ z → z S.≼ x)
            (sym (trans (SD.distribʳ 𝟙s c b)
                        (cong₂ _⊕s_ (SS.unitˡ b) (cap-seqˡ (SH.peak a) b))))
            (S.⊕-least b≼x c≼x)
      where
      c = cap (SH.peak a)
      b≼x : b S.≼ x
      b≼x = S.≼-trans (S.⊕-upperˡ b (a ⊗s x)) h
      c≼x : c S.≼ x
      c≼x = S.≼-trans (subst (λ z → z S.≼ (a ⊗s x)) (cap-seqˡ (SH.peak a) x)
                             (SO.⊗-monoʳ x (cap-≼ a)))
                      (S.≼-trans (S.⊕-upperʳ b (a ⊗s x)) h)

    leastʳ : ∀ a b x → NoGain a → (b ⊕s (x ⊗s a)) S.≼ x → (b ⊗s star-s a) S.≼ x
    leastʳ a b x _ h =
      subst (λ z → z S.≼ x)
            (sym (trans (SD.distribˡ b 𝟙s c) (cong (_⊕s (b ⊗s c)) (SS.unitʳ b))))
            (S.⊕-least b≼x (S.≼-trans (SO.⊗-monoʳ c b≼x)
                           (S.≼-trans (SO.⊗-monoˡ x (cap-≼ a)) xa≼x)))
      where
      c = cap (SH.peak a)
      b≼x : b S.≼ x
      b≼x = S.≼-trans (S.⊕-upperˡ b (x ⊗s a)) h
      xa≼x : (x ⊗s a) S.≼ x
      xa≼x = S.≼-trans (S.⊕-upperʳ b (x ⊗s a)) h

  -- D-10: a fixed point forces the body not to gain.  With body drift d
  -- and fixed-point drift m, max 0 (d + m) = m gives d + m ≤ m, so d ≤ 0.
  fixpoint-no-gain : ∀ a s → (𝟙s ⊕s (a ⊗s s)) ≡ s → NoGain a
  fixpoint-no-gain (shwm p n _) (shwm q m _) e = go n m (cong SH.drift e)
    where
    go : ∀ n m → maxd 0d (n +d m) ≡ m → n ≼d 0d
    go −∞      m       _ = refl
    go (fin x) −∞      ()
    go (fin x) (fin y) e =
      ≼d-cancelʳ (fin x) 0d y
        (subst (λ z → (fin x +d fin y) ≼d z) (sym (DS.unitˡ (fin y)))
          (subst (λ z → (fin x +d fin y) ≼d z) e
                 (D.⊕-upperʳ 0d (fin x +d fin y))))

  -- So a body that gains has no fixed point (D-6 is the body alloc-one) …
  SHWM-no-fixpoint-gain : ∀ a → ¬ NoGain a → NoFixpoint SHWM a
  SHWM-no-fixpoint-gain a ng s e = ng (fixpoint-no-gain a s e)

  -- … and the loop equation of a body has a solution exactly when the
  -- body does not gain; star-s is then the least one.
  SHWM-fixpoint-iff : ∀ a → (Σ SH.Grade (λ s → (𝟙s ⊕s (a ⊗s s)) ≡ s) → NoGain a)
                          × (NoGain a → Σ SH.Grade (λ s → (𝟙s ⊕s (a ⊗s s)) ≡ s))
  SHWM-fixpoint-iff a =
    (λ { (s , e) → fixpoint-no-gain a s e }) ,
    (λ h → star-s a , IsStarOn.unfold SHWM-star-on a h)
