{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Agda leg of tropical-types' Resource/TwinBridge.lean
-- (`maxplus_to_minplus_collapses`, `no_injective_twin_bridge`), stated on
-- this repository's own carriers: MaxPlus (ℕ ∪ {−∞}, alternatives MAX) and
-- Loss (ℕ ∪ {∞}, alternatives MIN, sequence +; tropical-types calls it MinPlus).
--
-- Any map MaxPlus → Loss that preserves alternatives and sends 𝟙 to 𝟙 sends
-- every finite grade to fin 0, so no such map is injective: the two are not
-- isomorphic.  Sequence (⊗) is not used.  A known fact of tropical algebra
-- over ℕ (the isomorphism x ↦ −x needs additive inverses).
--
-- STATUS: checked by hand with the gate's flags (see the pull request); NOT
-- yet in the import cone of scripts/check-agda.sh, and it has no row in
-- PROOF-STATUS.adoc and no Rocq leg.  Ungraded.
module TwinCollapse where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.MaxPlus using (Tropical; val; bot; tAdd; val-injective)
open import ResourceAlgebra.Instances.Loss using (Grade; fin; inf; _⊓g_)

-- fin 0 is the top of Loss's alternatives: it absorbs every grade.
fin0-absorbs : ∀ x → fin 0 ⊓g x ≡ fin 0
fin0-absorbs (fin k) = refl
fin0-absorbs inf     = refl

maxplus→loss-collapses :
  (f : Tropical → Grade)
  → (∀ a b → f (tAdd a b) ≡ f a ⊓g f b)
  → f (val 0) ≡ fin 0
  → ∀ n → f (val n) ≡ fin 0
maxplus→loss-collapses f hadd hone n =
  trans (hadd (val 0) (val n))
  (trans (cong (λ z → z ⊓g f (val n)) hone)
         (fin0-absorbs (f (val n))))

private
  1≢0 : 1 ≢ 0
  1≢0 ()

no-injective-twin-bridge :
  (f : Tropical → Grade)
  → (∀ a b → f (tAdd a b) ≡ f a ⊓g f b)
  → f (val 0) ≡ fin 0
  → (∀ a b → f a ≡ f b → a ≡ b)
  → ⊥
no-injective-twin-bridge f hadd hone inj =
  1≢0 (val-injective
        (inj (val 1) (val 0)
             (trans (maxplus→loss-collapses f hadd hone 1) (sym hone))))
