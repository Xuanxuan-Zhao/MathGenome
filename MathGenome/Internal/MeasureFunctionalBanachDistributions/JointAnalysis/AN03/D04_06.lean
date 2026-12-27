import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.PrefixBounds
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.CompactCylinders
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IsLUB

open scoped ENNReal
open Set Metric

namespace JointAnalysis.AN03.D04_06

universe u

theorem choquet {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (c : Set X → ℝ≥0∞) (hc : IsCapacity c) (A : Set X)
    (ha : D04_01.analyticSet A) : IsCapacitable c A := by
  obtain ⟨hzero, hm, hb, ho⟩ := hc
  change c A = sSup (c '' {K : Set X | K ⊆ A ∧ IsCompact K})
  refine le_antisymm ?_ (sSup_le ?_)
  · by_contra! h
    obtain ⟨t, hsup, ht⟩ := exists_between h
    have hp : 0 < t := lt_of_le_of_lt bot_le hsup
    have hne : A.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      rw [he, hzero] at ht
      exact hp.asymm ht
    obtain ⟨f, hf, rfl⟩ := (D04_02.analyticSet_iff_range hne).mp ha
    obtain ⟨b, hbnd⟩ := exists_prefix_bounds f c t hf hm hb hp (ht.trans_le le_top) ht
    let B := {v : ℕ → ℕ | ∀ i, v i ≤ b i}
    have hk : IsCompact (f '' B) := (boundedSequencesCompact b).image hf
    apply hsup.not_ge
    refine le_trans ?_ (le_sSup ⟨f '' B, ⟨image_subset_range _ _, hk⟩, rfl⟩)
    rw [ho _ hk]
    apply le_sInf
    rintro _ ⟨U, ⟨hsub, hu⟩, rfl⟩
    obtain ⟨n, hn⟩ := prefixBoundsOfOpen b (f ⁻¹' U) (hu.preimage hf)
      (image_subset_iff.mp hsub)
    exact (hbnd n).le.trans (hm (image_subset_iff.mpr hn))
  · rintro _ ⟨K, ⟨hsub, _⟩, rfl⟩
    exact hm hsub

theorem choquetCompact {X : Type u} [MetricSpace X] [CompactSpace X]
    (c : Set X → ℝ≥0∞) (hzero : c ∅ = 0) (hm : Monotone c)
    (hb : ContinuousFromBelow c)
    (hd : ∀ K : ℕ → Set X, Antitone K → (∀ n, IsCompact (K n)) →
      c (⋂ n, K n) = ⨅ n, c (K n))
    (A : Set X) (ha : D04_01.analyticSet A) : IsCapacitable c A := by
  refine choquet c ⟨hzero, hm, hb, ?_⟩ A ha
  intro K hk
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨U, ⟨hu, _⟩, rfl⟩
    exact hm hu
  obtain ⟨r, hr, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he : closure K = ⋂ n, cthickening (r n) K := by
    rw [closure_eq_iInter_cthickening' K (range r) ?_, biInter_range]
    intro ε hε
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨r n, mem_range_self n, hp n, le_of_lt hn⟩
  have hlim := hd (fun n => cthickening (r n) K)
    (fun _ _ hij => cthickening_mono (hr.antitone hij) K)
    (fun _ => isClosed_cthickening.isCompact)
  rw [← he, hk.isClosed.closure_eq] at hlim
  rw [hlim]
  refine le_iInf fun n => le_trans ?_ (hm (thickening_subset_cthickening (r n) K))
  exact sInf_le ⟨_, ⟨self_subset_thickening (hp n) K, isOpen_thickening⟩, rfl⟩

end JointAnalysis.AN03.D04_06
