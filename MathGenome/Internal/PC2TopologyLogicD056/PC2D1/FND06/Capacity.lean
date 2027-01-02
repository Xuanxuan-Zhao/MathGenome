import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Capacity
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_06

open scoped ENNReal
open Set JointAnalysis.AN03

namespace PC2D1.FND06.Capacity
universe u

/-- FND06-C03-08. Bounding digits works without normalization, since
the supremum already includes the value on the empty compact set. -/
theorem analytic_capacitable {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (c : Set X → ℝ≥0∞) (hm : Monotone c)
    (hb : ∀ E : ℕ → Set X, Monotone E → c (⋃ n, E n) = ⨆ n, c (E n))
    (_hfin : ∀ K : Set X, IsCompact K → c K < ⊤)
    (ho : ∀ K : Set X, IsCompact K → c K = sInf (c '' {U : Set X | K ⊆ U ∧ IsOpen U}))
    (A : Set X) (ha : Analytic.analytic A) :
    c A = sSup (c '' {K : Set X | K ⊆ A ∧ IsCompact K}) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · by_contra! hgap
    obtain ⟨t, hlow, hhigh⟩ := exists_between hgap
    have hne : A.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      exact hgap.not_ge (le_sSup ⟨A, ⟨Subset.rfl, he ▸ isCompact_empty⟩, rfl⟩)
    obtain ⟨f, hf, rfl⟩ := (C02_01.analytic_iff_range hne).mp ha
    obtain ⟨b, hbound⟩ := exists_prefix_bounds f c t hf hm hb
      (lt_of_le_of_lt bot_le hlow) (hhigh.trans_le le_top) hhigh
    let B := {v : ℕ → ℕ | ∀ i, v i ≤ b i}
    have hk : IsCompact (f '' B) := (boundedSequencesCompact b).image hf
    have ht : t ≤ c (f '' B) := by
      rw [ho _ hk]
      apply le_sInf
      rintro _ ⟨U, ⟨hU, hopen⟩, rfl⟩
      obtain ⟨n, hn⟩ := prefixBoundsOfOpen b (f ⁻¹' U) (hopen.preimage hf)
        (image_subset_iff.mp hU)
      exact (hbound n).le.trans (hm (image_subset_iff.mpr hn))
    exact hlow.not_ge (ht.trans (le_sSup ⟨f '' B, ⟨image_subset_range _ _, hk⟩, rfl⟩))
  · rintro _ ⟨K, ⟨hK, _⟩, rfl⟩
    exact hm hK

end PC2D1.FND06.Capacity
