import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation

open scoped ENNReal NNReal

namespace Geo05

universe u v

abbrev IsDenseWithin : Specs.Geo05.IsDenseWithinType.{u} := @Specs.Geo05.IsDenseWithin

abbrev IsNet : Specs.Geo05.IsNetType.{u} := @Specs.Geo05.IsNet

abbrev HasNet : Specs.Geo05.HasNetType.{u} := @Specs.Geo05.HasNet

noncomputable abbrev distortion : Specs.Geo05.distortionType.{u, v} := @Specs.Geo05.distortion

abbrev IsApproximation : Specs.Geo05.IsApproximationType.{u, v} := @Specs.Geo05.IsApproximation

abbrev CompactApproxConverges : Specs.Geo05.CompactApproxConvergesType.{u, v} :=
  @Specs.Geo05.CompactApproxConverges

theorem isDenseWithin_iff {X : Type u} [MetricSpace X] {ε : ℝ≥0} {U N : Set X} :
    IsDenseWithin ε U N ↔ ∀ x ∈ U, ∃ y ∈ N, dist x y ≤ (ε : ℝ) := by
  change (∀ x ∈ U, ∃ y ∈ N, edist x y ≤ (ε : ℝ≥0∞)) ↔ _
  simp only [edist_le_coe, dist_le_coe]

theorem isDenseWithin_range_iff {X : Type u} {Y : Type v} [MetricSpace Y]
    {ε : ℝ≥0} {U : Set Y} {f : X → Y} :
    IsDenseWithin ε U (Set.range f) ↔ ∀ y ∈ U, ∃ x, dist (f x) y ≤ (ε : ℝ) := by
  rw [isDenseWithin_iff]
  constructor
  · intro h y hy
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h y hy
    exact ⟨x, by simpa only [dist_comm] using hx⟩
  · intro h y hy
    obtain ⟨x, hx⟩ := h y hy
    exact ⟨f x, Set.mem_range_self x, by simpa only [dist_comm] using hx⟩

theorem distortion_le_iff {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {ε : ℝ≥0} {f : X → Y} :
    distortion f ≤ (ε : ℝ≥0∞) ↔ ∀ x x', |dist (f x) (f x') - dist x x'| ≤ (ε : ℝ) := by
  simp only [distortion, Specs.Geo05.distortion, iSup_le_iff, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg]

theorem hasNet_iff_coveringNumber_le {X : Type u} [MetricSpace X]
    {ε : ℝ≥0} {U : Set X} {k : ℕ} :
    HasNet ε U k ↔ Metric.coveringNumber ε U ≤ k := by
  constructor
  · rintro ⟨N, ⟨hNU, hCover⟩, hCard⟩
    exact (Metric.IsCover.coveringNumber_le_encard hNU hCover).trans hCard
  · intro h
    have hFinite : Metric.coveringNumber ε U ≠ ⊤ :=
      (h.trans_lt (WithTop.coe_lt_top k)).ne
    obtain ⟨N, hNU, _, hCover, hCard⟩ := Metric.exists_set_encard_eq_coveringNumber hFinite
    exact ⟨N, ⟨hNU, hCover⟩, hCard.trans_le h⟩

end Geo05
