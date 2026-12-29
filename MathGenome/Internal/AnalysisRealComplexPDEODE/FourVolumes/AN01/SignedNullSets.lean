import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedData
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedNullSets

open MeasureTheory Set
open scoped ENNReal Function

namespace FourVolumes.AN01

private theorem signed_of_variation_zero {μ : SignedMeasure ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (h : μ.totalVariation s = 0) : μ s = 0 := by
  rw [totalVariation_eq_variation] at h
  exact (VectorMeasure.variation_apply_eq_zero hs).mp h s Subset.rfl hs

theorem signedNullSets_iff (μ : SignedMeasure ℝ) (a b : ℝ) (hsupp : SupportedOnIcc μ a b) :
    (∀ s : Set ℝ, s ⊆ Icc a b → MeasurableSet s → volume s = 0 → μ s = 0) ↔
      μ.totalVariation ≪ volume.restrict (Icc a b) := by
  constructor
  · intro h
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    rw [Measure.restrict_apply hs] at hz
    have hi : μ.totalVariation (s ∩ Icc a b) = 0 := by
      rw [totalVariation_eq_variation]
      apply (VectorMeasure.variation_apply_eq_zero (hs.inter measurableSet_Icc)).mpr
      exact fun t ht ht' => h t (ht.trans inter_subset_right) ht' (measure_mono_null ht hz)
    exact measure_mono_null (show s ⊆ s ∩ Icc a b ∪ (Icc a b)ᶜ from
      fun x hx => or_iff_not_imp_right.mpr fun hn => ⟨hx, not_not.mp hn⟩)
      (measure_union_null hi hsupp)
  · intro hac s hsub hs hz
    apply signed_of_variation_zero hs
    apply hac
    rw [Measure.restrict_apply hs, inter_eq_self_of_subset_left hsub, hz]

private theorem signed_congr {μ : SignedMeasure ℝ} {m : Measure ℝ}
    (hac : μ.totalVariation ≪ m) {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (he : s =ᵐ[m] t) : μ s = μ t := by
  obtain ⟨h₁, h₂⟩ := ae_eq_set.mp (hac.ae_eq he)
  have e := VectorMeasure.of_sdiff_of_sdiff_eq_zero hs ht
    (signed_of_variation_zero (ht.diff hs) h₂)
  rw [signed_of_variation_zero (hs.diff ht) h₁, zero_add] at e
  exact e.symm

theorem signedCompletion (μ : SignedMeasure ℝ) (a b : ℝ) :
    let m := volume.restrict (Icc a b)
    μ.totalVariation ≪ m →
    ∃ (S : Set ℝ → ℝ) (V : Set ℝ → ℝ≥0∞),
      (∀ s t : Set ℝ, MeasurableSet t → s =ᵐ[m] t →
        S s = μ t ∧ V s = μ.totalVariation t) ∧
      (∀ s : Set ℝ, m s = 0 → S s = 0 ∧ V s = 0) ∧
      (∀ f : ℕ → Set ℝ, (∀ n, NullMeasurableSet (f n) m) →
        Pairwise (Disjoint on f) →
        HasSum (fun n => S (f n)) (S (⋃ n, f n)) ∧
        V (⋃ n, f n) = ∑' n, V (f n)) := by
  intro m hac
  let S := fun s => μ (toMeasurable m s)
  have rep (s t : Set ℝ) (ht : MeasurableSet t) (he : s =ᵐ[m] t) : S s = μ t := by
    have hs : NullMeasurableSet s m := ⟨t, ht, he⟩
    exact signed_congr hac (measurableSet_toMeasurable m s) ht
      (hs.toMeasurable_ae_eq.trans he)
  refine ⟨S, fun s => μ.totalVariation s, fun s t ht he =>
    ⟨rep s t ht he, measure_congr (hac.ae_eq he)⟩, ?_, ?_⟩
  · intro s hz
    exact ⟨(rep s ∅ MeasurableSet.empty (ae_eq_empty.mpr hz)).trans μ.empty, hac hz⟩
  · intro f hf hd
    obtain ⟨g, _, he, hg, hgd⟩ := exists_subordinate_pairwise_disjoint hf
      (hd.mono fun _ _ h => h.aedisjoint)
    have hu : (⋃ n, f n) =ᵐ[m] ⋃ n, g n := .countable_iUnion he
    constructor
    · rw [rep _ _ (MeasurableSet.iUnion hg) hu,
        show (fun n => S (f n)) = fun n => μ (g n) from funext fun n => rep _ _ (hg n) (he n)]
      exact μ.m_iUnion hg hgd
    · change μ.totalVariation (⋃ n, f n) = ∑' n, μ.totalVariation (f n)
      rw [measure_congr (hac.ae_eq hu), measure_iUnion hgd hg]
      exact tsum_congr fun n => measure_congr (hac.ae_eq (he n).symm)

end FourVolumes.AN01
