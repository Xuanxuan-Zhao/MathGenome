import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.CompactPrimitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACPrimitive
import MathGenome.Internal.VariationalMethods.VariationalNotes.FixedPoints.Schauder
import Mathlib.Tactic.Linarith

open Set MeasureTheory Filter
open scoped Topology Interval
namespace FourVolumes.EQ02.D02_04
universe u

private lemma shortInterval {a b s ρ : ℝ} {m : ℝ → ℝ}
    (hs : Icc a b ∈ 𝓝 s) (hm : IntegrableOn m (Icc a b) volume) (hρ : 0 < ρ) :
    ∃ c d : ℝ, c < s ∧ s < d ∧ Icc c d ⊆ Icc a b ∧ (∫ t in Icc c d, m t) < ρ := by
  have hs' := mem_of_mem_nhds hs
  have eq := uIcc_of_le (hs'.1.trans hs'.2)
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (show IntegrableOn m (uIcc a b) volume by rwa [eq]).intervalIntegrable
    (show s ∈ uIcc a b by rwa [eq])
  rw [eq] at hc
  let M (t : ℝ) := ∫ r in s..t, m r
  have small : M ⁻¹' Ioo (-(ρ / 2)) (ρ / 2) ∈ 𝓝 s := by
    apply (hc.continuousAt hs).preimage_mem_nhds
    have zero : M s = 0 := by simp [M]
    exact Ioo_mem_nhds (show -(ρ / 2) < M s by rw [zero]; linarith)
      (show M s < ρ / 2 by rw [zero]; linarith)
  obtain ⟨c, d, _, hn, sub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hs small)
  obtain ⟨hl, hr⟩ := Icc_mem_nhds_iff.mp hn
  have hcd := (hl.trans hr).le
  have h₁ := sub (left_mem_Icc.mpr hcd)
  have h₂ := sub (right_mem_Icc.mpr hcd)
  refine ⟨c, d, hl, hr, sub.trans inter_subset_left, ?_⟩
  have hi (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable m volume s t :=
    intervalIntegrable_iff.mpr (hm.mono_set
      (uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs' ht)))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
    ← intervalIntegral.integral_interval_sub_left (hi d h₂.1) (hi c h₁.1)]
  change M d - M c < ρ
  linarith only [show -(ρ / 2) < M c from h₁.2.1, show M d < ρ / 2 from h₂.2.2]

theorem localExistence : localExistenceType.{u} := by
  intro E _ _ _ U f hf s ξ h
  obtain ⟨a, b, ρ, hρ, _, hn, hU, hmeas, hcont, m, hm, hpos, hb⟩ := hf.2 (s, ξ) h
  rw [nhdsWithin_univ] at hn
  obtain ⟨c, d, hl, hr, sub, small⟩ := shortInterval hn hm hρ
  have hs : s ∈ Icc c d := ⟨hl.le, hr.le⟩
  have hm' := hm.mono_set sub
  have hp' := ae_restrict_of_ae_restrict_of_subset sub hpos
  have hb' : AEForAllStates (Icc c d) (Metric.closedBall ξ ρ) (fun t z => ‖f t z‖ ≤ m t) :=
    ae_restrict_of_ae_restrict_of_subset sub hb
  have hf' : CaratheodoryOn (Icc c d) (Metric.closedBall ξ ρ) f :=
    ⟨fun z hz => AEMeasurable.mono_measure (hmeas z hz) (Measure.restrict_mono_set _ sub),
      ae_restrict_of_ae_restrict_of_subset sub hcont, m, hm', hp', hb'⟩
  obtain ⟨hne, hclosed, hconv, _, T, hT, formula, compact⟩ :=
    compactPrimitive hs hf' hm' hb' hp' small
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨y, hy⟩ := VariationalNotes.FixedPoints.Schauder.fixed_point
    _ _ hne hclosed hconv T hT compact
  let x (t : ℝ) := if ht : t ∈ Icc c d then y.val ⟨t, ht⟩ else ξ
  have hg : GraphIn U (Icc c d) x := by
    intro t ht
    apply hU
    exact ⟨sub ht, by simpa only [x, dite_eq_left ht] using y.property.2 ⟨t, ht⟩⟩
  have xc : ContinuousOn x (Icc c d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert y.val.continuous using 1
    ext t
    exact dite_eq_left t.property
  have integral (t : ℝ) (ht : t ∈ Icc c d) : x t = ξ + ∫ r in s..t, f r (x r) := by
    have eq := formula y ⟨t, ht⟩
    rw [hy] at eq
    exact (dite_eq_left ht).trans eq
  obtain ⟨hac, hd, init⟩ := (ACPrimitive.iff_integral (ξ := ξ) hf ordConnected_Icc hg hs).mpr
    ⟨xc, integral⟩
  exact ⟨c, d, hl, hr, x, ⟨⟨ordConnected_Icc,
    ⟨c, left_mem_Icc.mpr (hl.trans hr).le, s, hs, hl.ne⟩⟩, hg, hac, hd⟩, hs, init⟩

end FourVolumes.EQ02.D02_04
