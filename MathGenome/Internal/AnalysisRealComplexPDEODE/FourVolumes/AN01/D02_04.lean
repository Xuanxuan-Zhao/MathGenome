import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.TagSteps
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_04

open Set MeasureTheory Filter
namespace FourVolumes.AN01
open SingleVariableAnalysis.Stieltjes
theorem continuousTaggedStieltjes :
  ∀ {a b : ℝ} (h : a < b) (F : ℝ → ℝ), BV F a b → RightContinuousOn F a b →
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
    let μ := dF F a b
    let I := ∫ᵛ x, f x ∂•μ
    let ω := fun r : ℝ => sSup {z : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      |x - y| ≤ r ∧ z = |f x - f y|}
    Integrable f μ.totalVariation ∧
    (∀ (P : Partition a b) (t : Tagging P),
      |D02_10.taggedSum h P t f F - I| ≤ ω (mesh P) * (μ.totalVariation (Ioc a b)).toReal ∧
      ω (mesh P) * (μ.totalVariation (Ioc a b)).toReal =
        ω (mesh P) * (variation F a b).toReal) ∧
    (∀ J, D02_10.MeshLimit h f F J ↔ J = I) ∧
    (∀ J, D02_10.RefinementLimit h f F J ↔ J = I)

    := by
  intro a b h F hb hc f hf μ I ω
  have hs : ∀ᵐ x ∂μ.totalVariation, x ∈ Ioc a b :=
    ae_iff.mpr (dF_totalVariation_compl_Ioc F a b h hb hc)
  have hi : Integrable f μ.totalVariation := by
    have hr : μ.totalVariation.restrict (Icc a b) = μ.totalVariation :=
      Measure.restrict_eq_self_of_ae_mem (hs.mono fun _ hx => Ioc_subset_Icc_self hx)
    exact hr ▸ (show Integrable f (μ.totalVariation.restrict (Icc a b)) from
      hf.integrableOn_compact isCompact_Icc)
  have hm : μ.totalVariation univ = μ.totalVariation (Ioc a b) := by
    apply measure_congr
    filter_upwards [hs] with x hx
    exact propext ⟨fun _ => hx, fun _ => mem_univ _⟩
  let A := fun r : ℝ => {z : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      |x - y| ≤ r ∧ z = |f x - f y|}
  have bounded (r : ℝ) : BddAbove (A r) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine ⟨C + C, ?_⟩
    rintro _ ⟨x, hx, y, hy, _, rfl⟩
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (hC x hx) (hC y hy))
  have estimate (P : Partition a b) (t : Tagging P) :
      |D02_10.taggedSum h P t f F - I| ≤ ω (mesh P) * (μ.totalVariation (Ioc a b)).toReal := by
    let g := TagSteps.step P t f 0
    obtain ⟨hg, he⟩ := TagSteps.integral h F hb hc P t f 0
    have hg' : μ.Integrable g := by
      rw [VectorMeasure.Integrable, ← totalVariation_eq_variation]
      exact hg
    have hf' : μ.Integrable f := by
      rw [VectorMeasure.Integrable, ← totalVariation_eq_variation]
      exact hi
    have pointwise : ∀ᵐ x ∂μ.totalVariation, |g x - f x| ≤ ω (mesh P) := by
      filter_upwards [hs] with x hx
      have hx' := Ioc_subset_Icc_self hx
      rw [← (TagSteps.cover P).2.2, mem_iUnion] at hx
      obtain ⟨i, hix⟩ := hx
      obtain ⟨hv, hd⟩ := (TagSteps.values P t f 0).2.2.1 i x hix
      have ht : (t i : ℝ) ∈ Icc a b := by
        have hl := P.strictMono.monotone (Fin.zero_le i.castSucc)
        have hu := P.strictMono.monotone (Fin.le_last i.succ)
        rw [P.first] at hl
        rw [P.last] at hu
        exact ⟨hl.trans (t i).property.1, (t i).property.2.trans hu⟩
      unfold g
      rw [hv, abs_sub_comm]
      rw [Real.dist_eq] at hd
      exact le_csSup (bounded _) ⟨x, hx', t i, ht, hd, rfl⟩
    rw [← he]
    change |(∫ᵛ x, g x ∂•μ) - ∫ᵛ x, f x ∂•μ| ≤ _
    rw [← VectorMeasure.integral_fun_sub hg' hf']
    refine (abs_signedIntegral_le μ _ (hg.sub hi)).trans ?_
    refine (integral_mono_ae (hg.sub hi).abs (integrable_const (ω (mesh P))) pointwise).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm, Measure.real, hm]
  refine ⟨hi, fun P t => ⟨estimate P t, ?_⟩, ?_⟩
  · rw [show μ.totalVariation (Ioc a b) = variation F a b from
      dF_totalVariation_Ioc F a b h hb hc a b le_rfl h.le le_rfl]
  have lim : D02_10.MeshLimit h f F I := by
    apply (D02_10.meshIff h f F I).mpr
    intro ε hε
    let M := (μ.totalVariation (Ioc a b)).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hp : 0 < ε / (M + 1) := by positivity
    obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) _ hp
    refine ⟨δ, hd, fun P hP t => (estimate P t).trans_lt ?_⟩
    have hw : ω (mesh P) ≤ ε / (M + 1) := by
      have hn : (A (mesh P)).Nonempty :=
        ⟨|f a - f a|, a, left_mem_Icc.mpr h.le, a, left_mem_Icc.mpr h.le,
          by simpa using SingleVariableAnalysis.Riemann.mesh_nonneg P, rfl⟩
      apply csSup_le hn
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      rw [← Real.dist_eq]
      exact (hu x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt hP)).le
    calc
      _ ≤ ε / (M + 1) * M := mul_le_mul_of_nonneg_right hw hM
      _ < ε / (M + 1) * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) hp
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have ref := MeshBridge.refinementLimit_of_meshLimit h.le lim
  exact ⟨fun _ => ⟨fun l => refinementLimit_unique
    (MeshBridge.refinementLimit_of_meshLimit h.le l) ref, by rintro rfl; exact lim⟩,
    fun _ => ⟨fun l => refinementLimit_unique l ref, by rintro rfl; exact ref⟩⟩

end FourVolumes.AN01
