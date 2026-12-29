import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.TagSteps
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_05

open Set MeasureTheory Filter
open scoped Topology

namespace FourVolumes.AN01.D02_05
variable {a b : ℝ}

private theorem sample (P : Partition a b) (t : Tagging P) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Ioc a b) :
    ∃ y ∈ Icc a b, dist y x ≤ mesh P ∧ TagSteps.step P t f (f a) x = f y := by
  rw [← (TagSteps.cover P).2.2, mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨he, hd⟩ := (TagSteps.values P t f (f a)).2.2.1 i x hi
  have hl : a ≤ P.point i.castSucc := by
    simpa only [P.first] using P.strictMono.monotone (Fin.zero_le i.castSucc)
  have hr : P.point i.succ ≤ b := by
    simpa only [P.last] using P.strictMono.monotone (Fin.le_last i.succ)
  exact ⟨t i, Icc_subset_Icc hl hr (t i).property, (dist_comm _ _).trans_le hd, he⟩

theorem tendsto_taggedSum (h : a < b) (F f : ℝ → ℝ) (hbv : BV F a b)
    (hc : RightContinuousOn F a b) (hb : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M)
    (hf : ∀ᵐ x ∂(dF F a b).totalVariation, ContinuousWithinAt f (Icc a b) x)
    (P : ℕ → Partition a b) (t : ∀ n, Tagging (P n))
    (hm : Tendsto (fun n => mesh (P n)) atTop (𝓝 0)) :
    Tendsto (fun n => D02_10.taggedSum h (P n) (t n) f F) atTop
      (𝓝 (∫ᵛ x, f x ∂•(dF F a b))) := by
  obtain ⟨M, hM⟩ := hb
  let μ := dF F a b
  let g := fun n => TagSteps.step (P n) (t n) f (f a)
  have hs : ∀ᵐ x ∂μ.variation, x ∈ Ioc a b := by
    rw [← totalVariation_eq_variation]
    exact ae_iff.mpr (dF_totalVariation_compl_Ioc F a b h hbv hc)
  rw [totalVariation_eq_variation] at hf
  have he : (fun n => D02_10.taggedSum h (P n) (t n) f F) =
      fun n => ∫ᵛ x, g n x ∂•μ :=
    funext fun n => (TagSteps.integral h F hbv hc (P n) (t n) f (f a)).2.symm
  rw [he]
  apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
  · exact fun n => (TagSteps.values (P n) (t n) f (f a)).2.2.2.aestronglyMeasurable
  · rw [← totalVariation_eq_variation]
    exact integrable_const _
  · intro n
    filter_upwards [hs] with x hx
    obtain ⟨y, hy, _, heq⟩ := sample (P n) (t n) f hx
    change ‖TagSteps.step (P n) (t n) f (f a) x‖ ≤ M
    rw [heq, Real.norm_eq_abs]
    exact hM y hy
  · filter_upwards [hs, hf] with x hx hfx
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp hfx ε hε
    filter_upwards [hm.eventually (gt_mem_nhds hδ)] with n hn
    obtain ⟨y, hy, hd, heq⟩ := sample (P n) (t n) f hx
    change dist (TagSteps.step (P n) (t n) f (f a) x) (f x) < ε
    rw [heq]
    exact hcont hy (hd.trans_lt hn)

theorem meshLimit {a b : ℝ} (h : a < b) (F f : ℝ → ℝ) (hbv : BV F a b)
    (hc : RightContinuousOn F a b) (hb : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M)
    (_hmeas : Measurable ((Icc a b).domRestrict f))
    (hf : ∀ᵐ x ∂(dF F a b).totalVariation, ContinuousWithinAt f (Icc a b) x) :
    D02_10.MeshLimit h f F (∫ᵛ x, f x ∂•(dF F a b)) := by
  rw [D02_10.meshIff]
  intro ε hε
  by_contra bad
  push Not at bad
  choose P hp t ht using fun n : ℕ => bad (1 / ((n : ℝ) + 1)) (by positivity)
  have hm : Tendsto (fun n => mesh (P n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => SingleVariableAnalysis.Riemann.mesh_nonneg (P n)) (fun n => (hp n).le)
  have hl := tendsto_taggedSum h F f hbv hc hb hf P t hm
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hl ε hε).exists
  rw [Real.dist_eq] at hn
  exact (ht n).not_gt hn

end FourVolumes.AN01.D02_05
