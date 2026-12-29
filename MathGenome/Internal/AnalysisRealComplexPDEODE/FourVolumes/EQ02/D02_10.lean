import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_01
import Mathlib.Topology.Compactness.Lindelof

open Set MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ02.D02_10
universe u

private theorem transfer {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set (ℝ × E)} {f g : ℝ → E → E}
    (h : ∀ᵐ t ∂volume, ∀ x, (t, x) ∈ U → f t x = g t x)
    {I : Set ℝ} {x : ℝ → E} (hx : IntegralSolution U f I x) :
    IntegralSolution U g I x := by
  obtain ⟨s, hi, hs, hg, hc, hint, heq⟩ := hx
  have he (a : ℝ) (ha : a ∈ I) (b : ℝ) (hb : b ∈ I) :
      (fun t => f t (x t)) =ᵐ[volume.restrict (uIoc a b)] (fun t => g t (x t)) := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_uIoc] with t ht ht'
    exact ht _ (hg t (hi.1.uIcc_subset ha hb (uIoc_subset_uIcc ht')))
  refine ⟨s, hi, hs, hg, hc, fun a ha b hb =>
    (intervalIntegrable_congr_ae (he a ha b hb)).mp (hint a ha b hb), ?_⟩
  intro t ht
  exact (heq t ht).trans (congrArg (x s + ·)
    (intervalIntegral.integral_congr_ae_restrict (he s hs t ht)))

theorem invariance : Spec.invariance.{u} := by
  intro E _ _ _ U f g h I x
  exact ⟨transfer h, transfer (h.mono fun t ht y hy => (ht y hy).symm)⟩

theorem diagonal : Spec.diagonal := by
  unfold Spec.diagonal
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    filter_upwards [volume.ae_ne x] with t ht
    exact ite_eq_right ht
  · intro t h
    have he : d t =ᶠ[𝓝[≠] t] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ite_eq_right (Ne.symm (show x ≠ t from hx))
    have hz := tendsto_nhds_unique_of_eventuallyEq
      (h.continuousWithinAt (s := {t}ᶜ)).tendsto tendsto_const_nhds he
    simp [d] at hz
  · refine ⟨0, ⟨ordConnected_univ, nontrivial_univ⟩, mem_univ _,
      fun _ _ => mem_univ _, continuous_id.continuousOn, ?_, ?_⟩
    · intro a _ b _
      simp [d]
    · intro t _
      simp [d, intervalIntegral.integral_const]
  · rintro ⟨s, _, _, _, _, _, h⟩
    have h0 := h 0 (mem_univ _)
    have h1 := h 1 (mem_univ _)
    simp at h0 h1
    exact zero_ne_one (h0.trans h1.symm)

theorem recovery : Spec.recovery.{u} := by
  intro E _ _ _ U f g h
  have localEq (z : U) : ∃ C : Set (ℝ × E), C ∈ 𝓝 z.val ∧
      ∀ᵐ t ∂volume, ∀ x, (t, x) ∈ C → f t x = g t x := by
    obtain ⟨a,b,r,hr,_,hj,_,hf,hg,he⟩ := h z z.property
    rw [nhdsWithin_univ] at hj
    refine ⟨_, prod_mem_nhds hj (Metric.closedBall_mem_nhds _ hr), ?_⟩
    have hb := @D02_01.commonBound E _ _ _ (Icc a b) (Metric.closedBall z.val.2 r)
      (fun t x => f t x - g t x) (fun _ => 0)
      (by filter_upwards [hf,hg] with t ht hu using ht.sub hu)
      (by
        intro x hx
        filter_upwards [he x hx] with t ht
        simp [ht])
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hb] with t ht x hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (ht hx.1 x hx.2))
  choose C hc he using localEq
  obtain ⟨D, hd, hcover⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover'
    (fun z hz => C ⟨z,hz⟩) (fun z hz => hc ⟨z,hz⟩)
  have hall : ∀ᵐ t ∂volume, ∀ z ∈ D, ∀ x, (t, x) ∈ C z → f t x = g t x :=
    (ae_ball_iff hd).2 fun z _ => he z
  filter_upwards [hall] with t ht x hx
  obtain ⟨z,hz,hmem⟩ := mem_iUnion₂.mp (hcover hx)
  exact ht z hz x hmem

end FourVolumes.EQ02.D02_10
