import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C01_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.AffineBounds
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.GradientConvexExistence

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17

private theorem weakOfMap {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {v : X}
    (h : Tendsto (fun n => toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X v))) :
    Tendsto u atTop (@nhds _ (VariationalNotes.Existence.Specs.weakTopology X) v) := by
  unfold VariationalNotes.Existence.Specs.weakTopology
  rw [nhds_induced, tendsto_comap_iff]
  exact h

set_option maxHeartbeats 800000 in
theorem fixedTraceMinimum : C01_03Specs.fixedTraceMinimum := by
  intro d m hd Ω hΩ p hp u₀ F c g a hF hconv ha hLip hc hg hlow hfin
  by_cases hm : m = 0
  · subst m
    obtain ⟨v, hv, r, hr⟩ := hfin
    refine ⟨v, hv, r, hr, fun w _ => ?_⟩
    have he : v = w := by
      apply Sobolev.value_injective Ω p
      apply Lp.ext
      exact Eventually.of_forall fun _ => Subsingleton.elim _ _
    exact le_of_eq (congrArg _ he)
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero m := ⟨hm⟩
  have : IsFiniteMeasure (domainMeasure Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  -- The lower-order term in the general coercivity estimate vanishes.
  let q : Exponent := ⟨1, le_rfl⟩
  have H : CoercivityHypotheses Ω p q F c 0 g := by
    refine ⟨hΩ, hp, hF.1, hF.2, hc, le_rfl, hg, ?_⟩
    simpa only [zero_mul, sub_zero] using hlow
  obtain ⟨I, hI, u, hu, _, hb, ht⟩ :=
    affine_bounded_minimizing_sequence Ω p q u₀ F c 0 g H hfin
  obtain ⟨k, hk, v, hv, hw, hs⟩ :=
    affine_strong_weak_subsequence Ω p hp hΩ u₀ u hu hb
  have hl : ∀ᵐ x ∂domainMeasure Ω, ∀ s A, -g x ≤ F x s A := by
    filter_upwards [hlow] with x hx
    intro s A
    refine le_trans ?_ (hx s A)
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _))
  have hlim : energy Ω m p F v ≤ liminf (fun n => energy Ω m p F (u (k n))) atTop := by
    apply fieldEnergy_liminf hp hF hg hl hconv ha hLip
      (fun n => value Ω m p (u (k n))) (value Ω m p v)
      (fun n => gradient Ω m p (u (k n))) (gradient Ω m p v) hs
    apply weakOfMap (X := VariationalNotes.Sobolev.GradientLp Ω m p)
    exact ((WeakSpace.map (gradient Ω m p)).continuous.tendsto _).comp hw
  have hsub : Tendsto (fun n => energy Ω m p F (u (k n))) atTop (𝓝 (I : EReal)) :=
    ht.comp hk.tendsto_atTop
  rw [hsub.liminf_eq, ← hI] at hlim
  have heq := le_antisymm hlim (sInf_le (Set.mem_image_of_mem _ hv))
  refine ⟨v, hv, I, heq.trans hI, fun w hw' => ?_⟩
  exact hlim.trans (sInf_le (Set.mem_image_of_mem _ hw'))

end FourVolumeAnalysis.AN17
