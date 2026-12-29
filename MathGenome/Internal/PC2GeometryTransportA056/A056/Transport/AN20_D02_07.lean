import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEntropySupport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPotentialChord

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section
namespace A056.OT
open SmoothSupport

private lemma potentialTangent {d : ℕ} {V : E d → ℝ} {K : ℝ}
    (hv : Differentiable ℝ V)
    (hc : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2))
    (z : E d × E d) :
    ⟪gradient V z.1, z.2 - z.1⟫ + K / 2 * ‖z.1 - z.2‖ ^ 2 ≤ V z.2 - V z.1 := by
  have hl : Tendsto (fun t => (V (interpolatePoint t z) - V z.1) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient V z.1, z.2 - z.1⟫) := by
    simpa only [zero_add, show interpolatePoint 0 z = z.1 by simp [interpolatePoint],
      smul_eq_mul, div_eq_inv_mul] using (along hv z 0).tendsto_slope_zero_right
  have hq : Tendsto (fun t => K / 2 * (1 - t) * ‖z.1 - z.2‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (K / 2 * ‖z.1 - z.2‖ ^ 2)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => K / 2 * (1 - t) * ‖z.1 - z.2‖ ^ 2)
      by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
  apply le_of_tendsto (hl.add hq)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
  simp only [interpolatePoint]
  rw [← le_sub_iff_add_le, div_le_iff₀ (show 0 < t from ht)]
  linarith only [potentialChord V K hc z.1 z.2 t ⟨le_of_lt ht, le_of_lt ht'⟩]

theorem entropySubgradient : Spec.entropySubgradient := by
  intro d hd μ ν ρ C π hμ hν he hp hr hg ho h D
  obtain ⟨_, _, _, hi, hs⟩ := entropySupport hd μ ν ρ C π hμ hν he hp hr hg ho
  refine ⟨hs, ?_⟩
  intro V K hv hc ha hb hgV G
  let J := (π : Measure (E d × E d))
  let L := fun z : E d × E d => ⟪gradient V z.1, z.2 - z.1⟫
  have sq : Integrable (fun z => ‖z.1 - z.2‖ ^ 2) J := by
    simpa only [Real.rpow_two] using euclideanCouplingMoment (p := 2) (by norm_num) μ.2 ν.2 ho.1
  have il : Integrable L J := by
    rw [← ho.1.1, ProbabilityMeasure.toMeasure_map] at hgV
    have a := hgV.comp_of_map measurable_fst.aemeasurable
    have b : MemLp (fun z => z.2 - z.1) 2 J := by
      apply (memLp_two_iff_integrable_sq_norm
        (continuous_snd.sub continuous_fst).aestronglyMeasurable).mpr
      simpa only [Pi.sub_apply, norm_sub_rev] using sq
    exact (a.norm.integrable_mul b.norm).mono'
      (a.aestronglyMeasurable.inner b.aestronglyMeasurable)
      (Eventually.of_forall fun z => norm_inner_le_norm _ _)
  have dh : Differentiable ℝ h := (hr.log (fun x => (hp x).ne')).differentiable one_ne_zero
  have dv := hv.differentiable one_ne_zero
  have eq : G = fun z => D z + L z := by
    funext z
    simp only [G,D,L,inner_gradient_left,fderiv_add (dh _) (dv _),ContinuousLinearMap.add_apply]
  rw [eq]
  refine ⟨hi.add il, ?_⟩
  have cost : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂J) = Wp μ ν ^ 2 := by
    have e := (wp_rpow μ ν).trans (ho.2.symm.trans (planCost_power (μ := μ) (ν := ν) ho.1))
    simpa only [Real.rpow_two, dist_eq_norm] using (EReal.coe_injective e).symm
  have lower : (∫ z, L z ∂J) + K / 2 * Wp μ ν ^ 2 ≤
      (∫ x, V x ∂(ν.law : Measure (E d))) - ∫ x, V x ∂(μ.law : Measure (E d)) := by
    rw [← ho.1.1, ProbabilityMeasure.toMeasure_map] at ha
    rw [← ho.1.2, ProbabilityMeasure.toMeasure_map] at hb
    rw [← ho.1.1, ← ho.1.2, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map]
    have a : Integrable (fun z => V z.1) J := ha.comp_measurable measurable_fst
    have b : Integrable (fun z => V z.2) J := hb.comp_measurable measurable_snd
    rw [MeasureTheory.integral_map measurable_snd.aemeasurable hv.continuous.aestronglyMeasurable,
      MeasureTheory.integral_map measurable_fst.aemeasurable hv.continuous.aestronglyMeasurable,
      ← cost, ← integral_const_mul, ← MeasureTheory.integral_add il (sq.const_mul _),
      ← MeasureTheory.integral_sub b a]
    exact integral_mono (il.add (sq.const_mul _)) (b.sub a) (potentialTangent dv hc)
  have em := EReal.coe_toReal hμ (entropyData hd μ hμ).1
  have en := EReal.coe_toReal hν (entropyData hd ν hν).1
  rw [← en, ← em, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hs
  rw [MeasureTheory.integral_add hi il, freeEnergy, freeEnergy, potentialIntegral,
    potentialIntegral, integral_real hb, integral_real ha, ← en, ← em, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  change (∫ z, D z ∂J) ≤ _ at hs
  change (∫ z, D z ∂J) + (∫ z, L z ∂J) + _ ≤ _
  linarith only [hs, lower]

end A056.OT
