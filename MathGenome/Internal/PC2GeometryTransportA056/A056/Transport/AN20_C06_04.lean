import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEntropyLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Topology
open scoped ENNReal
open private nonneg_bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC

namespace A056.OT.C06_04

theorem relativeEntropy_continuousTests : Spec.relativeEntropy_continuousTests :=
  A056.OT.relativeEntropy_continuousTests

theorem lowerSemicontinuous_relativeEntropy : Spec.lowerSemicontinuous_relativeEntropy :=
  A056.OT.lowerSemicontinuous_relativeEntropy

theorem entropy_lowerBound : Spec.entropy_lowerBound :=
  A056.OT.entropy_lowerBound

private lemma finite {d : ℕ} (μ : ProbabilityMeasure (E d)) (h : secondMoment μ < ∞) :
    HasFiniteMoment 2 μ := by
  apply (euclideanMomentIff (p := 2) (by norm_num) μ).mpr
  simp only [Real.rpow_two]
  exact ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x => sq_nonneg ‖x‖)).mpr h⟩

private lemma shiftContinuous (c : ℝ) : Continuous (fun x : EReal => x + (c : EReal)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (EReal.continuousAt_add (p := (x, (c : EReal)))
    (.inr (EReal.coe_ne_bot c)) (.inr (EReal.coe_ne_top c))).comp
    (f := fun y : EReal => (y, (c : EReal)))
    (continuous_id.prodMk continuous_const).continuousAt

theorem entropy_le_liminf : Spec.entropy_le_liminf := by
  intro d p q M hp hM hb
  have hq : secondMoment q ≤ M := by
    have hc : Continuous (fun x : E d => ENNReal.ofReal (‖x‖ ^ 2)) := 
      ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
    refine (nonneg_bound hp hc.lowerSemicontinuous).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun a ha =>
      let ⟨j, hj⟩ := ha.exists
      hj.trans (hb j)
  have hzero : Tendsto (fun a : ℝ => ((-a * M.toReal : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => -a * M.toReal) := by fun_prop
    simpa only [Function.comp_def, neg_zero, zero_mul, EReal.coe_zero] using
      ((continuous_coe_real_ereal.comp hc).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht : Tendsto (fun a : ℝ => entropy q + ((-a * M.toReal : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (entropy q)) := by
    have h := (EReal.continuousAt_add (p := (entropy q, (0 : EReal)))
      (.inr (by simp)) (.inr (by simp))).tendsto.comp
      ((tendsto_const_nhds (x := entropy q)).prodMk_nhds hzero)
    simpa only [Function.comp_def, add_zero] using h
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  obtain ⟨m, _, eq⟩ := gaussianEntropy d ha
  let c := -a * M.toReal - Real.log (gaussianMass d a).toReal
  have hs := (shiftContinuous c).comp_lowerSemicontinuous
    (lowerSemicontinuous_relativeEntropy (X := E d)) (fun _ _ h => add_le_add_left h _)
  refine le_trans (b := relativeEntropy q m + (c : EReal)) ?_ ?_
  · rw [eq q (finite q (hq.trans_lt hM)), add_assoc, ← EReal.coe_add]
    apply add_le_add_right
    apply EReal.coe_le_coe_iff.mpr
    unfold c
    linarith [mul_nonneg ha.le (secondMoment q).toReal_nonneg]
  · apply le_of_forall_lt_imp_le_of_dense
    intro b h
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [(hp.prodMk_nhds (tendsto_const_nhds (x := m))).eventually
      (hs (q, m) b h)] with j hj
    rw [eq (p j) (finite _ ((hb j).trans_lt hM))]
    refine hj.le.trans (add_le_add_right ?_ _)
    exact EReal.coe_le_coe_iff.mpr (sub_le_sub (mul_le_mul_of_nonpos_left (ENNReal.toReal_mono hM.ne (hb j)) (neg_nonpos.mpr ha.le)) le_rfl)

end A056.OT.C06_04
