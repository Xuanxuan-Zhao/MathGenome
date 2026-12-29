import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropyLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTBoundedApprox
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set Real
open scoped Topology BoundedContinuousFunction
open private test_int from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
open private intervalInt from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTBoundedApprox

namespace A056.OT

variable {X : Type*} [TopologicalSpace X]

private lemma testBound (f : X →ᵇ ℝ) : ∃ C : ℝ, ∀ x, |f x| ≤ C :=
  ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩

theorem relativeEntropy_continuousTests : Spec.relativeEntropy_continuousTests := by
  intro X _ _ _ _ μ m
  rw [relativeEntropy_borel μ m]
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun hf => iSup_le fun hb => ?_
    obtain ⟨C, hC⟩ := hb
    have hr : ∀ x, f x ∈ Icc (-|C|) |C| :=
      fun x => abs_le.mp ((hC x).trans (le_abs_self _))
    let σ := (μ : Measure X) + (m : Measure X)
    obtain ⟨g, hg, hs, ht, _⟩ := Transport.boundedApprox σ
      (neg_le_self (abs_nonneg C)) f hf hr
    have hm (n) := (hg n).measurable
    have sublimit (ν : Measure X) [IsFiniteMeasure ν] (hle : ν ≤ σ) :
        Tendsto (fun n => ∫ x, |f x - g n x| ∂ν) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun n => integral_nonneg fun x => abs_nonneg _) ?_
      intro n
      exact integral_mono_measure hle (Eventually.of_forall fun x => abs_nonneg _)
        ((intervalInt σ hf hr).sub (intervalInt σ (hm n) (hs n))).abs
    have hμ := Transport.tendsto_integral_comp_Icc (μ : Measure X) hf hr hm hs
      (sublimit _ (Measure.le_add_right le_rfl)) id continuousOn_id
    have he := Transport.tendsto_integral_comp_Icc (m : Measure X) hf hr hm hs
      (sublimit _ (Measure.le_add_left le_rfl)) exp continuous_exp.continuousOn
    have hp := integral_exp_pos (test_int m hf ⟨C, hC⟩).2
    have hlim := continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hμ.sub (he.log hp.ne'))
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    exact le_iSup_of_le (BoundedContinuousFunction.ofNormedAddCommGroup (g n) (hg n)
      |C| (fun x => abs_le.mpr (hs n x))) le_rfl
  · exact iSup_le fun f => le_iSup_of_le (⇑f) (le_iSup_of_le f.continuous.measurable
      (le_iSup_of_le (testBound f) le_rfl))

theorem lowerSemicontinuous_relativeEntropy : Spec.lowerSemicontinuous_relativeEntropy := by
  intro X _ _ _ _
  have eq (μ m : ProbabilityMeasure X) := relativeEntropy_continuousTests μ m
  simp only [eq]
  apply lowerSemicontinuous_iSup
  intro f
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => exp (f x))
    (continuous_exp.comp f.continuous) (exp ‖f‖) (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x)))
  have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (X := X)
  apply Continuous.lowerSemicontinuous
  apply continuous_coe_real_ereal.comp
  refine ((h f).comp continuous_fst).sub (((h g).comp continuous_snd).log ?_)
  intro p
  exact (integral_exp_pos (test_int p.2 f.continuous.measurable (testBound f)).2).ne'

end A056.OT
