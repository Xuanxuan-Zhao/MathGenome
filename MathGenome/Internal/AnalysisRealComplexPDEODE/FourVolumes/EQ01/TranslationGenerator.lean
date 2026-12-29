import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TranslationGenerator
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.C0SemigroupAndGenerator
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/- Real scalar version of the tested-orbit argument in MathGenome's
ExpandedFA.Models.TranslationWeakDerivative, with a right generator limit. -/
noncomputable section
open MeasureTheory Filter Topology ExpandedFA.Semigroups
open scoped ContDiff Convolution
namespace FourVolumes.EQ01.TranslationGenerator
open Spec
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem shift_ae (t : ℝ) (f : X) :
    (shift t f : ℝ → ℝ) =ᵐ[volume] fun s => f (s + t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume t)

@[simp] theorem shift_zero (f : X) : shift 0 f = f := by
  apply Lp.ext
  simpa using shift_ae 0 f

theorem shift_add (t s : ℝ) (f : X) : shift (t+s) f = shift t (shift s f) := by
  change Lp.compMeasurePreserving _ _ f =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)
  simpa only [Function.comp_def, add_assoc] using
    (Lp.compMeasurePreserving_comp_apply f (measurePreserving_add_right volume s)
      (measurePreserving_add_right volume t))

theorem orbit_continuous (f : X) : Continuous (fun t => shift t f) := by
  let g : ℝ → C(ℝ, ℝ) := fun t => ⟨fun s => s + t, continuous_id.add continuous_const⟩
  have hg := ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (fun t => measurePreserving_add_right volume t) (by norm_num)

def semigroup : C0Semigroup ℝ X where
  operators t := (shift t).toContinuousLinearMap
  at_zero := ContinuousLinearMap.ext shift_zero
  add_time t s := ContinuousLinearMap.ext (shift_add t s)
  strong_zero f := by
    have h : Tendsto (fun t => shift t f) (𝓝[>] 0) (𝓝 (shift 0 f)) :=
      (orbit_continuous f).continuousWithinAt
    rw [shift_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change shift t f = shift (t.toNNReal : ℝ) f
    rw [Real.toNNReal_of_nonneg (show 0 ≤ t from le_of_lt ht)]
    rfl

variable (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
include hφ hc in
private theorem test_mem : MemLp φ 2 volume :=
  hφ.continuous.memLp_of_hasCompactSupport hc

private def test (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 2 2 ((test_mem φ hφ hc).toLp φ)

private theorem test_apply (f : X) : test φ hφ hc f = ∫ s, φ s * f s := by
  rw [test, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(test_mem φ hφ hc).coeFn_toLp] with s hs
  rw [hs]
  rfl

private theorem test_shift (f : X) (t : ℝ) :
    test φ hφ hc (shift t f) = ∫ s, φ (s-t) * f s := by
  rw [test_apply, ← integral_add_right_eq_self (fun s => φ (s-t) * f s) t]
  apply integral_congr_ae
  filter_upwards [shift_ae t f] with s hs
  simp only [hs, add_sub_cancel_right]

private theorem test_deriv (f : X) (t : ℝ) :
    HasDerivAt (fun r => test φ hφ hc (shift r f))
      (-(∫ s, deriv φ (s-t) * f s)) t := by
  let ψ := fun s => φ (-s)
  have hs : ContDiff ℝ ∞ ψ := hφ.comp contDiff_neg
  have hk : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.neg ℝ)
  have d (s : ℝ) : deriv ψ s = -deriv φ (-s) := by
    simpa [Function.comp_def] using
      ((hφ.differentiable (by simp) (-s)).hasDerivAt.scomp s (hasDerivAt_neg s)).deriv
  let B := (ContinuousLinearMap.mul ℝ ℝ)
  have e : (fun r => test φ hφ hc (shift r f)) = (f ⋆[B, volume] ψ) := by
    funext r
    rw [test_shift, convolution_def]
    simp [B, ψ, sub_eq_add_neg, mul_comm]
  rw [e]
  convert hk.hasDerivAt_convolution_right B
    ((Lp.memLp f).locallyIntegrable (by norm_num)) (hs.of_le (by simp)) t using 1
  rw [convolution_def, ← integral_neg]
  simp [B, d, sub_eq_add_neg, mul_comm]

variable {f w : X}

private theorem tested_weak (hw : WeakDerivative f w) (t : ℝ) :
    HasDerivAt (fun r => test φ hφ hc (shift r f)) (test φ hφ hc (shift t w)) t := by
  have a : ContDiff ℝ ∞ (fun s => φ (s - t)) := hφ.comp (contDiff_id.sub contDiff_const)
  have b : HasCompactSupport (fun s => φ (s - t)) := hc.comp_homeomorph (Homeomorph.subRight t)
  have d (s : ℝ) : deriv (fun x => φ (x - t)) s = deriv φ (s - t) := by
    simpa only [Function.comp_def, id_eq, one_smul] using!
      ((hφ.differentiable (by simp) (s - t)).hasDerivAt.scomp s
        ((hasDerivAt_id s).sub_const t)).deriv
  rw [test_shift, hw _ a b]
  simp only [d]
  exact test_deriv φ hφ hc f t

theorem shift_sub_integral (hw : WeakDerivative f w) (t : ℝ) :
    shift t f - f = ∫ s in (0 : ℝ)..t, shift s w := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro η hη hk
  let L := test η hη hk
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => tested_weak η hη hk hw s)
    ((L.continuous.comp (orbit_continuous w)).intervalIntegrable 0 t)
  rw [shift_zero] at hi
  simp only [smul_eq_mul, ← test_apply η hη hk]
  rw [map_sub, ← L.intervalIntegral_comp_comm ((orbit_continuous w).intervalIntegrable 0 t)]
  exact hi.symm

theorem orbit_deriv (hw : WeakDerivative f w) :
    HasDerivAt (fun t => shift t f) w 0 := by
  have h := orbit_continuous w
  have d := (intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 0) h.aestronglyMeasurable.stronglyMeasurableAtFilter
    h.continuousAt).add_const f
  simpa only [← shift_sub_integral hw, sub_add_cancel, shift_zero] using! d

private theorem graph_limit :
    (f,w) ∈ (Evolution.Expected.GeneratorValue semigroup).graph ↔
    Tendsto (fun t : ℝ => t⁻¹ • (shift t f - f)) (𝓝[>] 0) (𝓝 w) := by
  refine (mem_generator_graph_iff semigroup f w).trans ?_
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t⁻¹ • (shift (t.toNNReal : ℝ) f - f) = _
  rw [Real.toNNReal_of_nonneg (show 0 ≤ t from le_of_lt ht)]
  rfl

theorem generator_graph :
    (f,w) ∈ (Evolution.Expected.GeneratorValue semigroup).graph ↔ WeakDerivative f w := by
  rw [graph_limit]
  constructor
  · intro h η hη hk
    let L := test η hη hk
    have h₁ := (L.continuous.tendsto w).comp h
    have h₂ := (test_deriv η hη hk f 0).tendsto_slope_zero_right
    simp only [Function.comp_def, map_smul, map_sub, L] at h₁
    simp only [zero_add, shift_zero, sub_zero] at h₂
    have e := tendsto_nhds_unique h₁ h₂
    rwa [test_apply] at e
  · intro hw
    simpa only [zero_add, shift_zero] using (orbit_deriv hw).tendsto_slope_zero_right

theorem translation_generator : Spec.Statement :=
  ⟨shift_ae, shift_zero, shift_add, orbit_continuous, semigroup, fun _ _ => rfl,
    fun _ _ => generator_graph⟩

end FourVolumes.EQ01.TranslationGenerator
