import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MixedDataNorm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open JointExpansions.AN19 Metric
open scoped ContDiff Topology
namespace JointExpansions.AN16.MixedDataNorm

abbrev chartAxis : Expected.chartAxisType := @JointExpansions.AN16.chartAxis

abbrev localizedPartial : Expected.localizedPartialType := @JointExpansions.AN16.localizedPartial

abbrev mixedDataNorm : Expected.mixedDataNormType := @JointExpansions.AN16.mixedDataNorm

/-- A concrete choice for the norm. The two weights interpolate across
the equatorial band where the height lies between -1/2 and 1/2. -/
def antipodalPartition {n : ℕ} (v : Direction n) : AngularPartition n Bool := by
  let h : Direction n → ℝ := fun w => inner ℝ v.val w.val + 1/2
  let f := Real.smoothTransition ∘ h
  have hc : Continuous h := by unfold h; fun_prop
  have hs (c : Direction n) : ContDiff ℝ ∞ (f ∘ angularParam c) := by
    have ha : ContDiff ℝ ∞ (fun x => (angularParam c x).val) :=
      (contDiff_stereoInvFunAux (v := c.val)).comp (perp c).subtypeL.contDiff
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.inner ℝ ha).add contDiff_const)
  refine
    { pole := fun b => if b then -v else v
      weight := fun b w => if b then f w else 1 - f w
      nonneg := ?_
      total := ?_
      smooth := ?_
      avoids := ?_ }
  · intro b w
    cases b
    · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    · exact Real.smoothTransition.nonneg _
  · intro w
    simp
  · intro b c
    cases b
    · exact contDiff_const.sub (hs c)
    · exact hs c
  · intro b
    rw [notMem_tsupport_iff_eventuallyEq]
    cases b
    · have hv : 1 < h v := by
        norm_num [h, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hv)] with w hw
      change 1 - Real.smoothTransition (h w) = 0
      rw [Real.smoothTransition.one_of_one_le (le_of_lt hw), sub_self]
    · have hv : h (-v) < 0 := by
        change inner ℝ v.val (-v.val) + 1/2 < 0
        norm_num [inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hv)] with w hw
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hw)

theorem localizedPartial_zero {n : ℕ} {ι : Type} [Fintype ι] (P : AngularPartition n ι)
    (g : Direction n → ℝ → ℂ) (i : ι)
    (a : Fin 0 → Fin (Module.finrank ℝ (perp (P.pole i)) + 1)) (z : Direction n × ℝ) :
    localizedPartial P g i a z = (P.weight i z.1 : ℂ) * g z.1 z.2 := by
  simp only [localizedPartial, JointExpansions.AN16.localizedPartial]
  split
  · rename_i he
    rw [he, image_eq_zero_of_notMem_tsupport (P.avoids i), Complex.ofReal_zero, zero_mul]
  · rename_i he
    rw [iteratedFDeriv_zero_apply]
    have hz : z.1 ∈ (stereographic (norm_eq_of_mem_sphere (P.pole i))).source := he
    simp only [hyperplaneChart, angularParam, OpenPartialHomeomorph.left_inv _ hz]

end JointExpansions.AN16.MixedDataNorm
