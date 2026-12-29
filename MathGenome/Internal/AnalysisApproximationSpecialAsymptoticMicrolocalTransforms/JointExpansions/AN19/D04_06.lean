import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FreeInverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.RestrictedKernel
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
namespace JointExpansions.AN19

theorem outgoingFreeGreen : Expected.outgoingFreeGreen := by
  refine ⟨FreeInverse.freeInverse, RestrictedKernel.restrictedKernel, ?_⟩
  intro B hB k R K hR hK f
  obtain ⟨S, hS, hkernel⟩ := FreeInverse.freeInverse k hR.1
  -- Both inverses have the same graph on the whole space.
  have agree (u : spaceL2) : R u = S u :=
    (hR.2 u (S u)).mp ((hS.2 u (S u)).mpr rfl)
  have hf : MemLp (B.indicator (⇑f)) 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr (Lp.memLp f)
  let F : spaceL2 := hf.toLp _
  have hF : ⇑F =ᵐ[volume] B.indicator (⇑f) := hf.coeFn_toLp
  refine ⟨F, hF, ?_⟩
  rw [agree F]
  filter_upwards [hK f, ae_restrict_of_ae (hkernel F)] with x hx hx'
  rw [hx.2, hx'.2]
  unfold greenIntegral
  rw [← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [hF] with y hy
  by_cases h : y ∈ B <;> simp [hy, h]

end JointExpansions.AN19
