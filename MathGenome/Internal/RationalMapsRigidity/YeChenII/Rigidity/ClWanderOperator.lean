import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWanderOperator
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTransportWander
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClChain
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcvariation

open Set

namespace YeChenII

open ClTransportWanderSpec (BoundedDiskCoefficients)
open QcvariationSpec (solution)
open ClWanderOperatorSpec

/-- Interpret the two coefficients of the Cauchy solution as a section along the identity. -/
private def vectorSectionLinear : ((ℂ → ℂ) × ℂ) →ₗ[ℂ] SectionAlong id where
  toFun v := vectorFieldSection ⟨v.1, v.2⟩
  map_add' := by
    intro v w
    funext p
    cases p using OnePoint.rec <;> rfl
  map_smul' := by
    intro a v
    funext p
    cases p using OnePoint.rec <;> rfl

theorem wandering_operator : wandering_operator_type := by
  intro d f U hTail g h hChart
  obtain ⟨T, hT⟩ := wandering_transport f U hTail g h hChart
  let A : BoundedDiskCoefficients →ₗ[ℂ] SectionAlong f.val :=
    (infinitesimalConjugacy f.val).comp
      (vectorSectionLinear.comp (Qcvariation.solutionLinear.comp T))
  have hA (ω : BoundedDiskCoefficients) :
      A ω = infinitesimalConjugacy f.val (vectorFieldSection (solution (T ω))) := by
    change infinitesimalConjugacy f.val (vectorSectionLinear (Qcvariation.solutionLinear (T ω))) = _
    rw [Qcvariation.solutionLinear_apply]
    rfl
  have hHolomorphic (ω : BoundedDiskCoefficients) : A ω ∈ holomorphicSections f.val := by
    rw [hA]
    exact (section_holomorphic_iff_invariant f (solution (T ω)) (T ω).val
      (fun c => (Qcvariation.solution_continuous (T ω) c).continuousOn)
      (Qcvariation.solution_dbar (T ω))).mpr (hT ω).1
  refine ⟨T, A.codRestrict (holomorphicSections f.val) hHolomorphic, ?_, ?_⟩
  · intro ω
    obtain ⟨hInv, hOff, hJulia, hPull, hNorm⟩ := hT ω
    exact ⟨hInv, hOff, hJulia, hPull, hNorm, Qcvariation.solution_continuous (T ω),
      Qcvariation.solution_dbar (T ω), hA ω⟩
  · intro e he K hK hSubset
    obtain ⟨C, hC, δ, hδ, hBound⟩ := Qcvariation.solution_chart_modulus e he K hK hSubset
    refine ⟨C, hC, δ, hδ, fun ω z w hz hw hr hrδ => ?_⟩
    exact (hBound (T ω) z w hz hw hr hrδ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT ω).2.2.2.2 hC.le) hr.le)
        (by positivity))

end YeChenII
