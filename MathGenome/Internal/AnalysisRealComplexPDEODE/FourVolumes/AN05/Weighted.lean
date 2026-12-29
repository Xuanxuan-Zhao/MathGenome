import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted

noncomputable section
open scoped ComplexConjugate
namespace FourVolumes.AN05.Weighted

abbrev AntiIndex := @FourVolumes.AN05.AntiIndex
abbrev AntiFiber := @FourVolumes.AN05.AntiFiber
abbrev antiBasis := @FourVolumes.AN05.antiBasis
abbrev weightedMeasure := @FourVolumes.AN05.weightedMeasure
abbrev WeightedL2 := @FourVolumes.AN05.WeightedL2
abbrev weightedInner := @FourVolumes.AN05.weightedInner
abbrev weightedD := @FourVolumes.AN05.weightedD
abbrev signedCoeff := @FourVolumes.AN05.signedCoeff
abbrev formalAdjoint := @FourVolumes.AN05.formalAdjoint
abbrev adjointBoundary := @FourVolumes.AN05.adjointBoundary
abbrev hessianOperator := @FourVolumes.AN05.hessianOperator
abbrev antiCoord := @FourVolumes.AN05.antiCoord
abbrev RepresentsAnti := @FourVolumes.AN05.RepresentsAnti
abbrev maximalGraph := @FourVolumes.AN05.maximalGraph
abbrev maximalDelBar := @FourVolumes.AN05.maximalDelBar
abbrev hilbertDelBarAdjoint := @FourVolumes.AN05.hilbertDelBarAdjoint

theorem hessianPairing {n q : ℕ} (φ : Cn n → ℝ) (z : Cn n)
    (v w : AntiFiber n (q+1)) : inner ℂ w (FourVolumes.AN05.hessianOperator q φ z v) =
    ∑ J : AntiIndex n q, ∑ j, ∑ k,
      partialZ j (partialZBar k (fun x => (φ x : ℂ))) z *
        FourVolumes.AN05.signedCoeff j J v * conj (FourVolumes.AN05.signedCoeff k J w) := by
  simp only [FourVolumes.AN05.hessianOperator, ContinuousLinearMap.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, inner_sum, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, RCLike.inner_apply, mul_assoc]

end FourVolumes.AN05.Weighted
