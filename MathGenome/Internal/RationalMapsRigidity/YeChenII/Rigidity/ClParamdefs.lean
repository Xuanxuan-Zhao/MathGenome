import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClParamdefs

noncomputable section

namespace YeChenII

abbrev ParameterSpace := ClParamdefsSpec.ParameterSpace
abbrev CoefficientIndex := ClParamdefsSpec.CoefficientIndex
abbrev ProjectiveCoefficients := ClParamdefsSpec.ProjectiveCoefficients

def pairCoefficients : ClParamdefsSpec.pairCoefficients_type :=
  ClParamdefsSpec.pairCoefficients

def normalizedCoefficients : ClParamdefsSpec.normalizedCoefficients_type :=
  ClParamdefsSpec.normalizedCoefficients

def coefficientChartSource : ClParamdefsSpec.coefficientChartSource_type :=
  ClParamdefsSpec.coefficientChartSource

def coefficientCoordinates : ClParamdefsSpec.coefficientCoordinates_type :=
  ClParamdefsSpec.coefficientCoordinates

def coefficientChartPoint : ClParamdefsSpec.coefficientChartPoint_type :=
  ClParamdefsSpec.coefficientChartPoint

def rationalChartDomain : ClParamdefsSpec.rationalChartDomain_type :=
  ClParamdefsSpec.rationalChartDomain

def ratInCoefficientChart : ClParamdefsSpec.ratInCoefficientChart_type :=
  ClParamdefsSpec.ratInCoefficientChart

def ParameterSphereHolomorphicOn : ClParamdefsSpec.ParameterSphereHolomorphicOn_type :=
  ClParamdefsSpec.ParameterSphereHolomorphicOn

def IsHolomorphicMotion : ClParamdefsSpec.IsHolomorphicMotion_type :=
  ClParamdefsSpec.IsHolomorphicMotion

open ClParamdefsSpec (coefficientChartSource_mk_type coefficientCoordinates_mk_type
  coefficientChartPoint_left_inv_type coefficientChartPoint_right_inv_type
  coefficientChartPoint_mem_source_type)

private theorem projectiveRep_apply {d : ℕ} {v : CoefficientIndex d → ℂ} (hv : v ≠ 0) :
    ∃ a : ℂˣ, ∀ i, (Projectivization.mk ℂ v hv).rep i = (a : ℂ) * v i := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact ⟨a, fun i => (congrFun ha i).symm⟩

theorem coefficientChartSource_mk : coefficientChartSource_mk_type := by
  intro d i v hv
  change (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0
  obtain ⟨a, ha⟩ := projectiveRep_apply hv
  rw [ha, mul_ne_zero_iff]
  simp

theorem coefficientCoordinates_mk : coefficientCoordinates_mk_type := by
  intro d i v hv _
  change WithLp.toLp 2 (fun j =>
    (Projectivization.mk ℂ v hv).rep (i.succAbove j) /
      (Projectivization.mk ℂ v hv).rep i) = _
  obtain ⟨a, ha⟩ := projectiveRep_apply hv
  congr 1
  funext j
  rw [ha, ha, mul_div_mul_left _ _ a.ne_zero]

theorem coefficientChartPoint_left_inv : coefficientChartPoint_left_inv_type := by
  intro d i p hp
  change p.rep i ≠ 0 at hp
  change Projectivization.mk ℂ _ _ = p
  conv_rhs => rw [← Projectivization.mk_rep p]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(p.rep i)⁻¹, ?_⟩
  change (p.rep i)⁻¹ • p.rep =
    i.insertNth (1 : ℂ) (fun j => p.rep (i.succAbove j) / p.rep i)
  apply Fin.eq_insertNth_iff.mpr
  constructor
  · change (p.rep i)⁻¹ * p.rep i = 1
    exact inv_mul_cancel₀ hp
  · funext j
    change (p.rep i)⁻¹ * p.rep (i.succAbove j) = p.rep (i.succAbove j) / p.rep i
    rw [div_eq_mul_inv, mul_comm]

theorem coefficientChartPoint_mem_source : coefficientChartPoint_mem_source_type := by
  intro d i t
  unfold ClParamdefsSpec.coefficientChartPoint
  apply (coefficientChartSource_mk i _ _).mpr
  simp [ClParamdefsSpec.normalizedCoefficients]

theorem coefficientChartPoint_right_inv : coefficientChartPoint_right_inv_type := by
  intro d i t
  unfold ClParamdefsSpec.coefficientChartPoint
  rw [coefficientCoordinates_mk]
  · apply WithLp.ofLp_injective
    funext j
    simp [ClParamdefsSpec.normalizedCoefficients]
  · simp [ClParamdefsSpec.normalizedCoefficients]

end YeChenII
