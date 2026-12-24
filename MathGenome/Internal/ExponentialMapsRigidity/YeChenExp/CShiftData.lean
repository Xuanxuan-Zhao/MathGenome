import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftData

noncomputable section

namespace YeChenExp

abbrev ShiftInterval :
    Specs.YeChenExp.CShiftData.ShiftInterval_type :=
  Specs.YeChenExp.CShiftData.ShiftInterval

abbrev ShiftParameters :
    Specs.YeChenExp.CShiftData.ShiftParameters_type :=
  Specs.YeChenExp.CShiftData.ShiftParameters

abbrev shiftEnergy :
    Specs.YeChenExp.CShiftData.shiftEnergy_type :=
  Specs.YeChenExp.CShiftData.shiftEnergy

abbrev shiftRadiusDrop :
    Specs.YeChenExp.CShiftData.shiftRadiusDrop_type :=
  Specs.YeChenExp.CShiftData.shiftRadiusDrop

abbrev shiftSigma :
    Specs.YeChenExp.CShiftData.shiftSigma_type :=
  Specs.YeChenExp.CShiftData.shiftSigma

abbrev shiftTheta :
    Specs.YeChenExp.CShiftData.shiftTheta_type :=
  Specs.YeChenExp.CShiftData.shiftTheta

abbrev shiftTau :
    Specs.YeChenExp.CShiftData.shiftTau_type :=
  Specs.YeChenExp.CShiftData.shiftTau

abbrev shiftLog :
    Specs.YeChenExp.CShiftData.shiftLog_type :=
  Specs.YeChenExp.CShiftData.shiftLog

abbrev shiftMax :
    Specs.YeChenExp.CShiftData.shiftMax_type :=
  Specs.YeChenExp.CShiftData.shiftMax

abbrev IsShiftComparison :
    Specs.YeChenExp.CShiftData.IsShiftComparison_type :=
  Specs.YeChenExp.CShiftData.IsShiftComparison

/-- The comparison regime with map and puzzle boundary chosen at each index. -/
abbrev IsShiftComparisonFamily :
    Specs.YeChenExp.CShiftData.IsShiftComparisonFamily_type :=
  Specs.YeChenExp.CShiftData.IsShiftComparisonFamily

abbrev ShiftProgression :
    Specs.YeChenExp.CShiftData.ShiftProgression_type :=
  Specs.YeChenExp.CShiftData.ShiftProgression

abbrev shiftLag :
    Specs.YeChenExp.CShiftData.shiftLag_type :=
  Specs.YeChenExp.CShiftData.shiftLag

abbrev shiftBlock :
    Specs.YeChenExp.CShiftData.shiftBlock_type :=
  Specs.YeChenExp.CShiftData.shiftBlock

abbrev shiftPiece :
    Specs.YeChenExp.CShiftData.shiftPiece_type :=
  Specs.YeChenExp.CShiftData.shiftPiece

abbrev shiftMark :
    Specs.YeChenExp.CShiftData.shiftMark_type :=
  Specs.YeChenExp.CShiftData.shiftMark

abbrev shiftHeight :
    Specs.YeChenExp.CShiftData.shiftHeight_type :=
  Specs.YeChenExp.CShiftData.shiftHeight

abbrev IsShiftProgression :
    Specs.YeChenExp.CShiftData.IsShiftProgression_type :=
  Specs.YeChenExp.CShiftData.IsShiftProgression

abbrev shiftPrefixEnergy :
    Specs.YeChenExp.CShiftData.shiftPrefixEnergy_type :=
  Specs.YeChenExp.CShiftData.shiftPrefixEnergy

abbrev shiftMiddle :
    Specs.YeChenExp.CShiftData.shiftMiddle_type :=
  Specs.YeChenExp.CShiftData.shiftMiddle

abbrev shiftMiddleFirst :
    Specs.YeChenExp.CShiftData.shiftMiddleFirst_type :=
  Specs.YeChenExp.CShiftData.shiftMiddleFirst

abbrev shiftMiddleLast :
    Specs.YeChenExp.CShiftData.shiftMiddleLast_type :=
  Specs.YeChenExp.CShiftData.shiftMiddleLast

abbrev shiftOffset :
    Specs.YeChenExp.CShiftData.shiftOffset_type :=
  Specs.YeChenExp.CShiftData.shiftOffset

abbrev shiftGreen :
    Specs.YeChenExp.CShiftData.shiftGreen_type :=
  Specs.YeChenExp.CShiftData.shiftGreen

abbrev shiftGreenAtZero :
    Specs.YeChenExp.CShiftData.shiftGreenAtZero_type :=
  Specs.YeChenExp.CShiftData.shiftGreenAtZero

abbrev shiftRadiusRatio :
    Specs.YeChenExp.CShiftData.shiftRadiusRatio_type :=
  Specs.YeChenExp.CShiftData.shiftRadiusRatio

abbrev shiftLogRadiusRatio :
    Specs.YeChenExp.CShiftData.shiftLogRadiusRatio_type :=
  Specs.YeChenExp.CShiftData.shiftLogRadiusRatio

abbrev ShiftCharts :
    Specs.YeChenExp.CShiftData.ShiftCharts_type :=
  Specs.YeChenExp.CShiftData.ShiftCharts

abbrev IsShiftChartFamily :
    Specs.YeChenExp.CShiftData.IsShiftChartFamily_type :=
  Specs.YeChenExp.CShiftData.IsShiftChartFamily

abbrev shiftAlpha :
    Specs.YeChenExp.CShiftData.shiftAlpha_type :=
  Specs.YeChenExp.CShiftData.shiftAlpha

abbrev shiftDirection :
    Specs.YeChenExp.CShiftData.shiftDirection_type :=
  Specs.YeChenExp.CShiftData.shiftDirection

abbrev shiftPoint :
    Specs.YeChenExp.CShiftData.shiftPoint_type :=
  Specs.YeChenExp.CShiftData.shiftPoint

abbrev shiftDiskPoint :
    Specs.YeChenExp.CShiftData.shiftDiskPoint_type :=
  Specs.YeChenExp.CShiftData.shiftDiskPoint

abbrev shiftPoissonKernel :
    Specs.YeChenExp.CShiftData.shiftPoissonKernel_type :=
  Specs.YeChenExp.CShiftData.shiftPoissonKernel

theorem shiftAlpha_eq : Specs.YeChenExp.CShiftData.shiftAlpha_eq_type := by
  intro c Γ S g χ i
  unfold Specs.YeChenExp.CShiftData.shiftDirection
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

theorem shiftGreen_terminal : Specs.YeChenExp.CShiftData.shiftGreen_terminal_type := by
  intro c Γ S g Q hQ
  have h : ¬ g.N - Q + 1 + Q ≤ g.N := by omega
  simp [Specs.YeChenExp.CShiftData.shiftGreen, h]

end YeChenExp
