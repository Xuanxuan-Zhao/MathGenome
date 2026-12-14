import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

namespace LocalUniformity.InvSize

universe u

noncomputable def power_conditional : InvSizeSpec.powerType :=
  @InvSizeSpec.power

noncomputable def Q_conditional : InvSizeSpec.qType :=
  @InvSizeSpec.Q

noncomputable def AdmissibleInput_conditional : InvSizeSpec.admissibleInputType :=
  @InvSizeSpec.AdmissibleInput

noncomputable def inverseParameter_conditional : InvSizeSpec.inverseParameterType :=
  @InvSizeSpec.inverseParameter

noncomputable def LongEnough_conditional : InvSizeSpec.longEnoughType :=
  @InvSizeSpec.LongEnough

noncomputable def ControlledCount_conditional : InvSizeSpec.controlledCountType :=
  @InvSizeSpec.ControlledCount

noncomputable def ControlledSize_conditional : InvSizeSpec.controlledSizeType :=
  @InvSizeSpec.ControlledSize

noncomputable def precision_conditional : InvSizeSpec.precisionType :=
  @InvSizeSpec.precision

noncomputable def LargeMean_conditional : InvSizeSpec.largeMeanType :=
  @InvSizeSpec.LargeMean

noncomputable def Dense_conditional : InvSizeSpec.denseType :=
  @InvSizeSpec.Dense

noncomputable def ControlledLipschitz_conditional : InvSizeSpec.controlledLipschitzType.{u} :=
  @InvSizeSpec.ControlledLipschitz.{u}

noncomputable def UniformlyControlled_conditional : InvSizeSpec.uniformlyControlledType :=
  @InvSizeSpec.UniformlyControlled

noncomputable def UniformlyControlledAtScale_conditional : InvSizeSpec.uniformlyControlledAtScaleType :=
  @InvSizeSpec.UniformlyControlledAtScale

def rationalHeight_conditional : InvSizeSpec.rationalHeightType :=
  @InvSizeSpec.rationalHeight

noncomputable def ControlledSubspace_conditional : InvSizeSpec.controlledSubspaceType :=
  @InvSizeSpec.ControlledSubspace

noncomputable def Rj_conditional : InvSizeSpec.rjType :=
  @InvSizeSpec.Rj

noncomputable def IsQuotientCoordinateMap_conditional : InvSizeSpec.isQuotientCoordinateMapType :=
  @InvSizeSpec.IsQuotientCoordinateMap

noncomputable def RjInQuotient_conditional : InvSizeSpec.rjInQuotientType :=
  @InvSizeSpec.RjInQuotient

theorem boundsMonotone_conditional : InvSizeSpec.boundsMonotoneStatement := by
  intro A C D hA hCD
  have hpower : InvSizeSpec.power A C ≤ InvSizeSpec.power A D :=
    pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) hCD
  exact ⟨hpower, Real.exp_le_exp.mpr hpower⟩

theorem scaleExceedsBound_conditional : InvSizeSpec.scaleExceedsBoundStatement := by
  intro A C D N hA hCD hN
  have hbase : (1 : ℝ) < A := lt_of_lt_of_le (by norm_num) hA
  have hpower : InvSizeSpec.power A C < InvSizeSpec.power A D :=
    pow_lt_pow_right₀ hbase hCD
  have hpositive : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
  exact (Real.lt_log_iff_exp_lt hpositive).mp (hpower.trans_le hN.2)

end LocalUniformity.InvSize

universe v8_closure_b6d19981eaab4756_u0
noncomputable def _root_.«LocalUniformity».«InvSize».«AdmissibleInput» : _root_.«LocalUniformity».«InvSizeSpec».«admissibleInputType» :=
  @_root_.«LocalUniformity».«InvSize».«AdmissibleInput_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«ControlledCount» : _root_.«LocalUniformity».«InvSizeSpec».«controlledCountType» :=
  @_root_.«LocalUniformity».«InvSize».«ControlledCount_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«ControlledLipschitz» : _root_.«LocalUniformity».«InvSizeSpec».«controlledLipschitzType».{v8_closure_b6d19981eaab4756_u0} :=
  @_root_.«LocalUniformity».«InvSize».«ControlledLipschitz_conditional».{v8_closure_b6d19981eaab4756_u0}
noncomputable def _root_.«LocalUniformity».«InvSize».«ControlledSize» : _root_.«LocalUniformity».«InvSizeSpec».«controlledSizeType» :=
  @_root_.«LocalUniformity».«InvSize».«ControlledSize_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«ControlledSubspace» : _root_.«LocalUniformity».«InvSizeSpec».«controlledSubspaceType» :=
  @_root_.«LocalUniformity».«InvSize».«ControlledSubspace_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«Dense» : _root_.«LocalUniformity».«InvSizeSpec».«denseType» :=
  @_root_.«LocalUniformity».«InvSize».«Dense_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«IsQuotientCoordinateMap» : _root_.«LocalUniformity».«InvSizeSpec».«isQuotientCoordinateMapType» :=
  @_root_.«LocalUniformity».«InvSize».«IsQuotientCoordinateMap_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«LargeMean» : _root_.«LocalUniformity».«InvSizeSpec».«largeMeanType» :=
  @_root_.«LocalUniformity».«InvSize».«LargeMean_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«LongEnough» : _root_.«LocalUniformity».«InvSizeSpec».«longEnoughType» :=
  @_root_.«LocalUniformity».«InvSize».«LongEnough_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«Q» : _root_.«LocalUniformity».«InvSizeSpec».«qType» :=
  @_root_.«LocalUniformity».«InvSize».«Q_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«Rj» : _root_.«LocalUniformity».«InvSizeSpec».«rjType» :=
  @_root_.«LocalUniformity».«InvSize».«Rj_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«RjInQuotient» : _root_.«LocalUniformity».«InvSizeSpec».«rjInQuotientType» :=
  @_root_.«LocalUniformity».«InvSize».«RjInQuotient_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«UniformlyControlled» : _root_.«LocalUniformity».«InvSizeSpec».«uniformlyControlledType» :=
  @_root_.«LocalUniformity».«InvSize».«UniformlyControlled_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«UniformlyControlledAtScale» : _root_.«LocalUniformity».«InvSizeSpec».«uniformlyControlledAtScaleType» :=
  @_root_.«LocalUniformity».«InvSize».«UniformlyControlledAtScale_conditional»
theorem _root_.«LocalUniformity».«InvSize».«boundsMonotone» : _root_.«LocalUniformity».«InvSizeSpec».«boundsMonotoneStatement» :=
  @_root_.«LocalUniformity».«InvSize».«boundsMonotone_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«inverseParameter» : _root_.«LocalUniformity».«InvSizeSpec».«inverseParameterType» :=
  @_root_.«LocalUniformity».«InvSize».«inverseParameter_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«power» : _root_.«LocalUniformity».«InvSizeSpec».«powerType» :=
  @_root_.«LocalUniformity».«InvSize».«power_conditional»
noncomputable def _root_.«LocalUniformity».«InvSize».«precision» : _root_.«LocalUniformity».«InvSizeSpec».«precisionType» :=
  @_root_.«LocalUniformity».«InvSize».«precision_conditional»
def _root_.«LocalUniformity».«InvSize».«rationalHeight» : _root_.«LocalUniformity».«InvSizeSpec».«rationalHeightType» :=
  @_root_.«LocalUniformity».«InvSize».«rationalHeight_conditional»
theorem _root_.«LocalUniformity».«InvSize».«scaleExceedsBound» : _root_.«LocalUniformity».«InvSizeSpec».«scaleExceedsBoundStatement» :=
  @_root_.«LocalUniformity».«InvSize».«scaleExceedsBound_conditional»
