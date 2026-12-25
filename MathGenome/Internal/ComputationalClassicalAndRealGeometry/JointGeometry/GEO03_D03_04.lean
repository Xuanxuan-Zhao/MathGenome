import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D03_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_ConfigurationSample
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CubeObstruction

namespace JointGeometry.RealRealizability

open RealRealizabilitySpec

def decideRealizability : DecisionType := decision

def encodeIncidenceInput : IncidenceInputType := @incidenceInput

theorem incidence_input_correct : IncidenceInputCorrect := by
  intro p l G
  constructor
  · intro k j
    by_cases h : k = j
    · subst k
      simp [incidenceInput, ProjectiveRealizationSpec.chartMatrix]
    · simp [incidenceInput, ProjectiveRealizationSpec.chartMatrix, h]
  · intro a
    simp [incidenceInput, RealizationSpec.IsOrientedRealization]

theorem exact_decision_and_witnesses : ExactDecisionAndWitnesses := by
  obtain ⟨C⟩ := JointGeometry.GEO02_C05_06_Compare.rationalContextExists
  let A := JointGeometry.GEO02_C05_06.algorithms C
  let B := JointGeometry.CAD.Verify.algebraicBackend C A
  let run := JointGeometry.CAD.QE.compute C A
  let exactBackend := JointGeometry.CAD.Verify.algebraicBackend_exact C A
  have computes := JointGeometry.CAD.QE.compute_correct C A
  refine ⟨B, run, ⟨exactBackend⟩, computes,
    ConfigurationSample.sampling_for B run exactBackend computes, ?_⟩
  intro p l G chart hchart s
  rw [ConfigurationSample.check_correct B exactBackend G s]
  constructor
  · rintro ⟨a, valid, realizesMatrix⟩
    exact ⟨a, valid, realizesMatrix,
      ConfigurationSample.sample_realizes G chart hchart a realizesMatrix⟩
  · rintro ⟨a, valid, realizesMatrix, _⟩
    exact ⟨a, valid, realizesMatrix⟩

theorem framed_cubic_example : FramedCubicExample :=
  ⟨CubeObstruction.real_realization, CubeObstruction.no_rational_realization,
    CubeObstruction.initial_data_rational, CubeObstruction.fixed_points_in_chart,
    CubeObstruction.forced_coordinate_unobtainable⟩

theorem exact_real_realizability : ExactRealRealizability :=
  ⟨exact_decision_and_witnesses, framed_cubic_example⟩

end JointGeometry.RealRealizability
