import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_DEF

namespace JointAnalysis.AN08.BM.Spec
universe u v w

def finitelyRepresentableInType := ∀ (K : Type u) [RCLike K]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    (X : Type w) [NormedAddCommGroup X] [NormedSpace K X], Prop

/-- AN08-C05-FINITE-REP, Definition 5.10. -/
def finitelyRepresentableInValue (K : Type u) [RCLike K]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    (X : Type w) [NormedAddCommGroup X] [NormedSpace K X] : Prop :=
  ∀ (E : Submodule K Y), Nontrivial E → FiniteDimensional K E →
    ∀ η : ℝ, 0 < η → ∃ F : Submodule K X,
      Nontrivial F ∧ FiniteDimensional K F ∧ Module.finrank K E = Module.finrank K F ∧
        distanceValue K E F ≤ 1 + η

end JointAnalysis.AN08.BM.Spec
