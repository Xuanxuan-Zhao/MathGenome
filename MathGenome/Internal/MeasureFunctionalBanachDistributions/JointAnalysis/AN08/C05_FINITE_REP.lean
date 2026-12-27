import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_DEF

namespace JointAnalysis.AN08.BM
universe u v w

/-- The Banach space Y is finitely representable in X if each nonzero
finite-dimensional subspace of Y has copies in X with arbitrarily small
excess Banach–Mazur distance above one (AN08-C05-FINITE-REP). -/
def FinitelyRepresentableIn (K : Type u) [RCLike K]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    (X : Type w) [NormedAddCommGroup X] [NormedSpace K X] : Prop :=
  ∀ (E : Submodule K Y), Nontrivial E → FiniteDimensional K E →
    ∀ η : ℝ, 0 < η → ∃ F : Submodule K X,
      Nontrivial F ∧ FiniteDimensional K F ∧ Module.finrank K E = Module.finrank K F ∧
        distance K E F ≤ 1 + η

end JointAnalysis.AN08.BM
