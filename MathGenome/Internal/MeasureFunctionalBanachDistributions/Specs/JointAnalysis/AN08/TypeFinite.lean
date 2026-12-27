import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_FINITE_REP

namespace Specs.JointAnalysis.AN08.Rademacher
open scoped ENNReal
universe u v

def typeFiniteType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    JointAnalysis.AN08.BM.Spec.finitelyRepresentableInValue ℝ Y X →
    ∀ {p T : ℝ}, hasType X p T → hasType Y p T

def cotypeFiniteType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    JointAnalysis.AN08.BM.Spec.finitelyRepresentableInValue ℝ Y X →
    ∀ {q : ℝ≥0∞} {C : ℝ}, hasCotype X q C → hasCotype Y q C

end Specs.JointAnalysis.AN08.Rademacher
