import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_FINITE_REP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_LOCAL_REFLEXIVITY

namespace JointAnalysis.AN08.BM.Spec
universe u v w z

def representabilityTransType : Prop :=
  ∀ {K : Type u} [RCLike K]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace K Z],
    finitelyRepresentableInValue K X Y → finitelyRepresentableInValue K Y Z →
      finitelyRepresentableInValue K X Z

def bidualRepType : Prop :=
  ∀ (K : Type u) [RCLike K]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X],
    finitelyRepresentableInValue K X ((X →L[K] K) →L[K] K) ∧
    finitelyRepresentableInValue K ((X →L[K] K) →L[K] K) X

end JointAnalysis.AN08.BM.Spec
