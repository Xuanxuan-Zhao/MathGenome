import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies

namespace Specs.JointAnalysis.AN08.John

def contactIdentity : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K →
    IsJohnPosition K → HasContactDecomposition K

end Specs.JointAnalysis.AN08.John
