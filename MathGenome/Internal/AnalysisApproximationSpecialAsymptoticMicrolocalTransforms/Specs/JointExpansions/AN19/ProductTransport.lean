import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_06
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionOperations

open TopologicalSpace
open JointAnalysis.AN11.Expected (ProductLimit)
open P102.U4 (SmoothCoefficient SmoothChart distributionMultiplier restrictDistribution)
namespace JointExpansions.AN19.ProductTransport

def Compatible {n : ℕ} {U : Opens (E n)} (u v : DistributionSpace U) : Prop :=
  ∀ x ξ, (x,ξ) ∈ smoothWavefrontSet u → (x,-ξ) ∉ smoothWavefrontSet v

namespace Expected

def restriction : Prop :=
  ∀ {n : ℕ} {U V : Opens (E n)} (i : V ≤ U) (u v w : DistributionSpace U),
    ProductLimit u v w → ProductLimit (restrictDistribution i u)
      (restrictDistribution i v) (restrictDistribution i w)

def coefficient : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (u v w : DistributionSpace U),
    Compatible u v → ProductLimit u v w → ∀ a : SmoothCoefficient ℂ U,
      ProductLimit (distributionMultiplier a u) v (distributionMultiplier a w) ∧
      ProductLimit u (distributionMultiplier a v) (distributionMultiplier a w)

/-- Scalar pullback. The inverse Jacobian is included in testTransport. -/
def coordinates : Prop :=
  ∀ {n : ℕ} {U V : Opens (E n)} (F : SmoothChart U V) (u v w : DistributionSpace U),
    Compatible u v → ProductLimit u v w →
      ProductLimit (u.comp F.testTransport) (v.comp F.testTransport) (w.comp F.testTransport)

end Expected
end JointExpansions.AN19.ProductTransport
