import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.DistributionSupport

namespace JointAnalysis.AN11.Expected
open TopologicalSpace P102.U4
universe u

def distributionGluing : Prop :=
  ∀ (d : ℕ) (ι : Type u) (U : Opens (Space d)) (V : ι → Opens (Space d))
    (h : ∀ i, V i ≤ U), (⨆ i, V i) = U →
    ∀ v : ∀ i, DistributionSpace ℂ (V i),
      (∀ i j, restrictDistribution (inf_le_left : V i ⊓ V j ≤ V i) (v i) =
        restrictDistribution inf_le_right (v j)) →
      ∃! w : DistributionSpace ℂ U, ∀ i, restrictDistribution (h i) w = v i

def distributionLocality : Prop :=
  ∀ (d : ℕ) (ι : Type u) (U : Opens (Space d)) (V : ι → Opens (Space d))
    (h : ∀ i, V i ≤ U), (⨆ i, V i) = U →
    ∀ w z : DistributionSpace ℂ U,
      w = z ↔ ∀ i, restrictDistribution (h i) w = restrictDistribution (h i) z

def supportRestriction : Prop :=
  ∀ (d : ℕ) (V U : Opens (Space d)) (h : V ≤ U) (w : DistributionSpace ℂ U),
    relativeSupport (restrictDistribution h w) = (V : Set (Space d)) ∩ relativeSupport w

end JointAnalysis.AN11.Expected
