import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C04.ConstantRank

open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank

namespace Specs.FourVolumeAnalysis.AN02

/-- AN02-C03-03 for positive integer regularity. -/
def constant_rank_finite : Prop :=
  ∀ {n m : ℕ} (r : ℕ) (U : Set (E n)) (f : E n → E m) (a : E n) (k : ℕ),
    1 ≤ r → IsOpen U → ContDiffOn ℝ r f U → a ∈ U → NeighborhoodRank f a k →
    k ≤ min n m ∧ RankNormalForm r U f a k

/-- AN02-C03-03 for smooth maps, with a single pair of smooth charts. -/
def constant_rank_smooth : Prop :=
  ∀ {n m : ℕ} (U : Set (E n)) (f : E n → E m) (a : E n) (k : ℕ),
    IsOpen U → ContDiffOn ℝ ∞ f U → a ∈ U → NeighborhoodRank f a k →
    k ≤ min n m ∧ RankNormalForm ∞ U f a k

end Specs.FourVolumeAnalysis.AN02
