import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_01
import MathGenome.Internal.MultivariableAnalysis.D04.C04.ConstantRank

open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank

namespace FourVolumeAnalysis.AN02

theorem constant_rank_finite {n m : ℕ} (r : ℕ) (U : Set (E n))
    (f : E n → E m) (a : E n) (k : ℕ) (hr : 1 ≤ r) (hU : IsOpen U)
    (hf : ContDiffOn ℝ r f U) (ha : a ∈ U) (hk : NeighborhoodRank f a k) :
    k ≤ min n m ∧ RankNormalForm r U f a k :=
  (D04.constant_rank_finite r U f a k hr hU
    ((finite_iff_crOn r U f hU).mp hf) ha hk).2

theorem constant_rank_smooth {n m : ℕ} (U : Set (E n))
    (f : E n → E m) (a : E n) (k : ℕ) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (ha : a ∈ U) (hk : NeighborhoodRank f a k) :
    k ≤ min n m ∧ RankNormalForm ∞ U f a k :=
  (D04.constant_rank_smooth U f a k hU
    ((smooth_iff_all U f hU).mp hf) ha hk).2

end FourVolumeAnalysis.AN02
