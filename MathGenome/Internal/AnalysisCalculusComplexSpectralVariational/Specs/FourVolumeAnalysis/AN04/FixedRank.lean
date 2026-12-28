import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch17.CanonicalLowerCircles

open D12Complex D12Complex.ExponentCountingRank D12Complex.CanonicalLowerCircles

namespace Specs.FourVolumeAnalysis.AN04

/-- AN04-C06-03, fixed rank, including convergence at a critical exponent. -/
def fixedRankProductType : Prop :=
  ∀ {ι : Type} (a : ι → ℂ) (q : ℕ), LocallyFiniteDivisor a → (∀ i, a i ≠ 0) →
    Summable (fun i => ‖a i‖ ^ (-((q : ℝ) + 1))) →
    HasProdLocallyUniformlyOn
      (fun i z => Specs.D12Complex.Ch16.CanonicalFactors.factor_value q (z / a i))
      (canonicalProduct q a) Set.univ ∧
    HolomorphicOn Set.univ (canonicalProduct q a) ∧
    ∀ z : ℂ, analyticOrderAt (canonicalProduct q a) z = (Nat.card {i // a i = z} : ℕ∞)

end Specs.FourVolumeAnalysis.AN04
