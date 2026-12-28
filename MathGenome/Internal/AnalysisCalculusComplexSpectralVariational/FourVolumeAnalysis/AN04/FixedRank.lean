import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FixedRank
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.HadamardFixedRank

open D12Complex D12Complex.ExponentCountingRank D12Complex.CanonicalLowerCircles
open D12Complex.CanonicalFactors

namespace FourVolumeAnalysis.AN04

/-- The fixed-rank canonical product realizes the repeated divisor.
The convergence lemmas use the disk majorant outside the finite inner disk.
The order lemma splits off the finite fiber and proves the complement nonvanishing. -/
theorem fixedRankProduct {ι : Type} (a : ι → ℂ) (q : ℕ)
    (hloc : LocallyFiniteDivisor a) (hne : ∀ i, a i ≠ 0)
    (hs : Summable (fun i => ‖a i‖ ^ (-((q : ℝ) + 1)))) :
    HasProdLocallyUniformlyOn (fun i z => factor q (z / a i))
      (canonicalProduct q a) Set.univ ∧
    HolomorphicOn Set.univ (canonicalProduct q a) ∧
    ∀ z : ℂ, analyticOrderAt (canonicalProduct q a) z = (Nat.card {i // a i = z} : ℕ∞) :=
  ⟨hasProdLocallyUniformlyOn_of_summable a q hloc hs,
    product_entire_of_summable a q hloc hs,
    HadamardFixedRank.product_order a q hloc hne hs⟩

end FourVolumeAnalysis.AN04
