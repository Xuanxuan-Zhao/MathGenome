import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Thickness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace YeChenII.EnPowerSpec

open Set MeasureTheory DiskSpec CoverdefsSpec

/-- A uniformly thick family admits a common small-scale Frostman bound on its
complements, in the spherical length normalization of the paper. -/
def uniformlyThick_complementFrostman_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ r₀ α C : ℝ, 0 < r₀ ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ U ∈ 𝒰, ∀ a ∈ Uᶜ, ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ μ : Measure S, IsProbabilityMeasure μ ∧
          μ ((Uᶜ ∩ closure (sphericalDisk a r))ᶜ) = 0 ∧
          ∀ (z : S) (t : ℝ), 0 < t →
            μ (sphericalDisk z t) ≤ ENNReal.ofReal (C * (t / r) ^ α)

end YeChenII.EnPowerSpec
