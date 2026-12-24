import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.CoverFill
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnThick

open Set

namespace YeChenII.EnPullthickSpec

open DiskSpec (S sphericalDist)
open RatdefsSpec (Rat ratIterate)
open CoverdefsSpec (IsUniformlyThick)

/-- The iterates may omit different triples, with one separation bound for
the whole pullback family. -/
def pullbackFamily {d : ℕ} (f : Rat d) (𝒱 : Set (Set S)) (σ : ℝ) : Set (Set S) :=
  {W | ∃ (V : Set S) (k : ℕ) (x : S),
    IsOpen V ∧ (V ∈ 𝒱 ∨ IsSimplyConnected V) ∧ ratIterate f k x ∈ V ∧
    W = connectedComponentIn ((ratIterate f k) ⁻¹' V) x ∧
    ∀ j ≤ k, ∃ a ∉ ratIterate f j '' W, ∃ b ∉ ratIterate f j '' W,
      ∃ c ∉ ratIterate f j '' W,
        σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a c ∧ σ ≤ sphericalDist b c}

/-- Uniform thickness of pullbacks for a fixed rational map. The endpoint
condition at `j = k` applies to the target component. -/
def en_pullthick_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (f : Rat d) (𝒱 : Set (Set S)),
    IsUniformlyThick 𝒱 → ∀ σ : ℝ, 0 < σ → IsUniformlyThick (pullbackFamily f 𝒱 σ)

end YeChenII.EnPullthickSpec
