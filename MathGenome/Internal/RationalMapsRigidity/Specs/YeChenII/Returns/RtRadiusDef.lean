import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs

noncomputable section

namespace YeChenII.RtRadiusDefSpec

open DiskSpec (S disk finiteChart sphereFinite sphereInfty UnivalentOn)
open DegreeDefsSpec (criticalSet)
open RatdefsSpec (Rat ratIterate)

abbrev iterateUnivalenceRadii_type := {d : ℕ} → Rat d → ℕ → ℂ → Set ℝ

/-- The positive radii of centered open disks on which the iterate is finite-valued
and holomorphically injective in the given affine coordinate. -/
def iterateUnivalenceRadii : iterateUnivalenceRadii_type := fun f h z =>
  let F : ℂ → S := ratIterate f h ∘ sphereFinite
  {r | 0 < r ∧ Set.MapsTo F (disk z r) finiteChart.source ∧
    UnivalentOn (disk z r) (finiteChart ∘ F)}

abbrev iterateUnivalenceRadius_type :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ), 2 ≤ d →
    sphereInfty ∈ criticalSet Set.univ f.val → 1 ≤ h → ℂ → ℝ

/-- The affine univalence radius of a positive iterate, with zero assigned at
poles and critical points of the iterate. The map is given in coordinates in
which infinity is critical for the original map. -/
def iterateUnivalenceRadius : iterateUnivalenceRadius_type := by
  classical
  exact fun f h _ _ _ z =>
    if ratIterate f h (sphereFinite z) = sphereInfty ∨
        sphereFinite z ∈ criticalSet Set.univ (ratIterate f h) then
      0
    else
      sSup (iterateUnivalenceRadii f h z)

end YeChenII.RtRadiusDefSpec
