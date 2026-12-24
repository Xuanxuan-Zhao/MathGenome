import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ratdefs

noncomputable section

namespace YeChenII

/-- The positive radii for which the iterate is finite and univalent on the
open affine disk centered at `z`. -/
def iterateUnivalenceRadii {d : ℕ} (f : Rat d) (h : ℕ) (z : ℂ) : Set ℝ :=
  let F : ℂ → S := ratIterate f h ∘ sphereFinite
  {r | 0 < r ∧ Set.MapsTo F (disk z r) finiteChart.source ∧
    UnivalentOn (disk z r) (finiteChart ∘ F)}

/-- The real supremum of the admissible radii, set to zero at poles and
critical points of the iterate. Use the affine coordinate with critical
infinity for the original map. -/
def iterateUnivalenceRadius {d : ℕ} (f : Rat d) (h : ℕ) (_hd : 2 ≤ d)
    (_hinfty : sphereInfty ∈ criticalSet Set.univ f.val) (_hh : 1 ≤ h) (z : ℂ) : ℝ := by
  classical
  exact if ratIterate f h (sphereFinite z) = sphereInfty ∨
      sphereFinite z ∈ criticalSet Set.univ (ratIterate f h) then
    0
  else
    sSup (iterateUnivalenceRadii f h z)

end YeChenII
