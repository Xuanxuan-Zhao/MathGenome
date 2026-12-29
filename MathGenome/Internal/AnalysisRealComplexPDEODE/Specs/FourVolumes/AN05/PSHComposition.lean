import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import Mathlib.Analysis.Convex.Function

open scoped Topology
namespace FourVolumes.AN05.Expected

/-- Local boundedness makes all the inputs real-valued on D.
The monotonicity test changes just one coordinate at a time. -/
def pshConvexComposition : Prop :=
  ∀ {n m : ℕ} {D : Set (Cn n)} (u : Cn n → Fin m → ℝ) (F : (Fin m → ℝ) → ℝ),
    IsOpen D →
    (∀ i, IsPlurisubharmonicOn D (fun z => (u z i : EReal))) →
    (∀ z ∈ D, ∃ B : ℝ, ∀ᶠ w in 𝓝[D] z, ‖u w‖ ≤ B) →
    ConvexOn ℝ Set.univ F →
    (∀ (i : Fin m) (x y : Fin m → ℝ), x i ≤ y i →
      (∀ j, j ≠ i → x j = y j) → F x ≤ F y) →
    IsPlurisubharmonicOn D (fun z => (F (u z) : EReal))

end FourVolumes.AN05.Expected
