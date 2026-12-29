import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UnitInterval

open Filter Topology
open scoped unitInterval

namespace FourVolumes.EQ01.Specs

universe u v

/-- EQ01-C05-10. Passage to the limit is included for the extracted
subsequence. Its topology need not be the norm topology. -/
def methodOfContinuity : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (F : I × X → Y) (D : I × X → X →L[𝕜] Y),
    Continuous F → Continuous D →
    (∀ t x, HasFDerivAt (fun y => F (t, y)) (D (t, x)) x) →
    (∃ x, F (0, x) = 0) →
    (∀ t : I, t < 1 → ∀ x, F (t, x) = 0 →
      ∃ e : X ≃L[𝕜] Y, D (t, x) = e.toContinuousLinearMap) →
    (∀ (a : ℕ → I) (z : ℕ → X) (t : I), Tendsto a atTop (𝓝 t) →
      (∀ n, F (a n, z n) = 0) →
      ∃ (φ : ℕ → ℕ) (x : X) (τ : TopologicalSpace X),
        StrictMono φ ∧ Tendsto (z ∘ φ) atTop (@nhds X τ x) ∧ F (t, x) = 0) →
    ∀ t : I, ∃ x, F (t, x) = 0

end FourVolumes.EQ01.Specs
