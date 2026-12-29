import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Set

namespace Specs.FourVolumes.EQ02

/-- Each path can be extended arbitrarily outside its domain. Only a tail on
each compact piece is constrained. The same limit works on all pieces. -/
def diagonalCurves : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℕ → Set ℝ) (_ : Monotone K) (_ : ∀ m, IsCompact (K m))
    (u : ℕ → ℝ → E),
    (∀ m, ∃ (N : ℕ) (R : ℝ),
      (∀ n ≥ N, ∀ t ∈ K m, ‖u n t‖ ≤ R) ∧
      Equicontinuous (fun n : Ici N => fun t : K m => u n t)) →
    ∃ (φ : ℕ → ℕ) (v : ℝ → E), StrictMono φ ∧
      ∀ m, ContinuousOn v (K m) ∧ TendstoUniformlyOn (u ∘ φ) v atTop (K m)

end Specs.FourVolumes.EQ02
