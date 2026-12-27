import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

namespace JointAnalysis.AN07.Schur.Spec

open Filter Topology
universe u

/-- Weak convergence of a sequence in ℓ¹ implies norm convergence to the same point. -/
def schur : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (x : ℕ → lp (fun _ : ℕ => 𝕜) 1)
    (l : lp (fun _ : ℕ => 𝕜) 1),
    Tendsto (fun n => toWeakSpace 𝕜 _ (x n)) atTop (𝓝 (toWeakSpace 𝕜 _ l)) →
      Tendsto x atTop (𝓝 l)

end JointAnalysis.AN07.Schur.Spec
