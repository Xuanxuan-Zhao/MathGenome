import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointTopology.Cancellation.StepCompare.LocalExtension
open Set Filter Topology
open scoped ContDiff

def extendType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K W : Set E} {V : E → E}, IsCompact K → IsOpen W → K ⊆ W →
    ContDiff ℝ ∞ V → (∀ x ∈ K, V x = 0) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Function.Injective (fderiv ℝ (fun y => y + t • V y) x)) →
    ∃ (e : E ≃ₜ E) (C : Set E), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      IsCompact C ∧ C ⊆ W ∧ (∀ x ∉ C, e x = x) ∧ (∀ x, V x = 0 → e x = x) ∧
      ∀ x ∈ K, ⇑e =ᶠ[𝓝 x] fun y => y + (1 : ℝ) • V y

end JointTopology.Cancellation.StepCompare.LocalExtension
