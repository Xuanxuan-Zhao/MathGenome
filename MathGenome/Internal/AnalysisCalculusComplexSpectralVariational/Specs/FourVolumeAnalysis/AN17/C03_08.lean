import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.Normed.Module.Basic

open scoped Pointwise Topology
universe u v

namespace FourVolumeAnalysis.AN17

/-- AN17-C03-08, sum rule with a neighborhood of a point in the first domain. -/
def Specs.qualified_sum_rule : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f g : X → WithTop ℝ),
    Proper f → IsConvex f → Proper g → IsConvex g →
    (∃ x₀ ∈ effectiveDomain f, ∃ U ∈ 𝓝 x₀, U ⊆ effectiveDomain g ∧ ContinuousOn g U) →
    ∀ x ∈ effectiveDomain f, x ∈ effectiveDomain g →
      subdifferential (fun z => f z + g z) x = subdifferential f x + subdifferential g x

/-- AN17-C03-08, affine chain rule. The adjoint acts by precomposition. -/
def Specs.qualified_affine_chain_rule : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (b : Y) (g : Y → WithTop ℝ),
    Proper g → IsConvex g →
    (∃ x₀ : X, ∃ U ∈ 𝓝 (A x₀ + b), U ⊆ effectiveDomain g ∧ ContinuousOn g U) →
    ∀ x : X, A x + b ∈ effectiveDomain g →
      subdifferential (fun z => g (A z + b)) x =
        (fun q : Y →L[ℝ] ℝ => q.comp A) '' subdifferential g (A x + b)

end FourVolumeAnalysis.AN17
