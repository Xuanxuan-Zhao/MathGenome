import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.WithTop

namespace FourVolumeAnalysis.AN17.Specs

universe u v

/-- The adjoint sends q to q.comp A. The supremum is attained under the
ambient norm continuity qualification. -/
def fenchelMaxBanach : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (f : X → WithTop ℝ) (g : Y → WithTop ℝ),
    Proper f → IsConvex f → Proper g → IsConvex g →
    (∃ x₀ ∈ effectiveDomain f, A x₀ ∈ effectiveDomain g ∧ ContinuousAt g (A x₀)) →
    ∀ p : ℝ, (⨅ x, toEReal (f x + g (A x))) = (p : EReal) →
    (∃ q : Y →L[ℝ] ℝ, -conjugate f (-(q.comp A)) - conjugate g q = (p : EReal)) ∧
    (⨆ q : Y →L[ℝ] ℝ, -conjugate f (-(q.comp A)) - conjugate g q) = (p : EReal)

/-- Each intrinsic interior is taken in the affine span of its own domain. -/
def fenchelMaxFinite : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →L[ℝ] Y) (f : X → WithTop ℝ) (g : Y → WithTop ℝ),
    Proper f → IsConvex f → Proper g → IsConvex g →
    (A '' intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty →
    ∀ p : ℝ, (⨅ x, toEReal (f x + g (A x))) = (p : EReal) →
    (∃ q : Y →L[ℝ] ℝ, -conjugate f (-(q.comp A)) - conjugate g q = (p : EReal)) ∧
    (⨆ q : Y →L[ℝ] ℝ, -conjugate f (-(q.comp A)) - conjugate g q) = (p : EReal)

end FourVolumeAnalysis.AN17.Specs
