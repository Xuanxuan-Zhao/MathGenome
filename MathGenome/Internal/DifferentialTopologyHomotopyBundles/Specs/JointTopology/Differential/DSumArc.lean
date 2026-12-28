import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularLevels
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Filter Topology ContDiff Metric
open scoped InnerProductSpace
namespace JointTopology.SumArc
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Embedded surface in the local tangent graph convention of paper.tex 3593.
The height function is extended constantly in normal directions. -/
def GraphAt (S : Set E) (p : E) (P : Submodule ℝ E) (h : E → E) : Prop :=
  Module.finrank ℝ P = 2 ∧ (∃ W ∈ 𝓝 (0 : E), ContDiffOn ℝ ∞ h W) ∧ h 0 = 0 ∧
  fderiv ℝ h 0 = 0 ∧ (∀ v, h (P.starProjection v) = h v) ∧
  ∀ᶠ v in 𝓝 (0 : E), h v ∈ Pᗮ ∧ (p + v ∈ S ↔ v - h v ∈ P)

def ClosedSurface (S : Set E) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ ∀ p ∈ S, ∃ P h, GraphAt S p P h

/-- An ambient change supported inside the given ball, producing a flat
disk at p with the chord to q normal to its plane. -/
def FlatEnd (S U : Set E) (p q : E) (D : E ≃ₜ E) : Prop :=
  ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧ (∀ x ∉ U, D x = x) ∧ D p = p ∧
  ∃ P : Submodule ℝ E, Module.finrank ℝ P = 2 ∧ q - p ∈ Pᗮ ∧
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball p r, (x ∈ D '' S ↔ x - p ∈ P)

/-- The entire arc can be taken straight, parametrized on [0,1]. -/
def joinType : Prop :=
  ∀ (S T U V : Set E), ClosedSurface S → ClosedSurface T →
    IsOpen U → IsOpen V → S ⊆ U → T ⊆ V → Disjoint U V →
    ∃ p ∈ S, ∃ q ∈ T, ∃ (D F : E ≃ₜ E) (γ : ℝ → E),
      FlatEnd S U p q D ∧ FlatEnd T V q p F ∧
      (∀ t, γ t = p + t • (q - p)) ∧ ContDiff ℝ ∞ γ ∧
      Function.Injective γ ∧ (∀ t, deriv γ t ≠ 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ D '' S ∪ F '' T
end
end JointTopology.SumArc

namespace JointTopology.SumArc
open SmoothManifolds ModelData RegularLevelData
universe u

/-- Pass from the shared smooth embedding convention to the tangent graphs
used by join, converting the standard coordinates to the Euclidean norm. -/
def closedSurface_rangeType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [Nonempty M] {a : ModelKind}
    (S : Manifold 2 a M) (T : Manifold 4 .euclidean (Euclidean 4))
    (f : M → Euclidean 4), IsClosedManifold S → HasStandardEuclideanChart T →
    IsSmoothEmbedding S T f →
    ClosedSurface (Set.range ((EuclideanSpace.equiv (Fin 4) ℝ).symm ∘ f))

end JointTopology.SumArc
