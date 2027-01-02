import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WhitneyDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

open IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.Whitney
open IndexGeometry.TOP08.IntersectionSpec JointTopology.Homotopy.HCover.Spec Set
open scoped Manifold ContDiff
namespace Specs.IndexGeometry.TOP08.MiddleStrips

def sourceStrip : Prop :=
  ∀ (P M : Space), ClosedSpace P → 3 ≤ P.dim → M.dim = P.dim + P.dim →
  ∀ (b : M) (f : C(P,Total b)), range f ⊆ interiorLift b →
  Immersion P M (baseMap f) →
  ∀ γ : ℝ → P, ContMDiffOn 𝓘(ℝ,ℝ) P.model ∞ γ (Ioo (-2) 2) →
  InjOn γ (Icc (-1) 1) →
  (∀ t ∈ Icc (-1:ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) P.model γ t)) →
  ∀ N : Set P, IsOpen N → γ '' Icc (-1) 1 ⊆ N → InjOn (baseMap f) N →
  ∃ (A : Sheet M (P.dim - 1)) (φ : Strip (P.dim - 1) → P),
    Patch P φ A.U ∧ (∀ t ∈ Icc (-1:ℝ) 1, φ (t,0) = γ t) ∧
    EqOn A.f (baseMap f ∘ φ) A.U ∧ IsOpen (φ '' A.U) ∧ closure (φ '' A.U) ⊆ N

end Specs.IndexGeometry.TOP08.MiddleStrips
