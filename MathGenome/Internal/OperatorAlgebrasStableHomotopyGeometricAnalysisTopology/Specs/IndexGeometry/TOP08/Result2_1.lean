import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativePosition
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy

open scoped Manifold ContDiff
open Set IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
namespace IndexGeometry.TOP08.AvoidanceSpec
open PositionSpec

/-- Use one test for a boundaryless submanifold, or its interior and
boundary as two tests. Only the union is required to be closed. -/
def LowDimensional (P M : Space) (S : Set M) : Prop :=
  ∃ (r : ℕ) (s : Fin r → Stratum M), S = ⋃ i, range (s i).incl ∧
    ∀ i, P.dim + (s i).domain.dim < M.dim

/-- The fixed set can be any closed subset containing the boundary,
in particular the entire given closed collar for smooth input. -/
def smoothAvoidance : Prop :=
  ∀ (P M : Space) [CompactSpace P] (S : Set M), LowDimensional P M S →
    IsClosed S → S ⊆ M.model.interior M →
    ∀ (f : P → M) (C : Set P) (V : Set M), Smooth P M f →
    IsClosed C → P.model.boundary P ⊆ C → Disjoint C (f ⁻¹' S) →
    IsOpen V → range f ⊆ V →
    ∃ H, Deformation P M f C (Prod.snd ⁻¹' V) H ∧
      (∀ t, Smooth P M (fun x => H (t,x))) ∧ ∀ x, H (1,x) ∉ S

/-- Take C inside the smooth part of the prescribed collar. -/
def continuousAvoidance : Prop :=
  ∀ (P M : Space) [CompactSpace P] (S : Set M), LowDimensional P M S →
    IsClosed S → S ⊆ M.model.interior M →
    ∀ (f : P → M) (C : Set P) (V : Set M), Continuous f →
    IsClosed C → P.model.boundary P ⊆ C → Disjoint C (f ⁻¹' S) →
    (∃ D : Set P, IsOpen D ∧ C ⊆ D ∧ ContMDiffOn P.model M.model ∞ f D) →
    IsOpen V → range f ⊆ V →
    ∃ H, Deformation P M f C (Prod.snd ⁻¹' V) H ∧
      Smooth P M (fun x => H (1,x)) ∧ ∀ x, H (1,x) ∉ S

/-- Apply with V the open complement. The square is a path homotopy
relative to both endpoints, suitable for insertion along a collar. -/
def boundaryPath : Prop :=
  ∀ (M : Space) (V : Set M), IsOpen V → ∀ f : unitInterval → M,
    Continuous f → range f ⊆ V →
    ∃ H : unitInterval × unitInterval → M, Continuous H ∧
      (∀ x, H (0,x) = f x) ∧ (∀ t, H (t,0) = f 0 ∧ H (t,1) = f 1) ∧
      (∀ t x, H (t,x) ∈ V) ∧
      SmoothManifolds.IsSmoothMap SmoothManifolds.TransverseHomotopy.intervalManifold
        M.presentation (fun x => H (1,x))
end IndexGeometry.TOP08.AvoidanceSpec
