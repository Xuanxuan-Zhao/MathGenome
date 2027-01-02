import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth

noncomputable section
open scoped Manifold ContDiff Topology
open Set IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry

namespace IndexGeometry.TOP08.PositionSpec

/-- Graph control throughout the homotopy, stationary on C. -/
def Deformation (P M : Space) (f : P → M) (C : Set P) (O : Set (P × M))
    (H : unitInterval × P → M) : Prop :=
  Continuous H ∧ (∀ x, H (0,x) = f x) ∧
  (∀ t x, x ∈ C → H (t,x) = f x) ∧ ∀ t x, (x,H (t,x)) ∈ O

def smoothing : Prop :=
  ∀ (P M : Space) [CompactSpace P] (f : P → M) (C : Set P) (O : Set (P × M)),
    Continuous f → IsClosed C →
    (∃ D : Set P, IsOpen D ∧ C ⊆ D ∧ ContMDiffOn P.model M.model ∞ f D) →
    IsOpen O → (∀ x, (x,f x) ∈ O) →
    ∃ H, Deformation P M f C O H ∧ Smooth P M (fun x => H (1,x))

/-- A submanifold with boundary contributes two tests, parametrized by
its open interior and its intrinsic boundary. Only their union must be closed. -/
structure Stratum (M : Space) where
  domain : Space
  closedFace : domain.model.boundary domain = ∅
  incl : domain → M
  embedded : Embedding domain M incl

def transverse (P M : Space) (f : P → M) (s : Stratum M) (x : P) : Prop :=
  ∀ y : s.domain, f x = s.incl y →
    LinearMap.range (mfderiv P.model M.model f x).toLinearMap ⊔
    LinearMap.range (mfderiv s.domain.model M.model s.incl y).toLinearMap = ⊤

def simultaneous : Prop :=
  ∀ (P M : Space) [CompactSpace P] (r : ℕ) (s : Fin r → Stratum M)
    (S : Set M), S = ⋃ i, range (s i).incl → IsClosed S → S ⊆ M.model.interior M →
    ∀ (f : P → M) (C U : Set P) (O : Set (P × M)),
    Smooth P M f → IsClosed C → P.model.boundary P ⊆ C → Disjoint C (f ⁻¹' S) →
    IsOpen U → f ⁻¹' S ⊆ U → IsOpen O → (∀ x, (x,f x) ∈ O) →
    ∃ H K, Deformation P M f C O H ∧ IsCompact K ∧
      K ⊆ (U \ C) ∩ f ⁻¹' M.model.interior M ∧
      (∀ t x, x ∉ K → H (t,x) = f x) ∧ (∀ t x, x ∈ K → H (t,x) ∈ M.model.interior M) ∧
      (∀ t, Smooth P M (fun x => H (t,x))) ∧
      ∀ i x, transverse P M (fun y => H (1,y)) (s i) x

end IndexGeometry.TOP08.PositionSpec
