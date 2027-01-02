import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_1
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

open Set IndexGeometry.TOP08.Geometry
namespace IndexGeometry.TOP08.ComplementSpec

def HighCodimension (M : Space) (S : Set M) : Prop :=
  ∃ (r : ℕ) (s : Fin r → PositionSpec.Stratum M), S = ⋃ i, range (s i).incl ∧
    ∀ i, (s i).domain.dim + 3 ≤ M.dim

def Conclusion {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  PathConnectedSpace A ∧ ∀ a : A, Function.Bijective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A,X)) a)

/-- Polar coordinates on a closed tubular disk minus the core.
B is the unit sphere bundle, U the open disk, D the closed disk.
Only the topological data of these coordinates are used. -/
structure Polar {X : Type} [TopologicalSpace X] (S U : Set X) where
  D : Set X
  closed : IsClosed D
  opened : IsOpen U
  core : S ⊆ U
  inside : U ⊆ D
  B : Type
  [top : TopologicalSpace B]
  coord : (D \ S : Set X) ≃ₜ B × Ioc (0 : ℝ) 1
  rim : ∀ x, x.val ∉ U ↔ (coord x).2.val = 1

def complementPiOne : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (S : Set M), HighCodimension M S →
    IsClosed S → S ⊆ M.model.interior M →
    Conclusion Sᶜ ∧ (IsCompact S → ∀ U : Set M, Polar S U → Conclusion Uᶜ)

end IndexGeometry.TOP08.ComplementSpec
