import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators

noncomputable section
namespace IndexGeometry.GEO12.Support

abbrev smoothSections := @SmoothBundle.sections
abbrev differentialOperator := @DifferentialOperator
abbrev principalMatrix := @DifferentialOperator.symbolMatrix
abbrev principalSymbol := @DifferentialOperator.symbol
abbrev elliptic := @DifferentialOperator.Elliptic
abbrev formalAdjoint := @FormalAdjoint
abbrev firstOrderComplex := @FirstOrderComplex
abbrev symbolExact := @FirstOrderComplex.ExactAt
abbrev ellipticComplex := @FirstOrderComplex.Elliptic
abbrev complexAdjoints := @FirstOrderComplex.Adjoints
abbrev complexLaplacian := @FirstOrderComplex.laplacian
abbrev parityOperator := @FirstOrderComplex.parityOperator
abbrev paritySpace := @FirstOrderComplex.paritySpace
abbrev harmonic := @FirstOrderComplex.harmonic
abbrev cohomology := @FirstOrderComplex.Cohomology

end IndexGeometry.GEO12.Support

namespace IndexGeometry.GEO12.FirstOrderComplex
open Operators
variable {M : Manifold} {K : Type} [RCLike K] {n : ℕ} (C : FirstOrderComplex M K n)

/-- All of the incoming image survives restriction to the space of cycles. -/
theorem boundaries_map_subtype (j : Fin n) :
    (C.boundaries j).map (C.cycles j).subtype = LinearMap.range (block C.d (prev j) j) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · rintro ⟨v, rfl⟩
    have h : block C.d (prev j) j v ∈ C.cycles j :=
      LinearMap.mem_ker.mpr (DFunLike.congr_fun (C.square j) v)
    exact ⟨⟨_, h⟩, ⟨v, rfl⟩, rfl⟩

end IndexGeometry.GEO12.FirstOrderComplex
