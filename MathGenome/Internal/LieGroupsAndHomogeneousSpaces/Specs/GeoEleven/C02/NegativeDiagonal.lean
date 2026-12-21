import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.MatrixExp

open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Specs.GeoEleven.NegativeDiagonal

open MatrixModels ClassicalGroups

attribute [local instance] LieRing.ofAssociativeRing

abbrev SL2 := SLValue 2 ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

noncomputable abbrev negativeMatrix : Mat2 :=
  Matrix.diagonal ![-2, -(1 / 2)]

/-- The specified matrix can be joined to the identity inside the real special linear group. -/
def negativeDiagonal_joinedType : Prop :=
  ∃ A : SL2, subgroupMatrixValValue (SLValue 2 ℝ) A = negativeMatrix ∧ Joined 1 A

/-- The obstruction holds on the whole real matrix algebra. -/
def matrixExp_ne_negativeDiagonalType : Prop :=
  ∀ X : Mat2, NormedSpace.exp X ≠ negativeMatrix

/-- For the embedded Lie group structure, the specified point of the identity component
is missed by the Lie exponential. -/
def specialLinear_exp_misses_negativeDiagonalType : Prop :=
  ∃ c : ChartedSpace (SpecialLinearModel 2 ℝ) SL2,
    letI := c
    MatrixGroupGeometry (E := SpecialLinearModel 2 ℝ) (subgroupMatrixValValue (SLValue 2 ℝ))
      (Subtype.val : SpecialLinear.traceZeroValue 2 ℝ → Mat2) ∧
    ∃ A : SL2, subgroupMatrixValValue (SLValue 2 ℝ) A = negativeMatrix ∧
      A ∈ connectedComponent (1 : SL2) ∧
      A ∉ Set.range (Exponential.expValue (E := SpecialLinearModel 2 ℝ) (G := SL2))

end Specs.GeoEleven.NegativeDiagonal
