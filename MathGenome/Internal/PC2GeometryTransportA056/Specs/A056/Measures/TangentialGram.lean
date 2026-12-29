import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData

open Module
namespace A056.TangentialGramSpec

def area : Prop :=
  ∀ {V W Q : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Q]
    (B : V ≃L[ℝ] W) (A : W →L[ℝ] Q),
    columnJacobian (A.comp B.toContinuousLinearMap) =
      columnJacobian A * columnJacobian B.toContinuousLinearMap

def coarea : Prop :=
  ∀ {V W Q : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Q]
    (B : V ≃L[ℝ] W) (A : W →L[ℝ] Q),
    Function.Surjective A →
    let F := A.comp B.toContinuousLinearMap
    let K := LinearMap.ker F.toLinearMap
    finrank ℝ K = finrank ℝ V - finrank ℝ Q ∧
    K.map B.toContinuousLinearMap.toLinearMap = LinearMap.ker A.toLinearMap ∧
    rowJacobian A * columnJacobian B.toContinuousLinearMap =
      rowJacobian F * columnJacobian (B.toContinuousLinearMap.comp K.subtypeL)

def square : Prop :=
  ∀ {V W Q : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Q]
    (B : V ≃L[ℝ] W) (A : W →L[ℝ] Q),
    finrank ℝ V = finrank ℝ Q → Function.Surjective A →
    let F := A.comp B.toContinuousLinearMap
    let K := LinearMap.ker F.toLinearMap
    K = ⊥ ∧ columnJacobian (B.toContinuousLinearMap.comp K.subtypeL) = 1 ∧
    rowJacobian A = columnJacobian A ∧ rowJacobian F = columnJacobian F

def rankLoss : Prop :=
  ∀ {V W Q : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Q]
    (B : V ≃L[ℝ] W) (A : W →L[ℝ] Q),
    let F := A.comp B.toContinuousLinearMap
    (¬ Function.Injective A → columnJacobian A = 0 ∧ columnJacobian F = 0) ∧
    (¬ Function.Surjective A → rowJacobian A = 0 ∧ rowJacobian F = 0)

end A056.TangentialGramSpec
