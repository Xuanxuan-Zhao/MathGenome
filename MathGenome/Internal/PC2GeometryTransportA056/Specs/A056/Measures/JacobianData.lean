import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open scoped Classical ENNReal

namespace A056

-- The Gram expressions are total. Area uses dim V ≤ dim W and coarea
-- uses dim W ≤ dim V. Intrinsic plane directions are allowed as either space.
section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

def columnJacobian (A : V →L[ℝ] W) : ℝ :=
  Real.sqrt (LinearMap.det ((LinearMap.adjoint A.toLinearMap).comp A.toLinearMap))

def columnJacobianAt (f : V → W) (x : V) : ℝ :=
  if DifferentiableAt ℝ f x then columnJacobian (fderiv ℝ f x) else 0

def columnJacobianAtENNReal (f : V → W) (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (columnJacobianAt f x)

def rowJacobian (A : V →L[ℝ] W) : ℝ :=
  Real.sqrt (LinearMap.det (A.toLinearMap.comp (LinearMap.adjoint A.toLinearMap)))

def rowJacobianAt (f : V → W) (x : V) : ℝ :=
  if DifferentiableAt ℝ f x then rowJacobian (fderiv ℝ f x) else 0

def rowJacobianAtENNReal (f : V → W) (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (rowJacobianAt f x)

end

namespace JacobianDataSpec

def columnJacobianType := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    (V →L[ℝ] W) → ℝ
def columnJacobianValue : columnJacobianType :=
  fun {_V _W} _ _ _ _ _ _ A =>
    Real.sqrt (LinearMap.det ((LinearMap.adjoint A.toLinearMap).comp A.toLinearMap))

def columnJacobianAtType := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    (V → W) → V → ℝ
def columnJacobianAtValue : columnJacobianAtType :=
  fun {_V _W} _ _ _ _ _ _ f x =>
    if DifferentiableAt ℝ f x then columnJacobian (fderiv ℝ f x) else 0

def columnJacobianAtENNRealType := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    (V → W) → V → ℝ≥0∞
def columnJacobianAtENNRealValue : columnJacobianAtENNRealType :=
  fun {_V _W} _ _ _ _ _ _ f x =>
    ENNReal.ofReal (columnJacobianAt f x)

def columnJacobian_nonneg : Prop := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    ∀ (A : V →L[ℝ] W), 0 ≤ columnJacobian A

def columnJacobianAt_nonneg : Prop := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    ∀ (f : V → W) (x : V), 0 ≤ columnJacobianAt f x

def columnJacobian_of_subsingleton : Prop := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    ∀ [Subsingleton V] (A : V →L[ℝ] W), columnJacobian A = 1

def rowJacobianType := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    (V →L[ℝ] W) → ℝ
def rowJacobianValue : rowJacobianType :=
  fun {_V _W} _ _ _ _ _ _ A =>
    Real.sqrt (LinearMap.det (A.toLinearMap.comp (LinearMap.adjoint A.toLinearMap)))

def rowJacobianAtType := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    (V → W) → V → ℝ
def rowJacobianAtValue : rowJacobianAtType :=
  fun {_V _W} _ _ _ _ _ _ f x =>
    if DifferentiableAt ℝ f x then rowJacobian (fderiv ℝ f x) else 0

def rowJacobianAtENNRealType := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    (V → W) → V → ℝ≥0∞
def rowJacobianAtENNRealValue : rowJacobianAtENNRealType :=
  fun {_V _W} _ _ _ _ _ _ f x =>
    ENNReal.ofReal (rowJacobianAt f x)

def rowJacobian_nonneg : Prop := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    ∀ (A : V →L[ℝ] W), 0 ≤ rowJacobian A

def rowJacobianAt_nonneg : Prop := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    ∀ (f : V → W) (x : V), 0 ≤ rowJacobianAt f x

def rowJacobian_of_subsingleton : Prop := ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    ∀ [Subsingleton W] (A : V →L[ℝ] W), rowJacobian A = 1

end JacobianDataSpec
end A056
