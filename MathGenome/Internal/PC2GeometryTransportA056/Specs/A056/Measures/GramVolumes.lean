import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open scoped ENNReal
open Module
namespace A056.GramSpec

def coordinates : Prop :=
  ∀ {V W X Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : V →L[ℝ] W) (u : X ≃ₗᵢ[ℝ] V) (v : W ≃ₗᵢ[ℝ] Y),
    let B := (v : W →L[ℝ] Y).comp (A.comp (u : X →L[ℝ] V))
    columnJacobian B = columnJacobian A ∧ rowJacobian B = rowJacobian A

def square : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V),
    columnJacobian A = |A.toLinearMap.det| ∧ rowJacobian A = |A.toLinearMap.det|

def rankLoss : Prop :=
  ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (A : V →L[ℝ] W),
    (columnJacobian A = 0 ↔ finrank ℝ A.toLinearMap.range < finrank ℝ V) ∧
    (rowJacobian A = 0 ↔ finrank ℝ A.toLinearMap.range < finrank ℝ W)

def image : Prop :=
  ∀ {m n : ℕ} (A : E m →L[ℝ] E n) (s : Set (E m)),
    H m (A '' s) = ENNReal.ofReal (columnJacobian A) * lebesgueVolume m s

def nullRange : Prop :=
  ∀ {m n : ℕ} (A : E m →L[ℝ] E n),
    finrank ℝ A.toLinearMap.range < m → H m (Set.range A) = 0

def comparison : Prop :=
  ∀ {m n : ℕ} (A B : E m →L[ℝ] E n) (L : ℝ), 1 ≤ L →
    (∀ x, L⁻¹ * ‖A x‖ ≤ ‖B x‖ ∧ ‖B x‖ ≤ L * ‖A x‖) →
    L⁻¹ ^ m * columnJacobian A ≤ columnJacobian B ∧
      columnJacobian B ≤ L ^ m * columnJacobian A

end A056.GramSpec
