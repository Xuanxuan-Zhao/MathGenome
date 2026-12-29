import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SurfaceArea

open MeasureTheory
namespace A056.RectifiablePushSpec

def push : Prop :=
  ∀ {N m : ℕ} {U W M : Set (E N)} {θ : U → ℝ} {T : E N → G N m}
    {V : Varifold U m}, 1 ≤ m → V.Represents M θ T → ∀ F : C1Diffeomorphism U W,
    let θ' := fun y : W => θ ⟨F.val.2 y, F.property.2.2.2.1 y.property⟩
    let R := fun y => planeImage (fderiv ℝ F.val.1 (F.val.2 y)) (T (F.val.2 y))
    ∃ P : Varifold W m, P.val = V.push F ∧
      P.Represents (F.val.1 '' M) θ' R ∧
      (∀ x ∈ M, planeSubspace (R (F.val.1 x)) =
        (planeSubspace (T x)).map (fderiv ℝ F.val.1 x).toLinearMap) ∧
      (V.IsIntegral → P.IsIntegral)

end A056.RectifiablePushSpec
