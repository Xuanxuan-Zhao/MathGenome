import Mathlib.Algebra.Module.Hom
import Mathlib.LinearAlgebra.Basis.Defs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Scalars

namespace JointGeometry.CoordinateSpec

open scoped IsMulCommutative
universe u v

variable {A : AffinePlane.{u, v}} {T : Subgroup (Equiv.Perm A.Point)}
  [IsMulCommutative T] {Td : A.Direction → Subgroup T}

/-- The radial transitivity used at the chosen origin. -/
def RadialTransitivity (A : AffinePlane.{u, v}) (O : A.Point) : Prop :=
  ∀ (l : A.Line) (X Y : A.Point), A.Incident O l → A.Incident X l → A.Incident Y l →
    X ≠ O → Y ≠ O →
    ∃ f : Equiv.Perm A.Point, DilationSpec.dilationValue A f ∧ f O = O ∧ f X = Y

/-- Right scalars act by evaluation. The Lean left module is over the
endomorphism ring, which is opposite to the ring of right scalars. -/
abbrev RightScalars (Td : A.Direction → Subgroup T) := (ScalarSpec.scalars Td)ᵐᵒᵖ

abbrev evaluationModule (Td : A.Direction → Subgroup T) :
    Module (ScalarSpec.scalars Td) (Additive T) :=
  Module.compHom _ (ScalarSpec.endomorphismRingValue
    (G := Additive T) (fun d => (Td d).toAddSubgroup)).subtype

set_option linter.checkUnivs false in
def rightScaleType :=
  {A : AffinePlane.{u, v}} → {T : Subgroup (Equiv.Perm A.Point)} → [IsMulCommutative T] →
    (Td : A.Direction → Subgroup T) → Additive T → RightScalars Td → Additive T

def rightScaleValue : rightScaleType.{u, v} :=
  fun Td t a => a.unop.val t

def conjugationScalar : Prop :=
  ∀ (A : AffinePlane.{u, v}) (T : Subgroup (Equiv.Perm A.Point)) [IsMulCommutative T]
    (Td : A.Direction → Subgroup T), ScalarSpec.RegularDirections A T Td →
    ∀ (f : Equiv.Perm A.Point), DilationSpec.dilationValue A f →
      ∃ k : ScalarSpec.scalars Td, IsUnit k ∧
        ∀ t : Additive T, (k.val t).toMul.val = f * t.toMul.val * f⁻¹

def directionOrbit : Prop :=
  ∀ (A : AffinePlane.{u, v}) (T : Subgroup (Equiv.Perm A.Point)) [IsMulCommutative T]
    (Td : A.Direction → Subgroup T), ScalarSpec.RegularDirections A T Td →
    ∀ O : A.Point, RadialTransitivity A O →
      ∀ (d : A.Direction) (t : Additive T), t ≠ 0 → t ∈ (Td d).toAddSubgroup →
        ∀ u : Additive T,
          u ∈ (Td d).toAddSubgroup ↔ ∃ a : RightScalars Td, u = rightScaleValue Td t a

def basisInDirections : Prop :=
  ∀ (A : AffinePlane.{u, v}) (T : Subgroup (Equiv.Perm A.Point)) [IsMulCommutative T]
    (Td : A.Direction → Subgroup T), ScalarSpec.RegularDirections A T Td →
    ∀ O : A.Point, RadialTransitivity A O →
      letI := evaluationModule Td
      ∃ (d e : A.Direction) (b : Module.Basis (Fin 2) (ScalarSpec.scalars Td) (Additive T)),
        d ≠ e ∧ b 0 ∈ (Td d).toAddSubgroup ∧ b 1 ∈ (Td e).toAddSubgroup

def affineLineCoordinates : Prop :=
  ∀ (A : AffinePlane.{u, v}) (T : Subgroup (Equiv.Perm A.Point)) [IsMulCommutative T]
    (Td : A.Direction → Subgroup T), ScalarSpec.RegularDirections A T Td →
    ∀ O : A.Point, RadialTransitivity A O →
      ∃ τ : A.Point ≃ Additive T, (∀ X, (τ X).toMul • O = X) ∧
        ∀ (X Y Z : A.Point) (hXY : X ≠ Y),
          A.Incident Z (A.join hXY) ↔
            ∃ a : RightScalars Td, τ Z = τ X + rightScaleValue Td (τ Y - τ X) a

end JointGeometry.CoordinateSpec
