import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SU2Sphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieCoverCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.CirclePeriod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Quotient

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open Matrix

namespace Specs.GeoEleven.D02.UnitaryIntersection

open MatrixModels QuaternionMatrices IsometryMatrices ClassicalGroups SpecialIsometries

abbrev U₂ := UValue 2
abbrev RealSU₂ := Multiplicative ℝ × SU₂
abbrev specialInclusion := specialIsometryToIsometryValue 2 ℂ
abbrev uMatrix := subgroupMatrixValValue U₂
abbrev suMatrix := subgroupMatrixValValue SU₂

noncomputable section

/-- The scalar circle in the unitary group. -/
def scalarCircle : Circle →* U₂ where
  toFun z := ⟨GeneralLinearGroup.scalar (Fin 2) (Circle.toUnits z), by
    change GeneralLinearGroup.scalar (Fin 2) (Circle.toUnits z) ∈ unitarySubgroup _
    rw [mem_unitarySubgroup_iff, Units.unitary_eq]
    change Matrix.scalar (Fin 2) (z : ℂ) ∈ unitary Mat₂
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.scalar_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    change star (z : ℂ) * (z : ℂ) = 1
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      inv_mul_cancel₀ z.coe_ne_zero]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)

def coverValue : RealSU₂ →* U₂ where
  toFun x := scalarCircle (Circle.exp x.1.toAdd) * specialInclusion x.2
  map_one' := by simp
  map_mul' x y := by
    have hc : Commute (specialInclusion x.2) (scalarCircle (Circle.exp y.1.toAdd)) := by
      apply Subtype.ext
      exact (GeneralLinearGroup.scalar_commute _ _).symm
    change scalarCircle (Circle.exp (x.1.toAdd + y.1.toAdd)) *
        specialInclusion (x.2 * y.2) = _
    simp only [Circle.exp_add, map_mul]
    exact (hc.mul_mul_mul_comm _ _).symm

abbrev coverType := RealSU₂ →* U₂

def kernelType : Prop :=
  ∀ x : RealSU₂, x ∈ coverValue.ker ↔
    ∃ m : ℤ, x.1.toAdd = (m : ℝ) * Real.pi ∧
      suMatrix x.2 = Matrix.scalar (Fin 2) ((-1 : ℂ) ^ m)

def surjectiveType : Prop := Function.Surjective coverValue

def intersectionType : Prop :=
  (Set.range uMatrix ⊇ {1, -1} : Prop) ∧
    Set.range (uMatrix.comp scalarCircle) ∩ Set.range suMatrix = ({1, -1} : Set Mat₂) ∧
    (1 : Mat₂) ≠ -1 ∧
    Set.range (fun t : ℝ => coverValue (Multiplicative.ofAdd t, 1)) =
      Set.range scalarCircle ∧
    Set.range (fun a : SU₂ => coverValue (1, a)) = Set.range specialInclusion

abbrev UnitaryModel :=
  letI : StarModule ℝ Mat₂ := realStarModule ℂ Mat₂
  IsometryModel Mat₂

abbrev SpecialUnitaryModel :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ UnitaryModel - 1))

abbrev UnitaryAlgebra := skewHermitian 2
abbrev SpecialUnitaryAlgebra := traceZeroSkewHermitian 2

/-- The scalar direction has generator i times the identity matrix. -/
def imaginaryScalar (t : ℝ) : Mat₂ := Matrix.scalar (Fin 2) ((t : ℂ) * Complex.I)

attribute [local instance] LieRing.ofAssociativeRing

def leviAlgebraType : Prop :=
  LieAlgebra.radical ℝ SpecialUnitaryAlgebra = ⊥ ∧
    (∀ X : UnitaryAlgebra, X ∈ LieAlgebra.radical ℝ UnitaryAlgebra ↔
      ∃ t : ℝ, (X : Mat₂) = imaginaryScalar t) ∧
    ∃ L : LieSubalgebra ℝ UnitaryAlgebra,
      (∀ X : UnitaryAlgebra, X ∈ L ↔ Matrix.trace (X : Mat₂) = 0) ∧
      Function.Bijective (fun X : L =>
        (LieSubmodule.Quotient.mk (N := LieAlgebra.radical ℝ UnitaryAlgebra)
          (X : UnitaryAlgebra)))

set_option backward.isDefEq.respectTransparency false in
def universalCoverType : Prop :=
  letI : ChartedSpace ℝ (Multiplicative ℝ) := chartedSpaceSelf ℝ
  ∃ (c : ChartedSpace UnitaryModel U₂) (d : ChartedSpace SpecialUnitaryModel SU₂),
    letI := c
    letI := d
    letI : ChartedSpace (ℝ × SpecialUnitaryModel) RealSU₂ :=
      prodChartedSpace ℝ (Multiplicative ℝ) SpecialUnitaryModel SU₂
    let I := 𝓘(ℝ, ℝ × SpecialUnitaryModel)
    let J := 𝓘(ℝ, UnitaryModel)
    let K := 𝓘(ℝ, SpecialUnitaryModel)
    MatrixGroupGeometry (E := UnitaryModel) uMatrix
      (Subtype.val : UnitaryAlgebra → Mat₂) ∧
    MatrixGroupGeometry (E := SpecialUnitaryModel) suMatrix
      (Subtype.val : SpecialUnitaryAlgebra → Mat₂) ∧
    LieGroup I ∞ RealSU₂ ∧ SimplyConnectedSpace RealSU₂ ∧
    coverValue 1 = 1 ∧ Function.Surjective coverValue ∧ ContMDiff I J ∞ coverValue ∧
    IsCoveringMap coverValue ∧ IsLocalDiffeomorph I J ∞ coverValue ∧
    (∀ v : TangentSpace I (1 : RealSU₂),
      mvfderiv I (uMatrix ∘ coverValue) 1 v =
        imaginaryScalar v.1 + mvfderiv K suMatrix 1 v.2)

end

end Specs.GeoEleven.D02.UnitaryIntersection
