import Mathlib.NumberTheory.Real.Irrational
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Amenable
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace IndexGeometry.AN10.Rotation.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec RegularComparison.Spec
universe u v
abbrev G := Multiplicative ℤ
abbrev A := C(Circle, ℂ)
abbrev D := CompactlySupportedContinuousMap G A
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
def counting : Measure G := Measure.count
def gen : G := Multiplicative.ofAdd 1
def phase (θ : ℝ) := Circle.exp (2 * Real.pi * θ)
def coord : A := ⟨fun z => z, continuous_subtype_val⟩
def Rotates (r : Circle) (α : System A G) : Prop :=
  ∀ n f z, α.val n f z = f (r ^ n.toAdd * z)

def single (n : G) (a : A) : D where
  toFun m := if m = n then a else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := n))
    intro m hm
    by_contra h
    exact hm (ite_eq_right h)

def presentation : Prop :=
  ∀ θ : ℝ, Irrational θ →
    (∃ (α : System A G) (h : Haar.Spec.LeftHaar counting),
      Rotates (phase θ) α ∧ ∃ (B : Type 1) (_ : CStarAlgebra B)
        (j : D →ₗ[ℂ] B), IsFull α counting h j) ∧
    ∀ (α : System A G) (h : Haar.Spec.LeftHaar counting), Rotates (phase θ) α →
    ∀ {B : Type u} [CStarAlgebra B] (j : D →ₗ[ℂ] B), IsFull α counting h j →
    let Z := j (single 1 coord)
    let U := j (single gen 1)
    j (single 1 1) = 1 ∧ Z ∈ unitary B ∧ U ∈ unitary B ∧
    U * Z = (phase θ : ℂ) • (Z * U) ∧
    (∀ {C : Type v} [CStarAlgebra C] (z t : C), z ∈ unitary C → t ∈ unitary C →
      t * z = (phase θ : ℂ) • (z * t) → ∃! φ : B →⋆ₐ[ℂ] C, φ Z = z ∧ φ U = t) ∧
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : Star.Spec.Representation A H),
      Star.Spec.Nondegenerate A H π ∧ Function.Injective π ∧
      ∃ (C : Type u) (_ : NonUnitalCStarAlgebra C) (q : B →⋆ₙₐ[ℂ] C),
        Function.Surjective q ∧ Isometry q ∧
        ∀ f, (∃ T, Regular α counting h π f T) ∧
          ∀ T, Regular α counting h π f T → ‖q (j f)‖ = ‖T‖
end IndexGeometry.AN10.Rotation.Spec
