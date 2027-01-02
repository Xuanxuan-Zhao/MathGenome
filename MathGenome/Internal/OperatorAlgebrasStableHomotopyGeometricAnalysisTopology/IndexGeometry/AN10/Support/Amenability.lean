import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Amenability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Haar

noncomputable section
namespace IndexGeometry.AN10.Amenability
open MeasureTheory Haar
open scoped ENNReal
universe u

abbrev X : Spec.XType.{u} := Spec.X
abbrev Amenable : Spec.AmenableType.{u} := Spec.Amenable
abbrev ReiterOne : Spec.ReiterType.{u} := Spec.ReiterOne
abbrev ReiterTwo : Spec.ReiterType.{u} := Spec.ReiterTwo

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

theorem mem_X_iff (f : BoundedContinuousFunction G ℂ) :
    f ∈ X G ↔ Continuous (Spec.orbit f) := Iff.rfl

@[simp] theorem translate_apply (s : G) (f : X G) (x : G) :
    (Spec.translate s f).val x = f.val (s * x) := rfl

@[simp] theorem unitFunction_apply (x : G) :
    (Spec.unitFunction G).val x = 1 := rfl

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

theorem ccToLp_ae [T2Space G] [LocallyCompactSpace G]
    (μ : Measure G) (hμ : LeftHaar μ) (p : ℝ≥0∞) (f : Cc G) :
    Spec.ccToLp μ hμ p f =ᵐ[μ] ⇑f := by
  unfold Spec.ccToLp
  exact MemLp.coeFn_toLp _

end IndexGeometry.AN10.Amenability
