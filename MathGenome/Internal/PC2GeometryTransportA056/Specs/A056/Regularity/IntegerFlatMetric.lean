import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralOperations

noncomputable section
open TopologicalSpace
open scoped ENNReal
namespace A056.IntegerFlatMetric

abbrev Test (N : ℕ) (m : ℤ) := TestForm (⊤ : Opens (E N)) m

def testBound {N : ℕ} {m : ℤ} (α : Test N m) : ℝ :=
  max (⨆ x, comass (α x)) (⨆ x, comass (formD ⊤ m α x))

namespace Spec

def laws : Prop :=
  ∀ {N : ℕ} {m : ℤ} (A : PolyhedralChain N m),
    polyhedralFlat A ≤ polyhedralMass A ∧ polyhedralFlat A < ∞ ∧
    polyhedralFlat (-A) = polyhedralFlat A ∧ (polyhedralFlat A = 0 ↔ A = 0) ∧
    ∀ B, polyhedralFlat (A + B) ≤ polyhedralFlat A + polyhedralFlat B

def estimate : Prop :=
  ∀ {N : ℕ} {m : ℤ} (A : PolyhedralChain N m) (α : Test N m),
    |A.val α| ≤ (polyhedralFlat A).toReal * testBound α

def metric : Prop :=
  ∀ N : ℕ, ∃ (p : ∀ m : ℤ, AddGroupNorm (PolyhedralChain N m))
    (b : ∀ m : ℤ, PolyhedralChain N m →+ PolyhedralChain N (m-1)),
    letI inst (m : ℤ) : NormedAddCommGroup (PolyhedralChain N m) :=
      (p m).toNormedAddCommGroup
    let u (m : ℤ) := (inst m).toMetricSpace.toPseudoMetricSpace.toUniformSpace
    ∀ m : ℤ, @IsUniformAddGroup (PolyhedralChain N m) (u m) _ ∧
      (∀ A B : PolyhedralChain N m, dist A B = (polyhedralFlat (A-B)).toReal) ∧
      (∀ A : PolyhedralChain N m, (b m A).val = currentBoundary A.val ∧
        polyhedralFlat (b m A) ≤ polyhedralFlat A) ∧
      @UniformContinuous _ _ (u m) (u (m-1)) (b m) ∧
      ∀ α : Test N m, @UniformContinuous _ ℝ (u m) _ (fun A : PolyhedralChain N m => A.val α)

end Spec
end A056.IntegerFlatMetric
