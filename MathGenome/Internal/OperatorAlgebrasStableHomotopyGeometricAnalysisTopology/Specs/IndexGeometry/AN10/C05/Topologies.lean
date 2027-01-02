import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.OperatorTopology
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec
open scoped InnerProductSpace
universe u v

abbrev Vectors (H : Type u) [NormedAddCommGroup H] := lp (fun _ : ℕ => H) 2

def diagonalType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], Operator H → Vectors H → Vectors H

/-- Apply T at every coordinate. The operator norm bound preserves square summability. -/
def diagonal : diagonalType.{u} :=
  fun _ _ _ _ T x => ⟨fun j => T (x j),
    ((lp.memℓp x).norm.const_mul ‖T‖).mono (fun j => T.le_opNorm (x j))⟩

def topologyType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], TopologicalSpace (Operator H)

def wot : topologyType.{u} := fun H _ _ _ =>
  .induced (fun (T : Operator H) (p : H × H) => ⟪p.2, T p.1⟫_ℂ) Pi.topologicalSpace

def sot : topologyType.{u} := fun H _ _ _ =>
  .induced (fun (T : Operator H) (x : H) => T x) Pi.topologicalSpace

def strongStar : topologyType.{u} := fun H _ _ _ =>
  sot H ⊓ TopologicalSpace.induced (adjoint H) (sot H)

def ultraweak : topologyType.{u} := fun H _ _ _ =>
  .induced (fun (T : Operator H) (p : Vectors H × Vectors H) =>
    ∑' j, ⟪p.2 j, T (p.1 j)⟫_ℂ) Pi.topologicalSpace

def ultrastrong : topologyType.{u} := fun H _ _ _ =>
  .induced (diagonal H) Pi.topologicalSpace

def ultrastrongStar : topologyType.{u} := fun H _ _ _ =>
  ultrastrong H ⊓ TopologicalSpace.induced (adjoint H) (ultrastrong H)

def vonNeumannType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], StarSubalgebra ℂ (Operator H) → Prop

def isVonNeumann : vonNeumannType.{u} := fun H _ _ _ M =>
  @IsClosed _ (wot H) (M : Set (Operator H))

def normalType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (M : StarSubalgebra ℂ (Operator H)) (N : StarSubalgebra ℂ (Operator K)),
  (M →ₗ[ℂ] N) → Prop

def isNormal : normalType.{u,v} := fun H _ _ _ K _ _ _ M N f =>
  @Continuous M N (.induced Subtype.val (ultraweak H))
    (.induced Subtype.val (ultraweak K)) f

def functionalType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)), (M →ₗ[ℂ] ℂ) → Prop

def isNormalFunctional : functionalType.{u} := fun H _ _ _ M f =>
  @Continuous M ℂ (.induced Subtype.val (ultraweak H)) inferInstance f

def weakIdentification : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  wot H = ExpandedFA.OperatorTopology.weakTopology ℂ H H
def strongIdentification : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  sot H = ExpandedFA.OperatorTopology.strongTopology ℂ H H

def pairCriterion : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H],
  ∀ x y : ℕ → H,
  Summable (fun j => ‖x j‖ ^ 2 + ‖y j‖ ^ 2) ↔ Memℓp x 2 ∧ Memℓp y 2

def coefficientSummable : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ (T : Operator H) (x y : Vectors H),
  Summable (fun j => ‖⟪y j, T (x j)⟫_ℂ‖)

def diagonalFormula : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ (T : Operator H) (x : Vectors H),
  Summable (fun j => ‖T (x j)‖ ^ 2) ∧
  ‖diagonal H T x‖ = Real.sqrt (∑' j, ‖T (x j)‖ ^ 2)
end IndexGeometry.AN10.C05.Spec
