import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceClass

noncomputable section
namespace IndexGeometry.AN10.CanonicalTrace.Spec
open Star.Spec TraceData.Spec ExpandedFA.TraceIdeals.TraceClassDefinitions
open scoped ENNReal
universe u v

abbrev Full (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  (⊤ : StarSubalgebra ℂ (Operator H))

def valueType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], Cone (Full H) → ℝ≥0∞

def value : valueType.{u} := fun H _ _ _ x =>
  let b := ExpandedFA.TraceIdeals.TraceClassDefinitions.Spec.chosenBasis (𝕜 := ℂ) (H := H)
  finiteSubsumSup _ fun i => ENNReal.ofReal (inner ℂ (b i) (x.val.val (b i))).re

def formula : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : Type v) (b : HilbertBasis ι ℂ H) (x : Cone (Full H)),
  value H x = finiteSubsumSup ι fun i => ENNReal.ofReal (inner ℂ (b i) (x.val.val (b i))).re

def properties : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H], IsTrace (Full H) (value H) ∧ IsFaithful (Full H) (value H) ∧
    IsNormal.{u,v} (Full H) (value H) ∧ IsSemifinite (Full H) (value H)

def compatibility : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (s : TraceClass.S₁ H) (h : 0 ≤ TraceClass.op s),
  let t := value H ⟨⟨TraceClass.op s, by trivial⟩, h⟩
  t < ⊤ ∧ (t.toReal : ℂ) = trace (TraceClass.op s)
end IndexGeometry.AN10.CanonicalTrace.Spec
