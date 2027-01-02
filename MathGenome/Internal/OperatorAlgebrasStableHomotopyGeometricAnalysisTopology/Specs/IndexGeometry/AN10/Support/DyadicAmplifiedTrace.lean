import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.DyadicFactor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HilbertTensor

noncomputable section
namespace IndexGeometry.AN10.DyadicAmplification
open Star.Spec C05.Spec TraceData.Spec
open scoped InnerProductSpace ENNReal
universe v
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def entry (X : Operator (Vectors H)) (i j : ℕ) : Operator H :=
  (lp.evalCLM ℂ (fun _ : ℕ => H) 2 i).comp
    (X.comp (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 j))

def Spec.amplifiedTrace : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : StarSubalgebra ℂ (Operator H)), isVonNeumann H R →
    ∀ (Ω : H) (t : R →L[ℂ] ℂ), (∀ x : R, t x = ⟪Ω, x.val Ω⟫_ℂ) →
    C06.Spec.tracial t → (∀ x : R, t (star x * x) = 0 → x = 0) →
    ∃ (D : Operator H → Operator (Vectors H))
      (N : StarSubalgebra ℂ (Operator (Vectors H)))
      (T : Cone N → ℝ≥0∞),
      (∀ a x i, D a x i = a (x i)) ∧
      (N : Set _) = Set.centralizer (D '' Set.centralizer (R : Set _)) ∧
      isVonNeumann (Vectors H) N ∧
      (∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R) ∧
      (∀ x : Cone N, ∃ h : ∀ j, entry x.val.val j j ∈ R,
        T x = ∑' j, ENNReal.ofReal (t ⟨entry x.val.val j j, h j⟩).re) ∧
      IsTrace N T ∧ IsFaithful N T ∧ IsNormal.{0,v} N T ∧ IsSemifinite N T
end IndexGeometry.AN10.DyadicAmplification
