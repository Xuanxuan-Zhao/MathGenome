import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RecursiveProduct

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace FourVolumes.AN05

/-- The current 1 integrates the top component in the ordered real frame.
Apply the frame evaluation to the array of coefficient integration maps. -/
def unitCurrent {n : ℕ} (Ω : Opens (Cn n)) : Current Ω :=
  let D : ScalarDistribution Ω ℂ :=
    regularDistribution Ω (fun _ => (1 : ℂ))
      (by unfold lebesgueVolume; exact locallyIntegrableOn_const (1 : ℂ))
  topEvaluation (n := n) (E := Current Ω) (fun I J =>
    D.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset (Fin n) => SmoothTest Ω ℂ) J).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset (Fin n) => Finset (Fin n) → SmoothTest Ω ℂ) I)))

/-- Graph of MA on locally bounded psh potentials. At degree (n,n)
the trace uses β⁰, so μ is the product itself, extended by zero. -/
def IsMongeAmpere {n : ℕ} (Ω : Opens (Cn n)) (u : Cn n → ℝ)
    (μ : Measure (Cn n)) : Prop :=
  1 ≤ n ∧ BoundedPSH Ω u ∧ ∃ S : Current Ω,
    RecursiveProduct (unitCurrent Ω) (List.replicate n u) S ∧ IsTraceMeasure n S μ

def IsCapacityBall {n : ℕ} (B : Opens (Cn n)) : Prop :=
  ∃ (a : Cn n) (r : ℝ), 0 < r ∧ (B : Set _) = euclideanBall a r

/-- Relative capacity, with all bounds on the test potential local to B. -/
def relativeCapacity {n : ℕ} (_hn : 1 ≤ n) (B : Opens (Cn n)) (_hB : IsCapacityBall B)
    (E : Set (Cn n)) (_hE : MeasurableSet E) (_hsub : E ⊆ B) : ℝ≥0∞ :=
  ⨆ v : Cn n → ℝ, ⨆ (_ : ∀ z ∈ B, 0 ≤ v z ∧ v z ≤ 1),
    ⨆ μ : Measure (Cn n), ⨆ (_ : IsMongeAmpere B v μ), μ E

namespace Expected
def unitCurrentType := {n : ℕ} → (Ω : Opens (Cn n)) → Current Ω
def IsMongeAmpereType := {n : ℕ} → Opens (Cn n) → (Cn n → ℝ) → Measure (Cn n) → Prop
def IsCapacityBallType := {n : ℕ} → Opens (Cn n) → Prop
def relativeCapacityType := {n : ℕ} → 1 ≤ n → (B : Opens (Cn n)) → IsCapacityBall B →
  (E : Set (Cn n)) → MeasurableSet E → E ⊆ B → ℝ≥0∞
end Expected
end FourVolumes.AN05
