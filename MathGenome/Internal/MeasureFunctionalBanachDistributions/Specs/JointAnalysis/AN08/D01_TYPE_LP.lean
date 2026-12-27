import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.HilbertSigns
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TypeOptimal

open MeasureTheory
open scoped ENNReal
namespace Specs.JointAnalysis.AN08.TypeLp
open Rademacher SignLaw
universe u

def endpointsType : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
    hasType X 1 1 ∧ hasCotype X ⊤ 1

/-- Apply with (a,b) = (2,s) and (s,2). The same comparison transfers
type forward and cotype backward, including infinite cotype. -/
def changeMomentType : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ K : ℝ, 0 < K ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
    (∀ {N : ℕ} (x : Fin N → X), moment b (signSum x) ≤ K * moment a (signSum x)) ∧
    (∀ p T : ℝ, p ∈ Set.Icc (1 : ℝ) 2 → 0 ≤ T →
      (∀ {N : ℕ} (x : Fin N → X), moment a (signSum x) ≤ T * listNorm p x) →
      ∀ {N : ℕ} (x : Fin N → X), moment b (signSum x) ≤ (K*T) * listNorm p x) ∧
    (∀ (q : ℝ≥0∞) (C : ℝ), 2 ≤ q → 0 ≤ C →
      (∀ {N : ℕ} (x : Fin N → X), cotypeNorm q x ≤ C * moment b (signSum x)) →
      ∀ {N : ℕ} (x : Fin N → X), cotypeNorm q x ≤ (C*K) * moment a (signSum x))

def lpType : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧
      ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α),
        hasType (Lp ℝ p μ) (min 2 p.toReal) T ∧ hasCotype (Lp ℝ p μ) (max 2 p) C

def classicalCasesType : Prop :=
  Rademacher.hilbert_type_cotypeType.{u} ∧ TypeOptimal.optimal.{u} ∧
  TypeOptimal.examples ∧ TypeOptimal.endpoints

end Specs.JointAnalysis.AN08.TypeLp
