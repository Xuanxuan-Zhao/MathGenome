import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.L2Space

namespace JointAnalysis.AN08.KadecLower
open MeasureTheory Filter
open scoped ENNReal unitInterval Topology

/-- Change only the exponent, retaining the same a.e. class on the unit interval. -/
def intoTwo {p : ℝ≥0∞} (hp : 2 ≤ p) (x : Lp ℝ p (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) :=
  ⟨x.val, Lp.antitone hp x.property⟩

def Spec.lower : Prop :=
  ∀ (p : ℝ≥0∞) (hp : 2 < p) (_ : p < ∞),
    letI : Fact (1 ≤ p) := ⟨le_trans one_le_two hp.le⟩
    ∀ (x : ℕ → Lp ℝ p (volume : Measure I)),
    (∀ n, ‖x n‖ = 1) →
    (∀ φ : Lp ℝ p (volume : Measure I) →L[ℝ] ℝ, Tendsto (fun n => φ (x n)) atTop (𝓝 0)) →
    ∀ b : ℝ, 0 < b → (∀ n, b ≤ ‖intoTwo hp.le (x n)‖) →
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      (b / 2) * Real.sqrt (∑ i ∈ s, a i ^ 2) ≤
        ‖∑ i ∈ s, a i • intoTwo hp.le (x (idx i))‖

end JointAnalysis.AN08.KadecLower
