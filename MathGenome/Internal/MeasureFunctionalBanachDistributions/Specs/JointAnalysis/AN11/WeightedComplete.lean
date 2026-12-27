import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedSeries

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
namespace Specs.JointAnalysis.AN11.WeightedComplete
open Diagonal ScaledKernels Peetre

variable {d : ℕ}
abbrev Family (d : ℕ) := ℕ → Euclidean d → ℂ

def mixed (w : Euclidean d → ℝ) (s : ℝ) (p q : ℝ≥0∞) (F : Bool) :=
  if F then fSize w s p q else bSize w s p q

def power (p q : ℝ≥0∞) := (min 1 (min p q)).toReal

def CauchyFor {E : Type} [Sub E] (N : E → ℝ≥0∞) (u : ℕ → E) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n ≥ k, ∀ m ≥ k, N (u n - u m) ≤ ε

def Meas (μ : Measure (Euclidean d)) (g : Family d) :=
  ∀ j, AEStronglyMeasurable (g j) μ

def triangleType : Prop := ∀ {d : ℕ} (w : Euclidean d → ℝ) (s : ℝ)
    {p q : ℝ≥0∞}, 0 < p → 0 < q → ∀ F : Bool,
    ∀ g h, Meas (spatial w p) g → Meas (spatial w p) h →
    let N := mixed w s p q F
    N (g + h) ^ power p q ≤ N g ^ power p q + N h ^ power p q

def arraysType : Prop := ∀ {d : ℕ} (w : Euclidean d → ℝ) (s : ℝ)
    {p q : ℝ≥0∞}, 0 < p → 0 < q → ∀ F : Bool,
    let N := mixed w s p q F
    ∀ g : ℕ → Family d, (∀ n, Meas (spatial w p) (g n)) →
    (∀ n, N (g n) < ∞) → CauchyFor N g →
    ∃ h, Meas (spatial w p) h ∧ N h < ∞ ∧ Tendsto (fun n => N (g n - h)) atTop (𝓝 0)

def blocksType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
    ∀ {φ : ℕ → Symbol d}, Admissible a φ → ∀ {w}, Allowed a w →
    ∀ (s : ℝ) {p q : ℝ≥0∞}, 0 < p → 0 < q → ∀ F : Bool, (F = true → p < ∞) →
    let N := fun u => mixed w s p q F (blockFun φ u)
    ∀ u : ℕ → WeakTempered d, (∀ n, N (u n) < ∞) → CauchyFor N u →
    ∃ v : WeakTempered d, N v < ∞ ∧ Tendsto (fun n => N (u n - v)) atTop (𝓝 0) ∧
      (∀ η : Test d, Tendsto (fun n => u n η) atTop (𝓝 (v η)) ∧
        HasSum (fun j => block φ j v η) (v η) ∧
        ∃ b : ℕ → ℝ, Summable b ∧ ∀ n j, ‖block φ j (u n) η‖ ≤ b j) ∧
      ∀ j, Represents (block φ j v) (blockFun φ v j) ∧
        Supported (block φ j v) (tsupport (φ j).val) ∧
        (∀ η : Test d, Tendsto (fun n => block φ j (u n) η) atTop (𝓝 (block φ j v η))) ∧
        TendstoLocallyUniformly (fun n => blockFun φ (u n) j) (blockFun φ v j) atTop

end Specs.JointAnalysis.AN11.WeightedComplete
