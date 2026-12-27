import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TraceBlocks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BallSum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedSeries

noncomputable section
open MeasureTheory
open scoped ENNReal SchwartzMap
open P102.Specs.U3 (Euclidean WeakTempered Test)
open AN06.Fourier.Tempered (regularLp regularFunction)
namespace Specs.JointAnalysis.AN11.TraceSeries
open Diagonal PowerModel WeightedBlocks ScaledKernels
open Peetre (Represents)
variable {n : ℕ}

def Range (t : Bool) (a : Axis (n+1)) (γ s : ℝ) (p q : ℝ≥0∞) :=
  besovRange a γ p q ∧ (t = true → p < ∞) ∧
  (sigma a γ p < s ∨ (s = sigma a γ p ∧ (if t then p else q) = 1))

def Absolute (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : ℕ → Euclidean (n+1) → ℂ)
    (v : Lp ℂ p (volume : Measure (Euclidean n))) :=
  ∃ h : ∀ j, MemLp (slice (g j)) p volume,
    Summable (fun j => ‖(h j).toLp _‖) ∧ HasSum (fun j => (h j).toLp _) v

def boundsType : Prop := ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)], Range t a γ s p q →
    ∀ {φ}, Admissible a φ → ∀ {ψ}, Admissible (tangentialAxis a) ψ →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : WeakTempered (n+1),
    let M := size t (weight γ) s p q (blockFun φ f)
    M < ∞ → ∃ v, Absolute p (blockFun φ f) v ∧ HasTrace φ f p v ∧
      (sigma a γ p < s → bSize 1 (s - sigma a γ p) p (if t then p else q)
        (blockFun ψ (regularLp v)) ≤ C * M) ∧
      (s = sigma a γ p → ‖v‖ₑ ≤ C * M)

def synthesisType : Prop := ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)], Range t a γ s p q →
    ∀ {φ}, Admissible a φ → ∀ (c C : ℝ), 0 < c → 0 < C →
    ∀ (u : ℕ → WeakTempered (n+1)) (g : ℕ → Euclidean (n+1) → ℂ),
    (∀ j, Represents (u j) (g j)) →
    (∀ j, Supported (u j) {ξ | rho a ξ ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a ξ)}) →
    size t (weight γ) s p q g < ∞ →
    ∀ f : WeakTempered (n+1), (∀ η : Test (n+1), HasSum (fun j => u j η) (f η)) →
    (∃ h : ∀ i : ℕ × ℕ, MemLp (traceBlock φ (u i.1) i.2) p volume,
      Summable (fun i => ‖(h i).toLp _‖)) ∧
    ∃ v, Absolute p g v ∧ HasTrace φ f p v

def independentType : Prop := ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)], Range t a γ s p q →
    ∀ {φ}, Admissible a φ → ∀ f : WeakTempered (n+1),
    size t (weight γ) s p q (blockFun φ f) < ∞ →
    ∃ v, ∀ ψ, Admissible a ψ → HasTrace ψ f p v

def schwartzType : Prop := ∀ {n : ℕ}, 0 < n → ∀ {a : Axis (n+1)}, Valid a →
    ∀ {φ}, Admissible a φ → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Test (n+1)),
    ∃ h : MemLp (slice f) p volume, HasTrace φ (regularFunction f.hasTemperateGrowth) p
      (h.toLp _)
end Specs.JointAnalysis.AN11.TraceSeries
