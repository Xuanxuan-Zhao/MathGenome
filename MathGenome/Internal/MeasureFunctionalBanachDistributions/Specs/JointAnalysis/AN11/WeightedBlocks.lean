import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_03

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered Test)
namespace Specs.JointAnalysis.AN11.WeightedBlocks
open Diagonal Peetre ScaledKernels
variable {d : ℕ}

/-- True selects the Triebel–Lizorkin order. -/
def mixed (t : Bool) (μ : Measure (Euclidean d)) (p q : ℝ≥0∞)
    (v : ℕ → Euclidean d → ℝ≥0∞) :=
  if t then eLpNorm (fun x => eLpNorm (fun j => v j x) q Measure.count) p μ
  else eLpNorm (fun j => eLpNorm (v j) p μ) q Measure.count

def size (t : Bool) (w : Euclidean d → ℝ) (s : ℝ) (p q : ℝ≥0∞) :=
  if t then fSize w s p q else bSize w s p q

def Balls (a : Axis d) (R : ℝ) (g : ℕ → Euclidean d → ℂ) :=
  ∀ j, ∃ u : WeakTempered d, Supported u {ξ | rho a ξ ≤ R * 2^j} ∧ Represents u (g j)

def Parameters (a : Axis d) (w : Euclidean d → ℝ) (p q : ℝ≥0∞) (r b : ℝ) :=
  0 < r ∧ r < 1 ∧ ENNReal.ofReal r < p ∧ ENNReal.ofReal r < q ∧
  (p ≠ ∞ → WeightedAverages.Hyp a (p.toReal/r) w) ∧ Q a / r < b

def chooseType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {w}, Allowed a w → ∀ {p q : ℝ≥0∞}, 0 < p → 0 < q →
  ∃ r b, Parameters a w p q r b

def peetreType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {w p q r b}, Parameters a w p q r b → ∀ (t : Bool), (t = true → p ≠ ∞) →
  ∀ (R s : ℝ), ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ g, Balls a R g → size t w s p q g < ∞ →
    mixed t (spatial w p) p q (fun j x => factor s j * maximalRatio a j b (g j) x) ≤
      C * size t w s p q g

def filtered (a : Axis d) (L : Test d) (j : ℕ) (g : Euclidean d → ℂ) (x : Euclidean d) :=
  ∫ v, ((((2 : ℝ)^j)^Q a) • L (dilation a (2^j) v)) * g (x-v)

def shiftedType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {w p q r b}, Parameters a w p q r b → ∀ (t : Bool), (t = true → p ≠ ∞) →
  ∀ (R s : ℝ) (N : ℕ) (F : Set (Test d)),
  (∀ k n : ℕ, ∃ B : ℝ, ∀ L ∈ F, SchwartzMap.seminorm ℂ k n L ≤ B) →
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ g, Balls a R g → size t w s p q g < ∞ →
  ∀ (S : ℕ → Finset ℕ) (L : ℕ → ℕ → Test d),
    (∀ k, ∀ j ∈ S k, k - j + (j - k) ≤ N ∧ L k j ∈ F) →
    size t w s p q (fun k x => ∑ j ∈ S k, filtered a (L k j) j (g j) x) ≤
      C * size t w s p q g
end Specs.JointAnalysis.AN11.WeightedBlocks
