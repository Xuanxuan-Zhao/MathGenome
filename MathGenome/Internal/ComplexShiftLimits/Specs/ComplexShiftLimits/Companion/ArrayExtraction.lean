import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData

open Filter
open scoped BigOperators Topology
open OrdinaryV89 (ArithmeticSequence OneBounded prefixIndices)

namespace ComplexShiftLimits.Companion.ArrayExtractionSpec

open ArrayDataSpec

noncomputable section

/-- Translate the fixed periodic weight along with the original summation variable. -/
def translatedWeight {d : ℕ+} (ψ : PeriodicWeight d) (a : ℤ) : PeriodicWeight d :=
  fun r => ⟨weightAt ψ ((r.val : ℤ) - a), by
    unfold weightAt
    exact (ψ _).property⟩

abbrev translatedWeightType := type_of% @translatedWeight

def translatedWeightAtStatement : Prop :=
  ∀ {d : ℕ+} (ψ : PeriodicWeight d) (a n : ℤ),
    weightAt (translatedWeight ψ a) n = weightAt ψ (n - a)

def recenterCorrelationStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (N : ℕ) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → ArithmeticSequence) (i : Fin k),
    (∀ j, OneBounded (v j)) →
    ‖weightedCorrelation N ψ h v -
      weightedCorrelation N (translatedWeight ψ (h i)) (fun j => h j - h i) v‖ ≤
      (2 * (Int.natAbs (h i) : ℝ)) / (N : ℝ)

def commonSubsequenceStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} {N : ℕ → ℕ} {h : Fin k → ℤ}
    {v : ℕ → Fin k → ArithmeticSequence} {α : Fin k → ShiftSpec.Phase}
    (ψ : PeriodicWeight d) (H : TransferHypotheses N h v α),
    0 < limsup (fun l => ‖weightedCorrelation (N l) ψ h (v l)‖) atTop →
    let i := firstSite H.1
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (γ : ℂ) (L : ℕ → ℕ → ℝ), γ ≠ 0 ∧
      Tendsto (fun l => weightedCorrelation (N (φ l)) ψ h (v (φ l))) atTop (𝓝 γ) ∧
      Tendsto (fun l => weightedCorrelation (N (φ l)) (translatedWeight ψ (h i))
        (fun j => h j - h i) (v (φ l))) atTop (𝓝 γ) ∧
      ∀ m B : ℕ, 0 < m → 64 ≤ B → (∃ b : ℕ, B = 2 ^ b) →
        Tendsto (fun l => firstWindowAverage H.1 m B (N (φ l)) (v (φ l)))
          atTop (𝓝 (L m B))

/-- Replace the real cutoff by its natural floor while retaining the same arrays. -/
def floorCutoffsStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (X : ℕ → ℝ) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : ℕ → Fin k → ArithmeticSequence) (α : Fin k → ShiftSpec.Phase),
    Tendsto X atTop atTop → (∀ l j, OneBounded (v l j)) →
    let N := fun l => ⌊X l⌋₊
    Tendsto N atTop atTop ∧
    Tendsto (fun l =>
      (∑ n ∈ prefixIndices (X l),
        weightAt ψ (n : ℤ) * ∏ j, OrdinaryV89.zeroExtend (v l j) ((n : ℤ) + h j)) /
          (X l : ℂ) -
      weightedCorrelation (N l) ψ h (v l)) atTop (𝓝 0) ∧
    (∀ (hk : 2 ≤ k) (m B : ℕ), 0 < m → 0 < B →
      Tendsto (fun l =>
        (∑ u ∈ prefixIndices (4 * (B : ℝ) * X l),
          CubeWindowsSpec.aValue k m (v l (firstSite hk)) u) / (4 * (B : ℝ) * X l) -
        firstWindowAverage hk m B (N l) (v l)) atTop (𝓝 0)) ∧
    ∀ (j : Fin k) (c : ℕ+) (A : ℝ), 0 < A →
      Tendsto (fun l =>
        (∑ n ∈ prefixIndices (A * X l),
          ‖v l j ((c : ℕ) * n) - (α j (c : ℕ) : ℂ) * v l j n‖) / X l -
        dilationError (N l) (v l j) (α j) c A) atTop (𝓝 0)

end

end ComplexShiftLimits.Companion.ArrayExtractionSpec
