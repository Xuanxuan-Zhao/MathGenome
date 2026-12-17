import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData

open Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate BigOperators

namespace ArithmeticShiftLaws.DAffineExtractionSpec

open OrdinaryV89 (ArithmeticSequence OneBounded ProfiniteInt)
open AArrayDataSpec
open DAffineDataSpec (Record time phaseLaw PrefixLimits periodicResidueWeight)
open OrdinaryV89.AffineRecords (shiftedReading)

noncomputable section

/-- Translating by the first shift moves the weight and changes only the endpoints. -/
def recenterStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (hk : 2 ≤ k) (N : ℕ) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → ArithmeticSequence), (∀ j, OneBounded (v j)) →
    let a := h (firstSite hk)
    ∃ ψ' : PeriodicWeight d,
      (∀ n : ℤ, weightAt ψ' n = weightAt ψ (n - a)) ∧
      ‖weightedCorrelation N ψ h v -
        weightedCorrelation N ψ' (fun j => h j - a) v‖ ≤
        (2 * (Int.natAbs a : ℝ)) / (N : ℝ)

/-- One subsequence carries the correlation, the window statistics, and all real prefix laws. -/
def extractionStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} {N : ℕ → ℕ} {h : Fin k → ℤ}
    {v : ℕ → Fin k → ArithmeticSequence} {α : Fin k → CoreSpec.CompletePhase}
    (ψ : PeriodicWeight d) (H : TransferHypotheses N h v α),
    0 < limsup (fun l => ‖weightedCorrelation (N l) ψ h (v l)‖) atTop →
    let i := firstSite H.1
    let h' := fun j => h j - h i
    ∃ (ψ' : PeriodicWeight d) (φ : ℕ → ℕ) (γ : ℂ) (L : ℕ → ℕ → ℝ)
        (M : ℝ → ProbabilityMeasure (Record k)),
      (∀ n : ℤ, weightAt ψ' n = weightAt ψ (n - h i)) ∧
      h' i = 0 ∧ StrictMono φ ∧ TransferHypotheses (N ∘ φ) h' (v ∘ φ) α ∧ γ ≠ 0 ∧
      Tendsto (fun l => weightedCorrelation (N (φ l)) ψ h (v (φ l))) atTop (𝓝 γ) ∧
      Tendsto (fun l => weightedCorrelation (N (φ l)) ψ' h' (v (φ l))) atTop (𝓝 γ) ∧
      (∀ m B : ℕ, 0 < m → 64 ≤ B → (∃ b : ℕ, B = 2 ^ b) →
        Tendsto (fun l => firstWindowAverage H.1 m B (N (φ l)) (v (φ l)))
          atTop (𝓝 (L m B))) ∧
      PrefixLimits α (v ∘ φ) (fun l j => H.2.2.2.2.1 (φ l) j) (N ∘ φ) M ∧
      (∀ t : ℝ, 0 < t →
        (M t : Measure (Record k)).map (fun y => (time y, y.2.1, y.2.2.1)) =
          (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioc 0 t)).prod
            (ProfiniteInt.haar.prod (phaseLaw k))) ∧
      (∀ t : ℝ, 0 < t → ∀ s : ℝ, (M t : Measure (Record k)) {y | time y = s} = 0) ∧
      (∀ s t : ℝ, 0 < s → s ≤ t →
        (M t : Measure (Record k)) {y | time y ≤ s} = ENNReal.ofReal (s / t)) ∧
      (∫ y, periodicResidueWeight ψ' y.2.1 *
        ∏ j, conj (y.2.2.1 j : ℂ) * shiftedReading j (h' j) y
        ∂(M (1 / 4) : Measure (Record k))) = γ ∧
      (∀ m B : ℕ, 0 < m → 64 ≤ B → (∃ b : ℕ, B = 2 ^ b) →
        (∫ y, ACubeDataSpec.blockGowersValue k m (fun b => shiftedReading i b y)
          ∂(M (B : ℝ) : Measure (Record k))) = L m B)

end
end ArithmeticShiftLaws.DAffineExtractionSpec
