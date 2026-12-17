import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace ComplexShiftLimits.Companion.ArrayLimitTestsSpec

open OrdinaryV89 (ArithmeticSequence K ProfiniteInt)
open OrdinaryV89.AffineRecords (Record PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.CodingModelSpec (Cutoff)
open ArrayDataSpec (PeriodicWeight TransferHypotheses ArrayHypothesis firstSite
  firstWindowAverage weightAt weightedCorrelation)
open ArrayRecordsSpec (PrefixLimits multiplierFactors)
open ArrayProjectionSpec (shiftedReading)

noncomputable section

/-- Read the periodic word from the profinite residue at its period. -/
def periodicResidueWeight {d : ℕ+} (ψ : PeriodicWeight d) (z : ProfiniteInt) : ℂ :=
  letI : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  weightAt ψ ((ProfiniteInt.residue d z).val : ℤ)

/-- The equality of prefix laws under decoding and inclusion into compact records. -/
def DecodesPrefixes {k : ℕ} {α : Fin k → ShiftSpec.Phase} {hk : 2 ≤ k}
    (e : K ≃ᵐ Circle) (A : Model (multiplierFactors hk α))
    (M : ℝ → ProbabilityMeasure (Record k)) : Prop :=
  ∀ t : Cutoff, Measure.map (Subtype.val ∘ DiskCodesSpec.decode e) (A.prefixModel.M t) =
    (M t.val : Measure (Record k))

/-- The original weighted correlation survives in the decoded quarter-prefix law. -/
def correlationStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (h : Fin k → ℤ) (ψ : PeriodicWeight d) (H : TransferHypotheses N h v α)
    (M : ℝ → ProbabilityMeasure (Record k)),
    h (firstSite H.1) = 0 →
    PrefixLimits α v H.2.2.2.2.1 N M →
    ∀ (e : K ≃ᵐ Circle) (A : Model (multiplierFactors H.1 α)),
    DecodesPrefixes e A M →
    ∀ γ : ℂ, Tendsto (fun l => weightedCorrelation (N l) ψ h (v l)) atTop (𝓝 γ) →
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => periodicResidueWeight ψ (A.prefixModel.z y) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedReading e A j (h j) y) = γ

/-- Each fixed window statistic converges to the expectation of the decoded word norm. -/
def windowStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (H : ArrayHypothesis N v α) (M : ℝ → ProbabilityMeasure (Record k)),
    PrefixLimits α v H.2.2.1 N M →
    ∀ (e : K ≃ᵐ Circle) (A : Model (multiplierFactors hk α)),
    DecodesPrefixes e A M →
    ∀ (m B : ℕ), 1 ≤ m → (hB : 64 ≤ B) → (∃ b : ℕ, B = 2 ^ b) →
    Tendsto (fun l => firstWindowAverage hk m B (N l) (v l)) atTop
      (𝓝 (A.prefixModel.toPrefixData.expectation ⟨(B : ℝ), Nat.cast_pos.mpr (by omega)⟩
        (fun y => CubeWindowsSpec.blockGowersValue k m
          (fun i => shiftedReading e A (firstSite hk) i y))))

end

end ComplexShiftLimits.Companion.ArrayLimitTestsSpec
