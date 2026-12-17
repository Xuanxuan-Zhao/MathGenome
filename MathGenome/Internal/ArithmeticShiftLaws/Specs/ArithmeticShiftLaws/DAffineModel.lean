import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace ArithmeticShiftLaws.DAffineModelSpec

open OrdinaryV89 (ArithmeticSequence K ProfiniteInt)
open OrdinaryV89.AffineRecords (centralReading)
open OrdinaryV89.CodingModelSpec (Cutoff PrefixModel)
open ComplexShiftLimits.Companion
open DAffineDataSpec (Model Record PositiveRecord PrefixLimits Presentation multiplierFactors
  shift shiftBy dilate reverseDilation time DecodesPrefixes periodicResidueWeight shiftedReading)
open AArrayDataSpec (ArrayHypothesis TransferHypotheses PeriodicWeight firstSite
  weightedCorrelation firstWindowAverage)
open CoreSpec (CompletePhase)

noncomputable section

def shiftCoordinatesStatement : Prop :=
  ∀ (k : ℕ) (i : ℤ) (y : Record k),
    time (shiftBy i y) = time y ∧
    (shiftBy i y).2.1 = y.2.1 + (i : ProfiniteInt) ∧
    (shiftBy i y).2.2.1 = y.2.2.1 ∧
    ∀ j a b, (shiftBy i y).2.2.2 j a b = y.2.2.2 j a (b + (a : ℕ) * i)

def dilationCoordinatesStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → CompletePhase) (c : ℕ+) (y : PositiveRecord k),
    time (dilate hk α c y.val) = (c : ℝ) * time y.val ∧
    (dilate hk α c y.val).2.1 = (c : ℕ) * y.val.2.1 ∧
    (∀ j, ((dilate hk α c y.val).2.2.1 j : ℂ) =
      conj (α j (c : ℕ) : ℂ) * (y.val.2.2.1 j : ℂ)) ∧
    ∀ j a b, (dilate hk α c y.val).2.2.2 j a b = y.val.2.2.2 j (a * c) b

def reverseCoordinatesStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → CompletePhase) (c : ℕ+)
    (y : PositiveRecord k),
    letI : NeZero (c : ℕ) := ⟨c.ne_zero⟩
    ProfiniteInt.Divides (c : ℕ) y.val.2.1 →
    let r := reverseDilation hk α c y.val
    time r = time y.val / (c : ℝ) ∧
    (c : ℕ) * r.2.1 = y.val.2.1 ∧
    (∀ j, r.2.2.1 j = α j (c : ℕ) * y.val.2.2.1 j) ∧
    ∀ j a b, r.2.2.2 j a b = y.val.2.2.2 j a ((c : ℕ) * b)

/-- The disk model and its coded presentation for the very same family of prefix laws.
The prefix-model fields include the action relations, conditional dilation law, and
both almost-everywhere inverse identities. -/
def modelStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → CompletePhase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (H : ArrayHypothesis N v α) (M : ℝ → ProbabilityMeasure (Record k)),
    PrefixLimits α v H.2.2.1 N M →
    ∃ (P : PrefixModel (PositiveRecord k)) (e : K ≃ᵐ Circle)
      (A : Model (multiplierFactors hk α)),
      (∀ t : Cutoff, Measure.map Subtype.val (P.M t) = (M t.val : Measure (Record k))) ∧
      (∀ y, P.u y = time y.val ∧ P.z y = y.val.2.1) ∧
      (∀ y, (P.S y).val = shift y.val ∧ (P.S.symm y).val = shiftBy (-1) y.val) ∧
      (∀ c y, (P.D c y).val = dilate hk α c y.val) ∧
      (∀ c (y : P.phase c), ((P.dilationInverse c).R y).val =
        reverseDilation hk α c y.val.val) ∧
      (let ν := P.toPrefixData.reference
       Measure.map P.S ν ≪ ν ∧ Measure.map P.S.symm ν ≪ ν ∧
         ∀ c : ℕ+, Measure.map (P.D c) ν ≪ ν ∧
           Measure.map (P.dilationInverse c).R (ν.comap Subtype.val) ≪ ν) ∧
      (∀ᵐ y ∂P.toPrefixData.reference,
        (∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
          y.val.2.2.2 j (a * c) ((c : ℕ) * b) = y.val.2.2.2 j a b) ∧
        ∀ (j : Fin k) (c : ℕ+), centralReading j (P.D c y).val = centralReading j y.val) ∧
      (∀ c : ℕ+, Measure.map (P.D c) (DAffineDataSpec.raw P.toPrefixData) =
        (DAffineDataSpec.raw P.toPrefixData).restrict (P.phase c)) ∧
      Presentation e P A ∧ DecodesPrefixes e A M

def correlationStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (α : Fin k → CompletePhase)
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

def windowStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → CompletePhase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (H : ArrayHypothesis N v α) (M : ℝ → ProbabilityMeasure (Record k)),
    PrefixLimits α v H.2.2.1 N M →
    ∀ (e : K ≃ᵐ Circle) (A : Model (multiplierFactors hk α)),
    DecodesPrefixes e A M →
    ∀ (m B : ℕ), 1 ≤ m → (hB : 64 ≤ B) → (∃ b : ℕ, B = 2 ^ b) →
      Tendsto (fun l => firstWindowAverage hk m B (N l) (v l)) atTop
        (𝓝 (A.prefixModel.toPrefixData.expectation ⟨(B : ℝ), Nat.cast_pos.mpr (by omega)⟩
          (fun y => ACubeDataSpec.blockGowersValue k m
            (fun i => shiftedReading e A (firstSite hk) i y))))

end

end ArithmeticShiftLaws.DAffineModelSpec
