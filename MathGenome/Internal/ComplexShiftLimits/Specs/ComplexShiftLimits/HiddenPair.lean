import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RandomRoots
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopMoments

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.HiddenPairSpec

open ShiftSpec (Positive Path ProcessLaw empiricalLaw IsFullShiftLimit
  IsOrdinaryShiftLimitAlong cutoffClusterSet)
open ShiftLimits.ProcessSpec (iid circleHaar shift)

noncomputable section

abbrev haarWord : ProcessLaw Circle := iid circleHaar

def primeRow (x : ℕ → Circle) : Path Circle :=
  (ShiftSpec.ofPrimeValues x).circleExtend

def twistRow : Path Circle := (ShiftSpec.twist 1).circleExtend

def twistedRow (x : ℕ → Circle) : Path Circle :=
  fun h => primeRow x h * twistRow h

def pairValue (x : ℕ → Circle) (n : Positive) : Circle × Circle :=
  (ShiftSpec.ofPrimeValues x (n : ℕ),
    ShiftSpec.ofPrimeValues x (n : ℕ) * ShiftSpec.twist 1 (n : ℕ))

def independentInput : ProbabilityMeasure (Path Circle × ℝ) :=
  ⟨(haarWord : Measure (Path Circle)).prod (TopMomentsSpec.uniformUnit : Measure ℝ),
    inferInstance⟩

/-- The two coordinates share the same iid word. The position is drawn once,
independently of that word, and used at every site. -/
def limitLaw (η : Circle) : ProcessLaw (Circle × Circle) :=
  independentInput.map fun p h =>
    (p.1 h, p.1 h * TopMomentsSpec.fixedTop η 1 p.2)

def quotientPath (w : Path (Circle × Circle)) : Path Circle :=
  fun h => (w h).2 / (w h).1

def centreStatement : Prop :=
  cutoffClusterSet (fun N : Positive => ShiftSpec.twist 1 (N : ℕ)) = Set.univ

def quotientValueStatement : Prop :=
  ∀ (x : ℕ → Circle) (n : Positive),
    (pairValue x n).2 / (pairValue x n).1 = ShiftSpec.twist 1 (n : ℕ)

def quotientStatement : Prop :=
  ∀ η : Circle,
    (limitLaw η).map quotientPath =
      (TopMomentsSpec.fixedTopLaw η 1).map (fun z _ => z) ∧
    (∀ᵐ w ∂(limitLaw η : Measure (Path (Circle × Circle))),
      shift (quotientPath w) = quotientPath w) ∧
    (∫ w, (quotientPath w 0 : ℂ) ∂(limitLaw η : Measure (Path (Circle × Circle)))) =
      (η : ℂ) / (1 + Complex.I)

def hiddenPairStatement : Prop :=
  ∀ᵐ x ∂RandomRootsSpec.law none,
    IsFullShiftLimit (primeRow x) haarWord ∧
    IsFullShiftLimit (twistedRow x) haarWord ∧
    (∀ (N : ℕ → Positive) (η : Circle),
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => ShiftSpec.twist 1 (N j : ℕ)) atTop (𝓝 η) →
      IsOrdinaryShiftLimitAlong (pairValue x) N (limitLaw η) ∧
      Tendsto (fun j => (empiricalLaw (ShiftSpec.extend (pairValue x)) (N j)).map quotientPath)
        atTop (𝓝 ((TopMomentsSpec.fixedTopLaw η 1).map (fun z _ => z)))) ∧
    ¬ ∃ μ : ProcessLaw (Circle × Circle), IsFullShiftLimit (ShiftSpec.extend (pairValue x)) μ

end
end ComplexShiftLimits.HiddenPairSpec
