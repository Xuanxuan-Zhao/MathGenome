import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactLimits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BadPrimes
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Prediction

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ComplexShiftLimits.FinitePhaseSpec

open ShiftSpec ResidueSpec ApproximationSpec PhaseModelSpec RadialSpec ComplexModelSpec
open PredictionSpec ComplexAsMaskSpec EntropySpec

noncomputable section

def badPrimes (f : Positive → ℂ) : Set Nat.Primes :=
  {p | f ⟨p.val, p.property.pos⟩ = 0}

/-- The completely multiplicative phase with the original prime phases on good
primes and value one on bad primes. Values at composite arguments are obtained
by complete multiplicativity. -/
def phaseExtension (f : Positive → ℂ) : Phase := by
  classical
  exact ofPrimeValues fun n =>
    if hn : 0 < n then
      let z := f ⟨n, hn⟩
      if hz : z = 0 then 1 else
        ⟨z / (‖z‖ : ℂ), by
          change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
            div_self (norm_ne_zero_iff.mpr hz)]⟩
    else 1

open Classical in
/-- Reciprocal mass of the exceptional primes for a candidate power. -/
def ExceptionalPower (g : Phase) (k : ℕ) : Prop :=
  ∃ χ : ModelCharacter,
    Summable (fun p : Nat.Primes =>
      if g p.val ^ k ≠ characterStar χ p.val then (p.val : ℝ)⁻¹ else 0)

def rootsOfUnityStatement : Prop :=
  ∀ f : Positive → ℂ, IsCompletelyMultiplicative f → (Set.range f).Finite →
    ∃ k : Positive, ∀ n, f n ≠ 0 → f n ^ (k : ℕ) = 1

def zeroLimitStatement : Prop :=
  ∀ f : Positive → ℂ, IsCompletelyMultiplicative f →
    ((∀ n, f n = 0) ∨ BadPrimesSpec.DivergentBadPrimes f) →
    IsFullShiftLimit (extend f) (complexModelLaw .zero) ∧
      processEntropy (complexModelLaw .zero) = 0

/-- Full convergence in the summable-erasure case, with its arithmetic index
and the conditional laws for the same radial and phase model. -/
def nonzeroLimitStatement : Prop :=
  ∀ f : Positive → ℂ, IsCompletelyMultiplicative f → (Set.range f).Finite →
    (∃ n, f n ≠ 0) →
    (Summable fun p : badPrimes f => (p.val.val : ℝ)⁻¹) →
    let B := badPrimes f
    let a : RadialLogWeights B := fun _ => 0
    let g := phaseExtension f
    ∃ (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle),
      exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) ∧
      IsLeast {k : ℕ | 0 < k ∧ ExceptionalPower g k} (e : ℕ) ∧
      IsExactPretence (g ^ (e : ℕ)) χ w 0 ∧
      Tendsto (centreRotation w) atTop (𝓝 η) ∧
      (∀ (N : ℕ → Positive), Tendsto (fun j => (N j : ℕ)) atTop atTop →
        IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N
          (phaseModelMarkedLaw (.fixed e χ w 0 η))) ∧
      let ν := complexModelLaw (.nonzero B a 0 (.fixed e χ w 0 η))
      IsFullShiftLimit (extend f) ν ∧
      0 < radialDensity B ∧
      RootedPrediction B a 0 χ w e fixedNoise (.fixed 0 η) ν ∧
      processEntropy ν =
        ENNReal.ofReal (radialDensity B) * ENNReal.ofReal (Real.logb 2 (e : ℕ)) ∧
      ∀ (x : Path ((ProfiniteInt × Circle) × ℂ)) (h : ℤ),
        translate h (x 0).1.1 ∈ radialLiveSet B →
        ∃ v : Fin (e : ℕ) → ℂ, Function.Injective v ∧ (∀ i, v i ≠ 0) ∧
          (rootedK B a 0 χ w e fixedNoise x h : Measure ℂ) =
            (uniformOn (Set.univ : Set (Fin (e : ℕ)))).map v

/-- The full convergence assertion through all cutoffs, including the zero cases. -/
def fullConvergenceStatement : Prop :=
  ∀ f : Positive → ℂ, IsCompletelyMultiplicative f → (Set.range f).Finite →
    ∃ ν, IsFullShiftLimit (extend f) ν

end
end ComplexShiftLimits.FinitePhaseSpec
