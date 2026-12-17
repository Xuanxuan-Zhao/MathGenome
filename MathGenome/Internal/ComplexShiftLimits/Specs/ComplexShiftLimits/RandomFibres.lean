import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExceptionalPairs
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.RandomFibresSpec

open ShiftSpec NoiseSpec LatticeSpec LatticeKernelSpec ResidueSpec

noncomputable section

variable {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
variable (b : Module.Basis (Fin m) ℤ Λ)

/-- An independent Haar tag in the kernel for each prime. -/
abbrev PrimeTags := Nat.Primes → torusKernel b

def primeTagMeasure : Measure (PrimeTags b) :=
  Measure.infinitePi fun _ => (torusKernelHaar b : Measure (torusKernel b))

/-- Lift each prime value by a Haar tag and extend completely multiplicatively. -/
def primeLift (F : Positive → Torus m) (e : PrimeTags b) (n : Positive) : Torus s :=
  fun i => (ofPrimeValues fun p =>
    if hp : p.Prime then
      (torusSection b (F ⟨p, hp.pos⟩) * (e ⟨p, hp⟩ : Torus s)) i
    else 1) (n : ℕ)

def weightedAverage (f : Positive → Torus s) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (w : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, LatticeLiftSpec.wordCharacter H v
    (ShiftLimits.ProcessSpec.shiftedRow (extend f) n) * w n) / (N : ℂ)

/-- A rational position cut inside a congruence class. -/
def residuePositionWeight (q : Positive) (a : ZMod q.val) (t : ℚ) (N n : ℕ) : ℂ :=
  if (n : ZMod q.val) = a ∧ (n : ℝ) / (N : ℝ) ≤ (t : ℝ) then 1 else 0

/-- Lift the word in a marked law by independent Haar tags, leaving its two marks
shared with the projected word. -/
def markedLift (W : MarkedLaw (Torus m)) : MarkedLaw (Torus s) :=
  let tags := ShiftLimits.ProcessSpec.iid (torusKernelHaar b)
  ProbabilityMeasure.map (⟨(W : Measure _).prod (tags : Measure _), inferInstance⟩ :
    ProbabilityMeasure ((ProfiniteInt × ℝ × Path (Torus m)) × Path (torusKernel b)))
    (fun p => (p.1.1, p.1.2.1, fun h => torusSection b (p.1.2.2 h) * (p.2 h : Torus s)))

def primeLiftProjectionStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (F : Positive → Torus m), IsCompletelyMultiplicative F →
    ∀ e : PrimeTags b,
      IsCompletelyMultiplicative (primeLift b F e) ∧
      ∀ n, torusProjection b (primeLift b F e n) = F n

def primeLiftCancellationStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (F : Positive → Torus m) (weights : Set (ℕ → ℂ)), weights.Countable →
    (∀ w ∈ weights, ∀ n, ‖w n‖ ≤ 1) →
    ∀ᵐ e ∂primeTagMeasure b, ∀ (H : Finset ℤ) (v : ℤ → ExponentVector s),
      (∃ h ∈ H, v h ∉ Λ) →
      (∀ w ∈ weights, Tendsto (weightedAverage (primeLift b F e) H v w) atTop (𝓝 0)) ∧
      (∀ (q : Positive) (a : ZMod q.val) (t : ℚ),
        Tendsto (fun N => weightedAverage (primeLift b F e) H v
          (residuePositionWeight q a t N) N) atTop (𝓝 0))

def primeLiftMarkedConvergenceStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (F : Positive → Torus m) (N : ℕ → Positive) (W : MarkedLaw (Torus m)),
    IsCompletelyMultiplicative F → IsMarkedShiftLimitAlong (fun _ => extend F) N W →
    ∀ᵐ e ∂primeTagMeasure b,
      IsMarkedShiftLimitAlong (fun _ => extend (primeLift b F e)) N (markedLift b W)

abbrev primeTagMeasureType := type_of% @primeTagMeasure
abbrev primeLiftType := type_of% @primeLift
abbrev markedLiftType := type_of% @markedLift

end

end ComplexShiftLimits.RandomFibresSpec
