import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.RandomRootsSpec

noncomputable section

/-- The finite-root model, or the Haar model when the parameter is absent. -/
abbrev Model := Option (ℕ+ × ShiftSpec.Phase)

/-- The independent prime choices. Composite indices are padded by the identity. -/
def primeLaw (d : Model) (p : ℕ) : Measure Circle :=
  if p.Prime then
    match d with
    | some (r, F) => NoiseSpec.rootKernel r (F p)
    | none => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)
  else Measure.dirac 1

instance (d : Model) (p : ℕ) : IsProbabilityMeasure (primeLaw d p) := by
  unfold primeLaw
  split
  · cases d with
    | none => exact (ShiftLimits.ProcessSpec.circleHaar).2
    | some rf => exact inferInstanceAs (IsProbabilityMeasure (NoiseSpec.rootKernel rf.1 (rf.2 p)))
  · infer_instance

def law (d : Model) : Measure (ℕ → Circle) :=
  Measure.infinitePi (primeLaw d)

def Exceptional (d : Model) (k : ℤ) : Prop :=
  match d with
  | some (r, _) => ¬ ((r : ℕ) : ℤ) ∣ k
  | none => k ≠ 0

/-- All deterministic weights are evaluated on the prefix of the same cutoff. -/
def average (H : Finset ℤ) (a : H → ℤ) (w : ℕ → ℂ)
    (N : ℕ) (x : ℕ → Circle) : ℂ :=
  ShiftLimits.Phase.mean N fun n =>
    w n * ∏ h : H, ((ShiftSpec.ofPrimeValues x).circleExtend ((n : ℤ) + h.val) : ℂ) ^ a h

/-- The constant is independent of the cutoff and the one-bounded row of weights. -/
def secondMoment : Prop :=
  ∀ (d : Model) (H : Finset ℤ) (a : H → ℤ), (∃ h, Exceptional d (a h)) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 0 < N → ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
        (∫ x, ‖average H a w N x‖ ^ 2 ∂law d) ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ) + ε)

/-- For a prescribed countable family, one event works for all signed-shift tests. -/
def cancellation : Prop :=
  ∀ (d : Model) (B : Set (ℕ → ℂ)), B.Countable →
    (∀ w ∈ B, ∀ n, ‖w n‖ ≤ 1) →
    ∀ᵐ x ∂law d, ∀ (H : Finset ℤ) (a : H → ℤ), (∃ h, Exceptional d (a h)) →
      ∀ w ∈ B, Tendsto (fun N => average H a w N x) atTop (𝓝 0)

/-- A residue indicator and a rational interval in the rescaled position.
Each endpoint can be open or closed. -/
def intervalWeight (q c : ℕ) (l u : ℚ) (leftClosed rightClosed : Bool) (N n : ℕ) : ℂ :=
  let t := (n : ℝ) / (N : ℝ)
  if n % q = c % q ∧
      (if leftClosed then (l : ℝ) ≤ t else (l : ℝ) < t) ∧
      (if rightClosed then t ≤ (u : ℝ) else t < (u : ℝ))
  then 1 else 0

def intervalCancellation : Prop :=
  ∀ d : Model, ∀ᵐ x ∂law d, ∀ (H : Finset ℤ) (a : H → ℤ), (∃ h, Exceptional d (a h)) →
    ∀ (q c : ℕ), 0 < q → ∀ (l u : ℚ) (leftClosed rightClosed : Bool),
      Tendsto (fun N => average H a (intervalWeight q c l u leftClosed rightClosed N) N x)
        atTop (𝓝 0)

end

end ComplexShiftLimits.RandomRootsSpec
