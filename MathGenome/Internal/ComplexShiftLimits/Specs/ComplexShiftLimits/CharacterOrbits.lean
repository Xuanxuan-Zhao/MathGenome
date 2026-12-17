import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueFourier
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FourierTests
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Prod

open MeasureTheory
open scoped BigOperators ComplexInnerProductSpace

namespace ComplexShiftLimits.CharacterOrbitsSpec
open ResidueFourierSpec
noncomputable section

abbrev LowerIndex {m : ℕ} (k : Fin m → ℕ) := Σ i, Fin (k i)
abbrev Lower {m : ℕ} (k : Fin m → ℕ) := LowerIndex k → Circle
abbrev Exponent {m : ℕ} (k : Fin m → ℕ) := LowerIndex k → ℤ
abbrev Background (d : Depth) {m : ℕ} (k : Fin m → ℕ) := Residues d × Lower k
abbrev Mode (d : Depth) {m : ℕ} (k : Fin m → ℕ) := Character d × Exponent k

abbrev circleMeasure : Measure Circle := ShiftLimits.ProcessSpec.circleHaar.toMeasure

def backgroundMeasure (d : Depth) {m : ℕ} (k : Fin m → ℕ) :
    Measure (Background d k) :=
  (haar d).prod (Measure.pi fun _ : LowerIndex k => circleMeasure)

/-- The full binomial vector in one entry, including the prescribed top. -/
def coefficients {m : ℕ} {k : Fin m → ℕ} (T : Fin m → Circle) (A : Lower k)
    (i : Fin m) (j : Fin (k i + 1)) : Circle :=
  if h : j.val < k i then A ⟨i, ⟨j.val, h⟩⟩ else T i

/-- Translation by one on all lower binomial coefficients and on the residues. -/
def backgroundShift {d : Depth} {m : ℕ} {k : Fin m → ℕ} (T : Fin m → Circle)
    (x : Background d k) : Background d k :=
  (x.1 + allOnes d, fun j => x.2 j * coefficients T x.2 j.1 j.2.succ)

def modeFunction {d : Depth} {m : ℕ} {k : Fin m → ℕ} (v : Mode d k)
    (x : Background d k) : Circle :=
  v.1.val x.1 * ∏ j, x.2 j ^ v.2 j

/-- The exponent of the penultimate coefficient, with zero in degree zero. -/
def penultimateExponent {m : ℕ} {k : Fin m → ℕ} (a : Exponent k) (i : Fin m) : ℤ :=
  if h : 0 < k i then a ⟨i, ⟨k i - 1, by omega⟩⟩ else 0

def multiplier {d : Depth} {m : ℕ} {k : Fin m → ℕ} (T : Fin m → Circle)
    (v : Mode d k) : Circle :=
  v.1.val (allOnes d) * ∏ i, T i ^ penultimateExponent v.2 i

/-- A fixed exponent uses only penultimate coefficients. -/
def Penultimate {m : ℕ} {k : Fin m → ℕ} (a : Exponent k) : Prop :=
  ∀ j : LowerIndex k, j.2.val + 1 < k j.1 → a j = 0

def advance {m : ℕ} {k : Fin m → ℕ} (a : Exponent k) : Exponent k :=
  fun j => a j + if h : 0 < j.2.val then a ⟨j.1, ⟨j.2.val - 1, by omega⟩⟩ else 0

def advanceMode {d : Depth} {m : ℕ} {k : Fin m → ℕ} (v : Mode d k) : Mode d k :=
  (v.1, advance v.2)

/-- Every nonzero integral combination on the positive-degree entries is nontorsion. -/
def IndependentTops {m : ℕ} (k : Fin m → ℕ) (T : Fin m → Circle) : Prop :=
  ∀ b : Fin m → ℤ, (∀ i, k i = 0 → b i = 0) → b ≠ 0 →
    ∀ n : ℕ, 0 < n → (∏ i, T i ^ b i) ^ n ≠ 1

def shiftFormulaStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ) (T : Fin m → Circle) (x : Background d k),
    (∀ i, ShiftSpec.shift (TopCoordinatesSpec.binomialPhase (coefficients T x.2 i)) =
      TopCoordinatesSpec.binomialPhase (coefficients T (backgroundShift T x).2 i)) ∧
    ∀ v : Mode d k, modeFunction v (backgroundShift T x) =
      multiplier T v * modeFunction (advanceMode v) x

def exponentOrbitsStatement : Prop :=
  ∀ (m : ℕ) (k : Fin m → ℕ),
    Function.Bijective (advance (k := k)) ∧
    ∀ a : Exponent k,
      (Penultimate a ↔ advance a = a) ∧
      (¬ Penultimate a → Function.Injective (fun n : ℕ => advance^[n] a))

def stationaryStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ) (T : Fin m → Circle),
    MeasurePreserving (backgroundShift (d := d) (k := k) T)
      (backgroundMeasure d k) (backgroundMeasure d k) ∧
    ∃ e : Background d k ≃ᵐ Background d k, ⇑e = backgroundShift T

def basisStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ),
    ∃ b : HilbertBasis (Mode d k) ℂ (Lp ℂ 2 (backgroundMeasure d k)),
      ∀ v, (b v : Background d k → ℂ) =ᵐ[backgroundMeasure d k]
        fun x => (modeFunction v x : ℂ)

def fixedOrbitsStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ) (T : Fin m → Circle),
    ∃ (h : MeasurePreserving (backgroundShift (d := d) (k := k) T)
              (backgroundMeasure d k) (backgroundMeasure d k))
      (b : HilbertBasis (Mode d k) ℂ (Lp ℂ 2 (backgroundMeasure d k))),
      (∀ v, (b v : Background d k → ℂ) =ᵐ[backgroundMeasure d k]
        fun x => (modeFunction v x : ℂ)) ∧
      let U := Lp.compMeasurePreservingₗᵢ ℂ _ h (E := ℂ) (p := 2)
      ∀ v, U (b v) = (multiplier T v : ℂ) • b (advanceMode v) ∧
        (¬ Penultimate v.2 → Orthonormal ℂ (fun n : ℕ => U^[n] (b v)))

def distinctMultipliersStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ) (T : Fin m → Circle), IndependentTops k T →
    Function.Injective (fun v : {v : Mode d k // Penultimate v.2} => multiplier T v.val)

def eigenfunctionsStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ) (T : Fin m → Circle), IndependentTops k T →
    ∀ (f : Lp ℂ 2 (backgroundMeasure d k)) (lam : Circle), f ≠ 0 →
      (((fun x => f (backgroundShift T x)) =ᵐ[backgroundMeasure d k] fun x => (lam : ℂ) * f x) ↔
      ∃ v : Mode d k, Penultimate v.2 ∧ multiplier T v = lam ∧
        ∃ c : ℂ, c ≠ 0 ∧ f =ᵐ[backgroundMeasure d k] fun x => c * (modeFunction v x : ℂ))

def ergodicStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ) (T : Fin m → Circle), IndependentTops k T →
    Ergodic (backgroundShift (d := d) T) (backgroundMeasure d k)

abbrev Top {m : ℕ} := Fin m → Circle

def randomMeasure (d : Depth) {m : ℕ} (k : Fin m → ℕ) (ν : Measure (Top (m := m))) :
    Measure (Top (m := m) × Background d k) :=
  ν.prod (backgroundMeasure d k)

def randomShift {d : Depth} {m : ℕ} {k : Fin m → ℕ} (x : Top (m := m) × Background d k) :
    Top (m := m) × Background d k :=
  (x.1, backgroundShift x.1 x.2)

/-- Orthogonal fibre expansion, with arbitrary square-integrable coefficients of the fixed tops. -/
def randomOrbitsStatement : Prop :=
  ∀ (d : Depth) (m : ℕ) (k : Fin m → ℕ) (ν : Measure (Top (m := m))) [IsProbabilityMeasure ν],
    ∃ (h : MeasurePreserving (randomShift (d := d) (k := k)) (randomMeasure d k ν)
             (randomMeasure d k ν))
      (J : Mode d k → Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (randomMeasure d k ν)),
      (∀ v g, (J v g : Top (m := m) × Background d k → ℂ) =ᵐ[randomMeasure d k ν]
        fun x => g x.1 * (modeFunction v x.2 : ℂ)) ∧
      OrthogonalFamily ℂ (fun _ : Mode d k => Lp ℂ 2 ν) J ∧
      (∀ f : Lp ℂ 2 (randomMeasure d k ν),
        ∃ c : Mode d k → Lp ℂ 2 ν,
          (∀ v, (c v : Top (m := m) → ℂ) =ᵐ[ν] fun T =>
            ∫ x, star (modeFunction v x : ℂ) * f (T, x) ∂backgroundMeasure d k) ∧
          HasSum (fun v => J v (c v)) f ∧ (∑' v, ‖c v‖ ^ 2) = ‖f‖ ^ 2) ∧
      ∀ v g, ∃ g' : Lp ℂ 2 ν,
        (g' : Top (m := m) → ℂ) =ᵐ[ν] (fun T => (multiplier T v : ℂ) * g T) ∧
        Lp.compMeasurePreserving randomShift h (J v g) = J (advanceMode v) g'

end
end ComplexShiftLimits.CharacterOrbitsSpec
