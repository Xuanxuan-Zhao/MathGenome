import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OddBits
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import Mathlib.MeasureTheory.Measure.DiracProba

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.DilatedReadingsSpec

open ShiftLimits.ProcessSpec (Path ProcessLaw iid uniformPrefix shiftedRow)

noncomputable section

abbrev MarkedBits := Fin 2 × Path Bool

def cutoff (N : ℕ) : ℕ+ := ⟨N + 1, Nat.succ_pos _⟩

def parity (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

def fairCoin : ProbabilityMeasure Bool :=
  ⟨bernoulliMeasure true false ⟨1 / 2, by norm_num⟩, inferInstance⟩

def iidBits : ProcessLaw Bool := iid fairCoin

def fairParity : ProbabilityMeasure (Fin 2) :=
  ⟨bernoulliMeasure 0 1 ⟨1 / 2, by norm_num⟩, inferInstance⟩

def markedBits (p : ProbabilityMeasure (Fin 2)) : ProbabilityMeasure MarkedBits :=
  ⟨(p : Measure (Fin 2)).prod (iidBits : Measure (Path Bool)), inferInstance⟩

/-- Sample a positive centre uniformly and apply an observation to it. -/
def sampledLaw {E : Type*} [MeasurableSpace E] (read : ℕ → E) (N : ℕ) :
    ProbabilityMeasure E :=
  (uniformPrefix (cutoff N)).map read

/-- Stride one uses the whole prefix. Stride two uses the even centres in the
prefix of twice the size, with the uniform conditional law on those centres. -/
def markedSample (a : ℕ) (d : Bool) (f : ℕ → Bool) (N : ℕ) :
    ProbabilityMeasure MarkedBits :=
  sampledLaw (fun n => (parity (a * n),
    shiftedRow (CoreSpec.signedExtension d f) (a * n))) N

def halfReading (f : ℕ → Bool) (n : ℕ) : Bool :=
  if 2 ∣ n then f (n / 2) else false

def liftedSample (a : ℕ) (d e : Bool) (f : ℕ → Bool) (N : ℕ) : ProcessLaw (Bool × Bool) :=
  sampledLaw (fun n => shiftedRow
    (CoreSpec.signedExtension (d, e) (fun m => (f m, halfReading f m))) (a * n)) N

def liftedBits (s : ℤ) (x : MarkedBits) (j : ℤ) : Bool × Bool :=
  (x.2 j, if (j + (x.1.val : ℤ)) % 2 = 0 then x.2 (j + s) else false)

def bothTrue (μ : ProcessLaw (Bool × Bool)) : ℝ≥0∞ :=
  (μ : Measure (Path (Bool × Bool))) {x | x 0 = (true, true)}

def doubledSample (f : ℕ → Bool) (N : ℕ) : ProbabilityMeasure (Bool × Bool) :=
  sampledLaw (fun n => (f n, f (2 * n))) N

def independentPair : ProbabilityMeasure (Bool × Bool) :=
  ⟨(fairCoin : Measure Bool).prod (fairCoin : Measure Bool), inferInstance⟩

def diagonalPair : ProbabilityMeasure (Bool × Bool) := fairCoin.map (fun b => (b, b))

def dilatedReadingsStatement : Prop :=
  ∀ first second : Bool, ∃ ξ : OddBitsSpec.BitLabels, ∃ b c : ℕ → Bool,
    b = OddBitsSpec.oddBitSequence first second ξ ∧
    (∀ n, 0 < n → c n = b (n + 2)) ∧
    (∀ d : Bool,
      Tendsto (markedSample 1 d b) atTop (𝓝 (markedBits fairParity)) ∧
      Tendsto (markedSample 1 d c) atTop (𝓝 (markedBits fairParity)) ∧
      Tendsto (fun N => ShiftLawSpec.ordinaryEmpiricalLaw d b (cutoff N)) atTop (𝓝 iidBits) ∧
      Tendsto (fun N => ShiftLawSpec.ordinaryEmpiricalLaw d c (cutoff N)) atTop (𝓝 iidBits)) ∧
    (∀ d e : Bool,
      Tendsto (liftedSample 1 d e b) atTop (𝓝 ((markedBits fairParity).map (liftedBits (-2)))) ∧
      Tendsto (liftedSample 1 d e c) atTop (𝓝 ((markedBits fairParity).map (liftedBits 0)))) ∧
    (∀ d e : Bool,
      Tendsto (fun N => bothTrue (liftedSample 1 d e b N)) atTop (𝓝 (1 / 8)) ∧
      Tendsto (fun N => bothTrue (liftedSample 1 d e c N)) atTop (𝓝 (1 / 4))) ∧
    bothTrue ((markedBits fairParity).map (liftedBits (-2))) = 1 / 8 ∧
    bothTrue ((markedBits fairParity).map (liftedBits 0)) = 1 / 4 ∧
    (markedBits fairParity).map (liftedBits (-2)) ≠ (markedBits fairParity).map (liftedBits 0) ∧
    Tendsto (doubledSample b) atTop (𝓝 independentPair) ∧
    Tendsto (doubledSample c) atTop (𝓝 diagonalPair)

end
end ArithmeticShiftLaws.DilatedReadingsSpec
