import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTests
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter MeasureTheory OrdinaryV89
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.CRowDataSpecs

noncomputable section

universe u

abbrev longLengthType := ℕ → ℕ → ℕ
/-- The number of positions in the long interval, with arguments `P, N`. -/
def longLengthValue : longLengthType := fun P N => N * P

abbrev longLawType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : CodingModelSpec.PrefixModel Ω} {N : ℕ+},
    BCodingDataSpecs.blockValue A N → ℕ+ → Measure Ω

/-- The long prefix law `M_{PT}` for a block with cutoff `T`. -/
def longLawValue : longLawType := by
  intro Ω m A N D P
  exact A.M (BPrefixModelSpecs.scaleCutoffValue P D.T)

abbrev longWordType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : CodingModelSpec.PrefixModel Ω},
    CodingObservableSpec.Observable A → (P N : ℕ) → Ω → Fin (longLengthValue P N) → ℝ

/-- The signed observable read along the long interval. -/
def longWordValue : longWordType := fun O _ _ x i =>
  CodingObservableSpec.letter O (i.val : ℤ) x

abbrev phaseType := CodingRowsSpec.phaseType
def phaseValue : phaseType := fun s _ z =>
  ⟨(-ResidueSpecs.residueValue s z).val, ZMod.val_lt _⟩

abbrev rowIndicesType := CodingRowsSpec.rowIndicesType
def rowIndicesValue : rowIndicesType := by
  classical
  exact fun L s _ z => Finset.univ.filter fun i : Fin L =>
    ResidueSpecs.dividesValue s (z + (i.val : ProfiniteInt))

abbrev phaseIndicesType := CodingRowsSpec.phaseIndicesType
def phaseIndicesValue : phaseIndicesType := fun L s α =>
  Finset.univ.filter fun i : Fin L => i.val % s = α.val

abbrev rowAverageType := CodingRowsSpec.rowAverageType
def rowAverageValue : rowAverageType := fun K _ L s _ _ z F =>
  ((s : K) / (L : K)) * ∑ i ∈ rowIndicesValue L s z, F i

abbrev phaseAverageType := CodingRowsSpec.phaseAverageType
def phaseAverageValue : phaseAverageType := fun K _ L _ s α F =>
  ((s : K) / (L : K)) * ∑ i ∈ phaseIndicesValue L α, F i

abbrev intervalAverageType := CodingRowsSpec.intervalAverageType
def intervalAverageValue : intervalAverageType := fun K _ L _ F =>
  (1 / (L : K)) * ∑ i : Fin L, F i

abbrev primeWeightType := CodingRowsSpec.primeWeightType
def primeWeightValue : primeWeightType := by
  classical
  exact fun K _ A _ z =>
    (1 / (A.card : K)) * ∑ p ∈ A,
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      if ResidueSpecs.dividesValue p.val z then (p.val : K) else 0

abbrev starredLengthType := ℕ → ℕ → ℕ
def starredLengthValue : starredLengthType := fun P N => P * N.sqrt

abbrev starredRowAverageType := ∀ (K : Type u) [Field K] (P N s : ℕ)
    [NeZero (starredLengthValue P N)] [NeZero s],
    ProfiniteInt → (Fin (starredLengthValue P N) → K) → K
def starredRowAverageValue : starredRowAverageType := fun K _ P N s _ _ z F =>
  rowAverageValue K (starredLengthValue P N) s z F

abbrev starredIntervalAverageType := ∀ (K : Type u) [Field K] (P N : ℕ)
    [NeZero (starredLengthValue P N)], (Fin (starredLengthValue P N) → K) → K
def starredIntervalAverageValue : starredIntervalAverageType := fun K _ P N _ F =>
  intervalAverageValue K (starredLengthValue P N) F

def rowIndicesAtPhaseStatement : Prop :=
  ∀ (L s : ℕ) [NeZero s] (z : ProfiniteInt),
    rowIndicesValue L s z = phaseIndicesValue L (phaseValue s z)

def rowAverageAtPhaseStatement : Prop :=
  ∀ (K : Type u) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
    (z : ProfiniteInt) (F : Fin L → K),
    rowAverageValue K L s z F = phaseAverageValue K L (phaseValue s z) F

def rowAverageEmptyStatement : Prop :=
  ∀ (K : Type u) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
    (z : ProfiniteInt) (F : Fin L → K),
    rowIndicesValue L s z = ∅ → rowAverageValue K L s z F = 0

/-- Exact expected intersection count for distinct prime steps on the long interval. -/
def primeIntersectionMeanStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : CodingModelSpec.PrefixData Ω)
    (c : CodingModelSpec.Cutoff) (N P : ℕ+) (p q : Nat.Primes), p ≠ q →
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    letI : NeZero q.val := ⟨q.property.ne_zero⟩
    (∫ x, ((rowIndicesValue (longLengthValue P.val N.val) p.val (A.z x) ∩
            rowIndicesValue (longLengthValue P.val N.val) q.val (A.z x)).card : ℝ) ∂A.M c) =
      ((N.val : ℝ) * P.val) / ((p.val : ℝ) * q.val)

/-- Two-sided comparison with `N/P` for primes between `aP` and `bP`. -/
def primeIntersectionBoundsStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : CodingModelSpec.PrefixData Ω)
    (c : CodingModelSpec.Cutoff) (N P : ℕ+) (p q : Nat.Primes) (a b : ℝ),
    p ≠ q → 0 < a →
    a * P.val ≤ (p.val : ℝ) → (p.val : ℝ) ≤ b * P.val →
    a * P.val ≤ (q.val : ℝ) → (q.val : ℝ) ≤ b * P.val →
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    letI : NeZero q.val := ⟨q.property.ne_zero⟩
    let m := ∫ x, ((rowIndicesValue (longLengthValue P.val N.val) p.val (A.z x) ∩
                    rowIndicesValue (longLengthValue P.val N.val) q.val (A.z x)).card : ℝ) ∂A.M c
    ((N.val : ℝ) / P.val) / b ^ 2 ≤ m ∧ m ≤ ((N.val : ℝ) / P.val) / a ^ 2

/-- The count tends to zero at the logarithmic scale of the paper.
Only the lower comparison for `log P` and the lower bounds for the prime steps are needed. -/
def primeIntersectionTendstoZeroStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : CodingModelSpec.PrefixData Ω)
    (c : ℕ → CodingModelSpec.Cutoff) (N P : ℕ → ℕ+) (p q : ℕ → Nat.Primes) (a d : ℝ),
    0 < a → 0 < d → Tendsto (fun n => (N n).val) atTop atTop →
    (∀ᶠ n in atTop, d * Real.log ((N n).val : ℝ) ^ 5 ≤ Real.log ((P n).val : ℝ)) →
    (∀ᶠ n in atTop, p n ≠ q n ∧ a * (P n).val ≤ ((p n).val : ℝ) ∧
      a * (P n).val ≤ ((q n).val : ℝ)) →
    Tendsto (fun n =>
      letI : NeZero (p n).val := ⟨(p n).property.ne_zero⟩
      letI : NeZero (q n).val := ⟨(q n).property.ne_zero⟩
      ∫ x, ((rowIndicesValue (longLengthValue (P n).val (N n).val) (p n).val (A.z x) ∩
             rowIndicesValue (longLengthValue (P n).val (N n).val) (q n).val (A.z x)).card : ℝ)
        ∂A.M (c n)) atTop (𝓝 0)

end

end ArithmeticShiftLaws.CRowDataSpecs
