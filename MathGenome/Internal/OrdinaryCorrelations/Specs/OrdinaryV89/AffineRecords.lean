import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Probability.UniformOn
import Mathlib.Topology.UnitInterval

open MeasureTheory
open scoped BigOperators ComplexConjugate NNReal

namespace OrdinaryV89.AffineRecords

noncomputable section

/-- The functions used in Section 17. Their values at zero are auxiliary. -/
structure Factors (k : ℕ) where
  two_le : 2 ≤ k
  seq : Fin k → ArithmeticSequence
  completelyMultiplicative : ∀ j, CompletelyMultiplicative (seq j)
  unit : ∀ j (n : ℕ), 0 < n → ‖seq j n‖ = 1

abbrev Phases (k : ℕ) := Fin k → Circle
abbrev Readings (k : ℕ) := Fin k → ℕ+ → ℤ → K

/-- Ambient space for the weak limits. The first coordinate represents `u / (1 + u)`. -/
abbrev Record (k : ℕ) := unitInterval × ProfiniteInt × Phases k × Readings k

instance : CompactSpace K :=
  isCompact_iff_compactSpace.mp (by
    change IsCompact {z : ℂ | ‖z‖ ≤ 1}
    simpa only [Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : ℂ) 1))

instance recordBorelSpace (k : ℕ) : BorelSpace (Record k) := by
  have : BorelSpace (Phases k × Readings k) := Prod.borelSpace
  have : BorelSpace (ProfiniteInt × Phases k × Readings k) := Prod.borelSpace
  exact Prod.borelSpace

variable {k : ℕ}

/-- The Borel locus on which the original time coordinate is positive and finite. -/
def positiveTime : Set (Record k) := {y | 0 < (y.1 : ℝ) ∧ (y.1 : ℝ) < 1}

/-- The original record space inside the compact space used for weak convergence. -/
abbrev PositiveRecord (k : ℕ) := {y : Record k // y ∈ positiveTime}

def compactify (u : ℝ≥0) : unitInterval :=
  ⟨(u : ℝ) / (1 + u), div_nonneg u.coe_nonneg (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Recover the original time on `positiveTime`. -/
def time (y : Record k) : ℝ := (y.1 : ℝ) / (1 - (y.1 : ℝ))

private theorem scaleTime_denom_pos (r : ℝ) (hr : 0 < r) (x : unitInterval) :
    0 < 1 - (x : ℝ) + r * (x : ℝ) := by
  rcases lt_or_eq_of_le x.property.2 with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hr.le x.property.1)
  · rw [h]
    simpa using hr

/-- Multiplication of the original time by a positive number, extended to the endpoints. -/
def scaleTime (r : ℝ) (hr : 0 < r) (x : unitInterval) : unitInterval :=
  ⟨r * (x : ℝ) / (1 - (x : ℝ) + r * (x : ℝ)),
    div_nonneg (mul_nonneg hr.le x.property.1) (scaleTime_denom_pos r hr x).le,
    (div_le_iff₀ (scaleTime_denom_pos r hr x)).mpr (by linarith [x.property.2])⟩

/-- The value of one of the multiplicative functions as a circle element. -/
def phase (v : Factors k) (j : Fin k) (a : ℕ+) : Circle :=
  ⟨v.seq j a, mem_sphere_zero_iff_norm.mpr (v.unit j a a.property)⟩

/-- The normalized rotation-invariant law on the unit circle. -/
def circleLaw : Measure Circle :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Independent circle phases. -/
def phaseLaw (k : ℕ) : Measure (Phases k) :=
  Measure.pi (fun _ : Fin k => circleLaw)

/-- Produce the record of a single integer with the specified phases. -/
def sample (v : Factors k) (N : ℝ) (n : ℕ) (ζ : Phases k) : Record k :=
  (compactify (Real.toNNReal ((n : ℝ) / (4 * N))), (n : ProfiniteInt), ζ,
    fun j a b =>
      ⟨(ζ j : ℂ) * conj (v.seq j a) *
          zeroExtend (v.seq j) ((a : ℕ) * (n : ℤ) + b), by
        change ‖(ζ j : ℂ) * conj (v.seq j a) *
          zeroExtend (v.seq j) ((a : ℕ) * (n : ℤ) + b)‖ ≤ 1
        rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_conj,
          v.unit j a a.property, one_mul, one_mul]
        unfold zeroExtend LocalUniformity.zeroExtend
        split_ifs with h
        · exact (v.unit j _ (by omega)).le
        · simp⟩)

/-- The law of the affine record for a uniform index in the finite prefix and
independent uniform phases. It is a probability law when `t > 0` and `4*t*N ≥ 1`. -/
def finiteLaw (v : Factors k) (N t : ℝ) : Measure (Record k) :=
  Measure.map (fun p : ℕ × Phases k => sample v N p.1 p.2)
    ((ProbabilityTheory.uniformOn (↑(prefixIndices (4 * t * N)) : Set ℕ)).prod
      (phaseLaw k))

/-- Translate all the signed intercepts by the slope times the shift. -/
def shiftBy (i : ℤ) (y : Record k) : Record k :=
  (y.1, y.2.1 + (i : ProfiniteInt), y.2.2.1,
    fun j a b => y.2.2.2 j a (b + (a : ℕ) * i))

def shift (y : Record k) : Record k := shiftBy 1 y

/-- Multiply time and the residue, rotate the phases, and read at slopes multiplied by `c`. -/
def dilate (v : Factors k) (c : ℕ+) (y : Record k) : Record k :=
  (scaleTime c (Nat.cast_pos.mpr c.property) y.1, (c : ℕ) * y.2.1,
    fun j => (phase v j c)⁻¹ * y.2.2.1 j,
    fun j a b => y.2.2.2 j (a * c) b)

/-- The inverse candidate is used on the divisibility class. The chosen inverse
of residue multiplication is specified on its image, with an auxiliary value elsewhere. -/
def reverseDilation (v : Factors k) (c : ℕ+) (y : Record k) : Record k :=
  (scaleTime ((c : ℝ)⁻¹) (inv_pos.mpr (Nat.cast_pos.mpr c.property)) y.1,
    Function.invFun (fun z : ProfiniteInt => (c : ℕ) * z) y.2.1,
    fun j => phase v j c * y.2.2.1 j,
    fun j a b => y.2.2.2 j a ((c : ℕ) * b))

/-- `X_j` read at the signed shift `i`. -/
def shiftedReading (j : Fin k) (i : ℤ) (y : Record k) : ℂ :=
  y.2.2.2 j 1 i

def centralReading (j : Fin k) (y : Record k) : ℂ := shiftedReading j 0 y

/-- The unique representative in `1,…,d` of a residue class. -/
def positiveRepresentative (d : ℕ+) (r : ZMod (d : ℕ)) : ℕ :=
  if r.val = 0 then d else r.val

/-- Read a weight on the residue space using its fixed positive period. -/
def residueWeight (ψ : ArithmeticSequence) (d : ℕ+) (z : ProfiniteInt) : ℂ :=
  letI : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  ψ (positiveRepresentative d (ProfiniteInt.residue d z))

/-- The integrand of the shifted correlation in Section 17. -/
def shiftedObservable (ψ : ArithmeticSequence) (d : ℕ+) (h : Fin k → ℤ)
    (y : Record k) : ℂ :=
  residueWeight ψ d y.2.1 * ∏ j, conj (y.2.2.1 j : ℂ) * shiftedReading j (h j) y

/-- The ordinary shifted sum, normalized by the real cutoff. -/
def shiftedAverage (v : Factors k) (ψ : ArithmeticSequence) (d : ℕ+) (h : Fin k → ℤ)
    (N : ℝ) : ℂ :=
  prefixAverage N (fun n =>
    residueWeight ψ d (n : ProfiniteInt) *
      ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h j))

end

end OrdinaryV89.AffineRecords

namespace OrdinaryV89.AffineRecordsSpec

open AffineRecords

def factorsType := ℕ → Type
def factorsValue : factorsType := Factors
def phasesType := ℕ → Type
def readingsType := ℕ → Type
def recordType := ℕ → Type
def positiveTimeType := ∀ {k : ℕ}, Set (Record k)
def positiveRecordType := ℕ → Type
def compactifyType := ℝ≥0 → unitInterval
def timeType := ∀ {k : ℕ}, Record k → ℝ
def scaleTimeType := ∀ (r : ℝ), 0 < r → unitInterval → unitInterval
def phaseType := ∀ {k : ℕ}, Factors k → Fin k → ℕ+ → Circle
def circleLawType := Measure Circle
def phaseLawType := ∀ (k : ℕ), Measure (Phases k)
def sampleType := ∀ {k : ℕ}, Factors k → ℝ → ℕ → Phases k → Record k
def finiteLawType := ∀ {k : ℕ}, Factors k → ℝ → ℝ → Measure (Record k)
def shiftByType := ∀ {k : ℕ}, ℤ → Record k → Record k
def shiftType := ∀ {k : ℕ}, Record k → Record k
def dilateType := ∀ {k : ℕ}, Factors k → ℕ+ → Record k → Record k
def reverseDilationType := ∀ {k : ℕ}, Factors k → ℕ+ → Record k → Record k
def shiftedReadingType := ∀ {k : ℕ}, Fin k → ℤ → Record k → ℂ
def centralReadingType := ∀ {k : ℕ}, Fin k → Record k → ℂ
def positiveRepresentativeType := ∀ (d : ℕ+), ZMod (d : ℕ) → ℕ
def residueWeightType := ArithmeticSequence → ℕ+ → ProfiniteInt → ℂ
def shiftedObservableType :=
  ∀ {k : ℕ}, ArithmeticSequence → ℕ+ → (Fin k → ℤ) → Record k → ℂ
def shiftedAverageType :=
  ∀ {k : ℕ}, Factors k → ArithmeticSequence → ℕ+ → (Fin k → ℤ) → ℝ → ℂ

def positiveTimeMeasurableStatement : Prop :=
  ∀ {k : ℕ}, MeasurableSet (positiveTime : Set (Record k))

def samplePositiveTimeStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℝ) (n : ℕ) (ζ : Phases k),
    0 < N → 0 < n → sample v N n ζ ∈ positiveTime

def sampleTimeStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℝ) (n : ℕ) (ζ : Phases k),
    0 < N → time (sample v N n ζ) = (n : ℝ) / (4 * N)

def measurableSampleStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℝ),
    Measurable (fun p : ℕ × Phases k => sample v N p.1 p.2)

def finiteLawProbabilityStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N t : ℝ),
    0 < t → 1 ≤ 4 * t * N → IsProbabilityMeasure (finiteLaw v N t)

def residueWeightNatStatement : Prop :=
  ∀ (ψ : ArithmeticSequence) (d : ℕ+),
    (∀ n : ℕ, 0 < n → ψ (n + d) = ψ n) →
    ∀ n : ℕ, 0 < n → residueWeight ψ d (n : ProfiniteInt) = ψ n

def shiftedObservableSampleStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (ψ : ArithmeticSequence) (d : ℕ+) (h : Fin k → ℤ)
    (N : ℝ) (n : ℕ) (ζ : Phases k),
    shiftedObservable ψ d h (sample v N n ζ) =
      residueWeight ψ d (n : ProfiniteInt) *
        ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h j)

end OrdinaryV89.AffineRecordsSpec
