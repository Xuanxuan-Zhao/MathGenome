import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed

open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.AffineRecordCodeSpec

open AffineRecords AffineModelSpec CodingModelSpec

noncomputable section

variable {k : ℕ} {v : Factors k}

/-- A finite list of affine readings. Each reading's range is labelled by a finite alphabet. -/
structure ReadingFamily (A : Model v) (r : ℕ) where
  forms : Fin r → AffineGroupsSpec.Reading
  alphabet : Fin r → ℕ
  W : (l : Fin r) → PositiveRecord k → Fin (alphabet l)
  measurable_W : ∀ l, Measurable[AffineFieldsSpec.dilationInvariant A] (W l)

/-- The finite-valued observable used as input to the initial code. -/
structure Observable (A : Model v) where
  V : PositiveRecord k → ℝ
  measurable_V : Measurable[AffineFieldsSpec.testField A] V
  finite_range : (Set.range V).Finite
  abs_le_one : ∀ y, |V y| ≤ 1

/-- The rescaled prefix at time `t` is the old prefix at time `B * t`. -/
def scaledCutoff (B t : Cutoff) : Cutoff :=
  ⟨B.val * t.val, mul_pos B.property t.property⟩

/-- The real time coordinate in the model rescaled by `B`. -/
def scaledTime (A : Model v) (B : Cutoff) (y : PositiveRecord k) : ℝ :=
  A.prefixModel.u y / B.val

variable {A : Model v} {r : ℕ}

/-- The reading at an arbitrary integer address in the row with slope `a_l`. -/
def readAt (R : ReadingFamily A r) (l : Fin r) (j : ℤ) (y : PositiveRecord k) :
    Fin (R.alphabet l) :=
  R.W l (AffineFieldsSpec.shiftAt A j (A.prefixModel.D (R.forms l).slope y))

/-- The finite input of the approximating function, together with time and circle phases. -/
def approximationInput (R : ReadingFamily A r) (B : Cutoff) (q₀ : ℕ+) (y : PositiveRecord k) :
    ℝ × Phases k × ZMod q₀.val × ((l : Fin r) → Fin (R.alphabet l)) :=
  letI : NeZero q₀.val := ⟨q₀.ne_zero⟩
  (scaledTime A B y, y.val.2.2.1, ProfiniteInt.residue q₀.val (A.prefixModel.z y),
    fun l => readAt R l (R.forms l).intercept y)

/-- The approximant at rescaled cutoff one, factoring through the listed coordinates. -/
def IsApproximant (O : Observable A) (R : ReadingFamily A r) (B : Cutoff)
    (q₀ : ℕ+) (ε : ℝ) (f : PositiveRecord k → ℝ) : Prop :=
  (∀ y, |f y| ≤ 1) ∧
    A.prefixModel.toPrefixData.expectation B (fun y => |O.V y - f y| ^ 2) < ε ∧
    ∃ φ : ℝ × Phases k × ZMod q₀.val × ((l : Fin r) → Fin (R.alphabet l)) → ℝ,
      Measurable φ ∧ f = φ ∘ approximationInput R B q₀

/-- A prior cutoff covering the prime window and the modulus of the approximant. -/
def Covers (P : Finset Nat.Primes) (q₀ : ℕ+) (F₀ : ℝ) : Prop :=
  (∀ p ∈ P, (p.val : ℝ) ≤ F₀) ∧
    ∀ p : Nat.Primes, p.val ∣ q₀.val → (p.val : ℝ) ≤ F₀

/-- The integer addresses in a row, including both endpoints when integral. -/
def rowPositions (T₀ : Cutoff) (n : ℕ) (form : AffineGroupsSpec.Reading) : Finset ℤ :=
  Finset.Icc ⌈-2 * (form.intercept.natAbs : ℝ) * T₀.val⌉
    ⌊(form.slope.val : ℝ) * n + 2 * (form.intercept.natAbs : ℝ) * T₀.val⌋

/-- A recording address and its row. -/
abbrev Address (R : ReadingFamily A r) (T₀ : Cutoff) (n : ℕ) :=
  Σ l : Fin r, ↥(rowPositions T₀ n (R.forms l))

/-- The addressed affine argument passes the prime-count threshold. -/
def RecordsAt (R : ReadingFamily A r) (lambda₀ Y : ℝ) (l : Fin r) (j : ℤ)
    (y : PositiveRecord k) : Prop :=
  AffineCentreSpec.productLength Y + AffineCentreSpec.extraCount lambda₀ ≤
    AffineCentreSpec.divisibilityCount (AffineCentreSpec.primeWindow lambda₀ Y)
      ((R.forms l).slope.val * A.prefixModel.z y + (j : ProfiniteInt))

/-- Each slot contains its reported symbol, or the missing symbol. -/
def reports (R : ReadingFamily A r) (lambda₀ Y : ℝ) (T₀ : Cutoff) (n : ℕ)
    (y : PositiveRecord k) (d : Address R T₀ n) : Fin (R.alphabet d.1 + 1) := by
  classical
  exact if RecordsAt R lambda₀ Y d.1 d.2.val y then (readAt R d.1 d.2.val y).succ else 0

/-- Reindex the finite tuple alphabet for the shared coding interface. -/
def reportEquiv (R : ReadingFamily A r) (T₀ : Cutoff) (n : ℕ) :
    ((d : Address R T₀ n) → Fin (R.alphabet d.1 + 1)) ≃ Fin
      (Fintype.card ((d : Address R T₀ n) → Fin (R.alphabet d.1 + 1))) :=
  Fintype.equivFin _

/-- The entire finite message. -/
def message (R : ReadingFamily A r) (lambda₀ Y : ℝ) (T₀ : Cutoff) (n : ℕ)
    (y : PositiveRecord k) :=
  reportEquiv R T₀ n (reports R lambda₀ Y T₀ n y)

/-- The prior joined with the finite message. -/
@[instance_reducible] def information (R : ReadingFamily A r) (lambda₀ Y : ℝ) (T₀ : Cutoff) (n : ℕ)
    (F₀ : ℝ) : MeasurableSpace (PositiveRecord k) :=
  CodingSeedSpec.decoderInformation A.prefixModel.toPrefixData F₀ (message R lambda₀ Y T₀ n)

/-- The conditional reconstruction at position `i` under the rescaled prefix. -/
def conditionalMean (O : Observable A) (R : ReadingFamily A r) (lambda₀ Y : ℝ)
    (B T₀ : Cutoff) (n : ℕ) (F₀ : ℝ) (i : Fin n) : PositiveRecord k → ℝ :=
  condExp (information R lambda₀ Y T₀ n F₀)
    (CodingSeedSpec.completedPrefix A.prefixModel.toPrefixData (scaledCutoff B T₀))
    (O.V ∘ AffineFieldsSpec.shiftAt A (i.val : ℤ))

/-- The reconstruction word, using a bounded representative of each conditional mean. -/
def reconstruction (O : Observable A) (R : ReadingFamily A r) (lambda₀ Y : ℝ)
    (B T₀ : Cutoff) (n : ℕ) (F₀ : ℝ) (y : PositiveRecord k) (i : Fin n) : ℝ :=
  max (-1) (min 1 (conditionalMean O R lambda₀ Y B T₀ n F₀ i y))

/-- Conditional entropy of the message given the prior, evaluated under the rescaled prefix. -/
def K₀ (R : ReadingFamily A r) (lambda₀ Y : ℝ) (B T₀ : Cutoff) (n : ℕ) (F₀ : ℝ) : ℝ :=
  CodingSeedSpec.messageEntropy A.prefixModel.toPrefixData (scaledCutoff B T₀) F₀
    (message R lambda₀ Y T₀ n)

def readingFamilyType := ∀ {k : ℕ} {v : Factors k}, Model v → ℕ → Type
def readingFamilyValue : readingFamilyType := @ReadingFamily
def observableType := ∀ {k : ℕ} {v : Factors k}, Model v → Type
def observableValue : observableType := @Observable
def scaledCutoffType := Cutoff → Cutoff → Cutoff
def scaledTimeType :=
  ∀ {k : ℕ} {v : Factors k}, Model v → Cutoff → PositiveRecord k → ℝ
def readAtType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ}
  (R : ReadingFamily A r) (l : Fin r), ℤ → PositiveRecord k → Fin (R.alphabet l)
def approximationInputType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ}
  (R : ReadingFamily A r), Cutoff → (q₀ : ℕ+) → PositiveRecord k →
    ℝ × Phases k × ZMod q₀.val × ((l : Fin r) → Fin (R.alphabet l))
def isApproximantType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ},
  Observable A → ReadingFamily A r → Cutoff → ℕ+ → ℝ → (PositiveRecord k → ℝ) → Prop
def coversType := Finset Nat.Primes → ℕ+ → ℝ → Prop
def rowPositionsType := Cutoff → ℕ → AffineGroupsSpec.Reading → Finset ℤ
def addressType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ},
  ReadingFamily A r → Cutoff → ℕ → Type
def recordsAtType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ},
  ReadingFamily A r → ℝ → ℝ → Fin r → ℤ → PositiveRecord k → Prop
def reportsType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ}
  (R : ReadingFamily A r), ℝ → ℝ → (T₀ : Cutoff) → (n : ℕ) →
    PositiveRecord k → (d : Address R T₀ n) → Fin (R.alphabet d.1 + 1)
def reportEquivType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ}
  (R : ReadingFamily A r) (T₀ : Cutoff) (n : ℕ),
    ((d : Address R T₀ n) → Fin (R.alphabet d.1 + 1)) ≃ Fin
      (Fintype.card ((d : Address R T₀ n) → Fin (R.alphabet d.1 + 1)))
def messageType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ}
  (R : ReadingFamily A r), ℝ → ℝ → (T₀ : Cutoff) → (n : ℕ) → PositiveRecord k →
    Fin (Fintype.card ((d : Address R T₀ n) → Fin (R.alphabet d.1 + 1)))
def informationType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ},
  ReadingFamily A r → ℝ → ℝ → Cutoff → ℕ → ℝ → MeasurableSpace (PositiveRecord k)
def conditionalMeanType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ},
  Observable A → ReadingFamily A r → ℝ → ℝ → Cutoff → Cutoff → (n : ℕ) → ℝ →
    Fin n → PositiveRecord k → ℝ
def reconstructionType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ},
  Observable A → ReadingFamily A r → ℝ → ℝ → Cutoff → Cutoff → (n : ℕ) → ℝ →
    PositiveRecord k → Fin n → ℝ
def entropyType := ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ},
  ReadingFamily A r → ℝ → ℝ → Cutoff → Cutoff → ℕ → ℝ → ℝ

def memRowPositionsStatement : Prop :=
  ∀ (T₀ : Cutoff) (n : ℕ) (form : AffineGroupsSpec.Reading) (j : ℤ),
    j ∈ rowPositions T₀ n form ↔
      -2 * (form.intercept.natAbs : ℝ) * T₀.val ≤ (j : ℝ) ∧
      (j : ℝ) ≤ (form.slope.val : ℝ) * n + 2 * (form.intercept.natAbs : ℝ) * T₀.val

def messageMeasurableStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ} (R : ReadingFamily A r)
    (lambda₀ Y : ℝ) (T₀ : Cutoff) (n : ℕ),
    Measurable[A.prefixModel.toPrefixData.completedSpace] (message R lambda₀ Y T₀ n)

def recordsAtPriorStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ} (R : ReadingFamily A r)
    (lambda₀ Y F₀ : ℝ) (l : Fin r) (j : ℤ),
    (∀ p ∈ AffineCentreSpec.primeWindow lambda₀ Y, (p.val : ℝ) ≤ F₀) →
    MeasurableSet[A.prefixModel.toPrefixData.lowPrimeInformation F₀]
      {y | RecordsAt R lambda₀ Y l j y}

def reportsReadableStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ} (R : ReadingFamily A r)
    (lambda₀ Y : ℝ) (T₀ : Cutoff) (n : ℕ) (F₀ : ℝ),
    Measurable[information R lambda₀ Y T₀ n F₀] (reports R lambda₀ Y T₀ n)

def reconstructionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ}
    (O : Observable A) (R : ReadingFamily A r) (lambda₀ Y : ℝ)
    (B T₀ : Cutoff) (n : ℕ) (F₀ : ℝ),
    Measurable[information R lambda₀ Y T₀ n F₀] (reconstruction O R lambda₀ Y B T₀ n F₀) ∧
    (∀ y i, |reconstruction O R lambda₀ Y B T₀ n F₀ y i| ≤ 1) ∧
    ∀ᵐ y ∂CodingSeedSpec.completedPrefix A.prefixModel.toPrefixData (scaledCutoff B T₀),
      ∀ i, reconstruction O R lambda₀ Y B T₀ n F₀ y i =
        conditionalMean O R lambda₀ Y B T₀ n F₀ i y

end

end OrdinaryV89.AffineRecordCodeSpec
