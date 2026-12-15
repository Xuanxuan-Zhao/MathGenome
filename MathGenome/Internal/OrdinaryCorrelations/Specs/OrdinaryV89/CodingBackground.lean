import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTable

namespace OrdinaryV89.CodingBackgroundSpec

open MeasureTheory CodingModelSpec CodingObservableSpec CodingTableSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ} {N : ℕ}

/-- The fixed table's internal primes. A prime occurring in two families supplies one phase. -/
def internalPrimes (a : Table κ N) : Finset Nat.Primes :=
  Finset.univ.biUnion fun j => A a j ∪ D a j

/-- The phase of a positive step in the original sample. -/
def samplePhase (M : PrefixData Ω) (s : ℕ+) (y : Ω) : Fin s.val :=
  haveI : NeZero s.val := ⟨s.property.ne'⟩
  CodingRowsSpec.phase s.val (M.z y)

/-- The information before the message is revealed, denoted by `𝓑₀`. -/
@[instance_reducible]
def initialInformation (M : PrefixData Ω) (a : Table κ N) : MeasurableSpace Ω :=
  M.lowPrimeInformation N ⊔ ⨆ p : ↥(internalPrimes a),
    MeasurableSpace.comap (samplePhase M ⟨p.val.val, p.val.property.pos⟩) inferInstance

/-- The positive cutoff for the long sample at a fixed table. -/
def longCutoff (a : Table κ N) (T : Cutoff) : Cutoff :=
  ⟨(scale a : ℝ) * T.val, mul_pos (Nat.cast_pos.mpr (by unfold scale; positivity)) T.property⟩

/-- The index of the first level (the table uses zero-based indices). -/
def firstLevel (hκ : 0 < κ) : Fin (height κ) :=
  ⟨0, Nat.ceil_pos.mpr (div_pos (by norm_num) hκ)⟩

/-- The set of first-level row steps, ordered by their positive integer values. -/
def firstSteps (a : Table κ N) (hκ : 0 < κ) : Finset ℕ+ :=
  Finset.univ.image fun d : LevelDraw a (firstLevel hκ) =>
    ⟨levelStep d, Nat.mul_pos d.1.val.property.pos
      (Finset.prod_pos fun i _ => (d.2 i).val.property.pos)⟩

/-- The position of slot `l` at a given row phase, with `none` for zero padding. -/
def slotPosition (a : Table κ N) {s : ℕ+} (α : Fin s.val) (l : Fin N) :
    Option (Fin (N * scale a)) :=
  let i := α.val + s.val * l.val
  if hi : i < N * scale a then some ⟨i, hi⟩ else none

/-- The message `J`, indexed by step and then by slot in increasing order.
An occupied slot reports the actual shifted letter. -/
def message {M : PrefixModel Ω} (V : Observable M) (a : Table κ N) (hκ : 0 < κ)
    (y : Ω) : ↥(firstSteps a hκ) → Fin N → ℝ :=
  fun s l =>
    match slotPosition a (samplePhase M.toPrefixData s.val y) l with
    | some i => word V (N * scale a) y i
    | none => 0

/-- The information `𝓑` used to couple the two long samples. -/
@[instance_reducible]
def information {M : PrefixModel Ω} (V : Observable M) (a : Table κ N) (hκ : 0 < κ) :
    MeasurableSpace Ω :=
  initialInformation M.toPrefixData a ⊔ MeasurableSpace.comap (message V a hκ) inferInstance

def initialInformationLeCompletedStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (M : PrefixData Ω) {κ : ℝ} {N : ℕ} (a : Table κ N),
    initialInformation M a ≤ M.completedSpace

def informationLeCompletedStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ),
    information V a hκ ≤ M.toPrefixData.completedSpace

def messageFiniteStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ),
    (Set.range (message V a hκ)).Finite

def slotsCoverRowStatement : Prop :=
  ∀ {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ)
    (s : ↥(firstSteps a hκ)) (α : Fin s.val.val) (i : Fin (N * scale a)),
    (∃ l : Fin N, slotPosition a α l = some i) ↔
      i ∈ CodingRowsSpec.phaseIndices (N * scale a) α

def internalPrimesType := type_of% @internalPrimes
def samplePhaseType := type_of% @samplePhase
def initialInformationType := type_of% @initialInformation
def longCutoffType := type_of% @longCutoff
def firstLevelType := type_of% @firstLevel
def firstStepsType := type_of% @firstSteps
def slotPositionType := type_of% @slotPosition
def messageType := type_of% @message
def informationType := type_of% @information

end

end OrdinaryV89.CodingBackgroundSpec
