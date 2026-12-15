import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalProbability

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingModelSpec

noncomputable section

universe v w

/-- The sample space, with its original (uncompleted) Borel structure. -/
structure BorelPresentation (Ω : Type v) [MeasurableSpace Ω] where
  ambient : Type v
  [metric : MetricSpace ambient]
  [compact : CompactSpace ambient]
  carrier : Set ambient
  carrier_borel : @MeasurableSet ambient (borel ambient) carrier
  equiv : letI : MeasurableSpace ambient := borel ambient
          Ω ≃ᵐ carrier

abbrev Cutoff := {t : ℝ // 0 < t}

def scaleCutoff (a : ℕ+) (t : Cutoff) : Cutoff :=
  ⟨(a.val : ℝ) * t.val, mul_pos (Nat.cast_pos.mpr a.property) t.property⟩

/-- Normalized Lebesgue measure on the half-open real prefix. -/
def uniformPrefix (t : Cutoff) : Measure ℝ :=
  cond volume (Ioc 0 t.val)

variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

/-- The map and measure data before imposing either of the dilation hypotheses. -/
structure PrefixData (Ω : Type v) [MeasurableSpace Ω] where
  borelPresentation : Nonempty (BorelPresentation Ω)
  u : Ω → ℝ
  measurable_u : Measurable u
  z : Ω → ProfiniteInt
  measurable_z : Measurable z
  M : Cutoff → Measure Ω
  probability : ∀ t, IsProbabilityMeasure (M t)
  joint_law : ∀ t, Measure.map (fun x => (u x, z x)) (M t) =
    (uniformPrefix t).prod ProfiniteInt.haar
  consistency : ∀ s t, s.val < t.val → M s = cond (M t) {x | u x ≤ s.val}
  S : Ω ≃ᵐ Ω
  shift_preserves : ∀ t, MeasurePreserving S (M t) (M t)
  shift_u : ∀ x, u (S x) = u x
  shift_z : ∀ x, z (S x) = z x + 1
  D : ℕ+ → Ω → Ω
  measurable_D : ∀ a, Measurable (D a)
  dilate_u : ∀ a x, u (D a x) = (a.val : ℝ) * u x
  dilate_z : ∀ a x, z (D a x) = (a.val : ProfiniteInt) * z x
  dilate_one : D 1 = id
  dilate_mul : ∀ a b, D a ∘ D b = D (a * b)
  dilate_shift : ∀ a, D a ∘ S = ((S : Ω → Ω)^[a.val]) ∘ D a

namespace PrefixData

variable (P : PrefixData Ω)

def cutoffEvent (t : Cutoff) : Set Ω := {x | P.u x ≤ t.val}

/-- The zero residue phase upstairs. -/
def phase (a : ℕ+) : Set Ω :=
  haveI : NeZero a.val := ⟨Nat.ne_of_gt a.property⟩
  {x | ProfiniteInt.Divides a.val (P.z x)}

/-- The common reference law, indexed by positive integer prefixes. -/
def reference : Measure Ω :=
  Measure.sum fun j : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) •
    P.M ⟨(j.succ : ℕ), Nat.cast_pos.mpr (Nat.succ_pos j)⟩

/-- The completion uses the null sets of the common reference law. -/
@[instance_reducible] def completedSpace : MeasurableSpace Ω :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω P.reference))

/-- Shift-invariant events in the completed space, up to reference null sets. -/
@[instance_reducible] def invariant : MeasurableSpace Ω where
  MeasurableSet' s := NullMeasurableSet s P.reference ∧
    ((P.S : Ω → Ω) ⁻¹' s) =ᵐ[P.reference] s
  measurableSet_empty := ⟨nullMeasurableSet_empty, by simp⟩
  measurableSet_compl := fun s hs => ⟨hs.1.compl, hs.2.compl⟩
  measurableSet_iUnion := fun s hs =>
    ⟨NullMeasurableSet.iUnion (fun n => (hs n).1),
      by simpa only [preimage_iUnion] using
        (Filter.EventuallyEqSet.countable_iUnion (fun n => (hs n).2))⟩

/-- The invariant field joined with entire local coordinates at primes at most R. -/
@[instance_reducible] def lowPrimeInformation (R : ℝ) : MeasurableSpace Ω :=
  P.invariant ⊔ ⨆ p : {p : Nat.Primes // (p.val : ℝ) ≤ R},
    MeasurableSpace.comap (fun x => P.z x p.val) inferInstance

/-- Readability up to reference null sets, for any specified information. -/
def Readable {β : Type*} [MeasurableSpace β] (m : MeasurableSpace Ω) (f : Ω → β) : Prop :=
  EventuallyMeasurable m (ae (@reference Ω mΩ P)) f

/-- Expectation at a given cutoff. -/
def expectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Cutoff) (f : Ω → E) : E :=
  ∫ x, f x ∂P.M t

/-- An inverse defined on the residue class, with both inverse identities modulo null sets. -/
structure DilationInverse (a : ℕ+) where
  R : P.phase a → Ω
  measurable_R : Measurable R
  left_inverse : ∀ᵐ x ∂P.reference, ∃ h : P.D a x ∈ P.phase a, R ⟨P.D a x, h⟩ = x
  right_inverse : ∀ᵐ y ∂P.reference.restrict (P.phase a),
    ∀ h : y ∈ P.phase a, P.D a (R ⟨y, h⟩) = y

end PrefixData

/-- The full model adds independent assumptions of invertibility and the pushforward law. -/
structure PrefixModel (Ω : Type v) [MeasurableSpace Ω] extends PrefixData Ω where
  dilationInverse : ∀ a, toPrefixData.DilationInverse a
  dilation_law : ∀ a t, Measure.map (D a) (M t) =
    cond (M (scaleCutoff a t)) (toPrefixData.phase a)

def prefixDataType := (Ω : Type v) → [MeasurableSpace Ω] → Type v
def prefixModelType := (Ω : Type v) → [MeasurableSpace Ω] → Type v

def prefixDataValue : prefixDataType := PrefixData
def prefixModelValue : prefixModelType := PrefixModel

def referenceType := ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixData Ω → Measure Ω
def phaseType := ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixData Ω → ℕ+ → Set Ω
def completedSpaceType := ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixData Ω → MeasurableSpace Ω
def invariantType := ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixData Ω → MeasurableSpace Ω
def lowPrimeInformationType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixData Ω → ℝ → MeasurableSpace Ω
set_option linter.checkUnivs false in
def readableType := ∀ {Ω : Type v} [MeasurableSpace Ω] (_P : PrefixData Ω)
  {β : Type*} [MeasurableSpace β], MeasurableSpace Ω → (Ω → β) → Prop
set_option linter.checkUnivs false in
def expectationType := ∀ {Ω : Type v} [MeasurableSpace Ω] (_P : PrefixData Ω)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E], Cutoff → (Ω → E) → E

def standardBorelStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixData Ω → StandardBorelSpace Ω

def phaseMeasurableStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+), MeasurableSet (P.phase a)

def referenceProbabilityStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω), IsProbabilityMeasure P.reference

def prefixAbsolutelyContinuousStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff), P.M t ≪ P.reference

def informationLeCompletedStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (R : ℝ),
    P.lowPrimeInformation R ≤ P.completedSpace

def borelVersionStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] (P : PrefixData Ω) {β : Type w}
    [mβ : MeasurableSpace β] [StandardBorelSpace β] {f : Ω → β} {m : MeasurableSpace Ω},
    m ≤ @PrefixData.completedSpace Ω mΩ P → @PrefixData.Readable Ω mΩ P β mβ m f →
      ∃ g : Ω → β, @Measurable Ω β mΩ mβ g ∧
        f =ᵐ[@PrefixData.reference Ω mΩ P] g

end
end OrdinaryV89.CodingModelSpec
