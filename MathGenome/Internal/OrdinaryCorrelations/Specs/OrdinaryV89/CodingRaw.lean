import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingRawSpec

open CodingModelSpec

noncomputable section

universe v w

variable {Ω : Type v} [MeasurableSpace Ω]

def integerCutoff (n : ℕ) : Cutoff :=
  ⟨(n.succ : ℕ), Nat.cast_pos.mpr (Nat.succ_pos n)⟩

/-- Patch the scaled prefix laws on the disjoint slabs of the integer exhaustion. -/
def raw (P : PrefixData Ω) : Measure Ω :=
  Measure.sum fun n : ℕ =>
    ((n.succ : ℝ≥0∞) • P.M (integerCutoff n)).restrict
      (disjointed (fun j => P.cutoffEvent (integerCutoff j)) n)

/-- On its domain this is the given inverse. The extension permits using ambient
restrictions as the source measures of pushforwards. -/
def inverse (P : PrefixData Ω) (a : ℕ+) (R : P.DilationInverse a) (x : Ω) : Ω :=
  open Classical in
  if h : x ∈ P.phase a then R.R ⟨x, h⟩ else x

def HasDilationLaw (P : PrefixData Ω) (a : ℕ+) : Prop :=
  ∀ t, Measure.map (P.D a) (P.M t) =
    cond (P.M (scaleCutoff a t)) (P.phase a)

def rawType := ∀ {Ω : Type v} [MeasurableSpace Ω], PrefixData Ω → Measure Ω

def prefixDensityStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (s t : Cutoff), s.val ≤ t.val →
    P.M s = ENNReal.ofReal (t.val / s.val) • (P.M t).restrict (P.cutoffEvent s)

def restrictRawStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff),
    (raw P).restrict (P.cutoffEvent t) = ENNReal.ofReal t.val • P.M t

def uniqueRawStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω),
    SigmaFinite (raw P) ∧
    ∀ ν : Measure Ω, (∀ t : Cutoff,
      ν.restrict (P.cutoffEvent t) = ENNReal.ofReal t.val • P.M t) → ν = raw P

def nullEquivalenceStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω),
    raw P ≪ P.reference ∧ P.reference ≪ raw P

def rawMarginalStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω),
    Measure.map P.u (raw P) = volume.restrict (Ioi (0 : ℝ))

def shiftRawStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω),
    MeasurePreserving P.S (raw P) (raw P)

/-- This equivalence uses the prefix data alone. -/
def dilationLawStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+),
    Measure.map (P.D a) (raw P) = (raw P).restrict (P.phase a) ↔ HasDilationLaw P a

def dilationNonsingularStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+), HasDilationLaw P a →
    QuasiMeasurePreserving (P.D a) (raw P) (raw P) ∧
    QuasiMeasurePreserving (P.D a) P.reference P.reference

def inverseNonsingularStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+), HasDilationLaw P a →
    ∀ R : P.DilationInverse a,
      QuasiMeasurePreserving (inverse P a R) ((raw P).restrict (P.phase a)) (raw P) ∧
      QuasiMeasurePreserving (inverse P a R) (P.reference.restrict (P.phase a)) P.reference

/-- Arbitrary measurable target restrictions, including the rescaled prefixes. -/
def dilationRestrictionStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+), HasDilationLaw P a →
    ∀ (A : Set Ω), MeasurableSet A →
    MeasurePreserving (P.D a) ((raw P).restrict (P.D a ⁻¹' A))
      ((raw P).restrict (A ∩ P.phase a))

def inverseRestrictionStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+), HasDilationLaw P a →
    ∀ (R : P.DilationInverse a) (B : Set Ω), MeasurableSet B →
    MeasurePreserving (inverse P a R)
      ((raw P).restrict ((inverse P a R) ⁻¹' B ∩ P.phase a)) ((raw P).restrict B)

/-- Test-function form of a measure-preserving substitution between restrictions. -/
def Substitution (f : Ω → Ω) (μ ν : Measure Ω) : Prop :=
  (∀ g : Ω → ℝ≥0∞, AEMeasurable g ν →
    (∫⁻ x, g (f x) ∂μ) = ∫⁻ y, g y ∂ν) ∧
  (∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Ω → E),
    Integrable g ν →
    Integrable (g ∘ f) μ ∧ (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν)

def changeOfVariablesStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+), HasDilationLaw P a →
    (∀ (A : Set Ω), MeasurableSet A →
      Substitution.{v, w} (P.D a) ((raw P).restrict (P.D a ⁻¹' A))
        ((raw P).restrict (A ∩ P.phase a))) ∧
    (∀ (R : P.DilationInverse a) (B : Set Ω), MeasurableSet B →
      Substitution.{v, w} (inverse P a R)
        ((raw P).restrict ((inverse P a R) ⁻¹' B ∩ P.phase a)) ((raw P).restrict B))

end
end OrdinaryV89.CodingRawSpec
