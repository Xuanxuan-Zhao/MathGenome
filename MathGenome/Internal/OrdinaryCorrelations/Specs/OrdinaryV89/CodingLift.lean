import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMessage
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingLiftSpec

open CodingModelSpec CodingObservableSpec CodingTestsSpec CodingTableSpec
open CodingCodeSpec (Block)
open CodingBackgroundSpec (initialInformation internalPrimes longCutoff samplePhase)
open CodingMessageSpec (testPhases testPrimesAt)
open CodingInvariantSpec (ConstantConditionalLaw)

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω}
variable {κ : ℝ} {N : ℕ}

def shortCutoff (b : Table κ N) : Cutoff :=
  ⟨(scale b : ℝ) / 2, by unfold scale; positivity⟩

def segmentCount (b : Table κ N) (a : ℕ+) : ℕ :=
  N * scale b / (a.val * starredLength (scale b) N)

def liftedSample (M : PrefixModel Ω) (b : Table κ N) (a : ℕ+) (α j : ℕ) (x : Ω) : Ω :=
  shift M (-(α : ℤ)) (M.D a (shift M (-(j * starredLength (scale b) N : ℕ) : ℤ) x))

def liftedIndex (b : Table κ N) (a : ℕ+) (α j n : ℕ) : ℕ :=
  α + a.val * (j * starredLength (scale b) N + n)

def fixedIndexLaw (M : PrefixModel Ω) (b : Table κ N) (a : ℕ+) (j : ℕ) : Measure Ω :=
  ∑ α : Fin a.val, (a.val : ℝ≥0∞)⁻¹ •
    (M.M (shortCutoff b)).map (liftedSample M b a α.val j)

/-- Conditional on the divisor, the joint law of the segment and the lifted sample
is obtained by independent uniform draws of the segment and phase before the lift. -/
def jointLaw (M : PrefixModel Ω) (b : Table κ N) (a : ℕ+) :
    Measure (Fin (segmentCount b a) × Ω) :=
  ∑ j : Fin (segmentCount b a), ((segmentCount b a : ℕ) : ℝ≥0∞)⁻¹ •
    (Measure.dirac j).prod (fixedIndexLaw M b a j.val)

/-- The source background at fixed auxiliary values. Globally the background also
records these values. A background event is tested on each such finite slice. -/
@[instance_reducible] def sourceInformation (M : PrefixData Ω) (b : Table κ N) : MeasurableSpace Ω :=
  initialInformation M b

/-- A draw from the divisor support, its phase and its segment. -/
abbrev Auxiliary (b : Table κ N) (π : CodingWeightSpec.DivisorLaw) :=
  Σ a : ↥π.mass.support, Fin a.val.val × Fin (segmentCount b a.val)

instance auxiliaryMeasurableSpace (b : Table κ N) (π : CodingWeightSpec.DivisorLaw) :
    MeasurableSpace (Auxiliary b π) := ⊤

instance auxiliaryDiscrete (b : Table κ N) (π : CodingWeightSpec.DivisorLaw) :
    DiscreteMeasurableSpace (Auxiliary b π) := ⟨fun _ => trivial⟩

/-- The divisor is drawn from π and then two independent uniform indices are drawn. -/
def auxiliaryLaw (b : Table κ N) (π : CodingWeightSpec.DivisorLaw) :
    Measure (Auxiliary b π) :=
  ∑ t : Auxiliary b π,
    (ENNReal.ofReal (π.mass t.1.val) *
      (t.1.val.val : ℝ≥0∞)⁻¹ * (segmentCount b t.1.val : ℝ≥0∞)⁻¹) • Measure.dirac t

def auxiliaryProbabilityStatement : Prop :=
  ∀ {κ : ℝ} {N : ℕ} (b : Table κ N) (π : CodingWeightSpec.DivisorLaw),
    (∀ a ∈ π.mass.support, 0 < segmentCount b a) →
    IsProbabilityMeasure (auxiliaryLaw b π)

def sampleLawStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (M : PrefixModel Ω)
    {κ : ℝ} {N : ℕ} (b : Table κ N) (a : ℕ+) (j : ℕ),
    fixedIndexLaw M b a j = M.M (scaleCutoff a (shortCutoff b))

def jointLawStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (M : PrefixModel Ω)
    {κ : ℝ} {N : ℕ} (b : Table κ N) (a : ℕ+),
    jointLaw M b a = (uniformOn (univ : Set (Fin (segmentCount b a)))).prod
      (M.M (scaleCutoff a (shortCutoff b)))

def dominationStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω}
    {κ : ℝ} {N : ℕ+} (D : Block M N) (b : Table κ N.val) (a : ℕ+),
    a ∈ D.law.mass.support →
    M.M (scaleCutoff a (shortCutoff b)) ≤ (2 : ℝ≥0∞) • M.M (longCutoff b D.T)

def coordinatesStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (M : PrefixModel Ω)
    {κ : ℝ} {N : ℕ} (b : Table κ N) (a : ℕ+) (α : Fin a.val) (j n : ℕ) (x : Ω),
    let y := liftedSample M b a α.val j x
    let i := liftedIndex b a α.val j n
    samplePhase M.toPrefixData a y = α ∧
    shift M (i : ℤ) y = M.D a (shift M (n : ℤ) x) ∧
    M.z y + (i : ProfiniteInt) = (a.val : ProfiniteInt) * (M.z x + (n : ProfiniteInt)) ∧
    CodingWeightSpec.quotient a (M.z y + (i : ProfiniteInt)) = M.z x + (n : ProfiniteInt)

def lettersStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    {κ : ℝ} {N : ℕ} (b : Table κ N) (a : ℕ+),
    ∀ᵐ x ∂M.M (shortCutoff b), ∀ (α : Fin a.val) (j n : ℕ),
      letter V (liftedIndex b a α.val j n : ℤ) (liftedSample M b a α.val j x) =
        V.χ a * letter V (n : ℤ) x

def indexBoundStatement : Prop :=
  ∀ {κ : ℝ} {N : ℕ} (b : Table κ N) (a : ℕ+)
    (α : Fin a.val) (j : Fin (segmentCount b a)) (n : Fin (starredLength (scale b) N)),
    liftedIndex b a α.val j.val n.val < N * scale b

def segmentCoverageStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (κ : ℝ)
    {length : ℕ → ℕ+} (D : ∀ l, Block M (length l)),
    Tendsto (fun l => (length l : ℕ)) atTop atTop →
    ∀ᶠ l in atTop, ∀ (b : Table κ (length l).val) (a : ℕ+), a ∈ (D l).law.mass.support →
      0 < segmentCount b a ∧
        (length l).val * scale b ≤ 2 * (a.val * segmentCount b a * starredLength (scale b) (length l).val)

def coprimeStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (κ : ℝ), 0 < κ → κ < 1 →
    ∀ B, validBase B → ∀ E, validDilates E →
    ∀ {length : ℕ → ℕ+} (D : ∀ l, Block M (length l)), CodingCodeSpec.asymptoticData D →
    ∀ᶠ l in atTop, ∀ (b : Table κ (length l).val) (a : ℕ+), a ∈ (D l).law.mass.support →
      ∀ (F : TestFamily) (d : ℕ), d ∈ testDilates E F →
      ∀ v ∈ testPrimes B (scale b) F, a.val.Coprime (d * v.val)

def rowStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (M : PrefixModel Ω)
    {κ : ℝ} {N : ℕ} (b : Table κ N) (a s : ℕ+) (α : Fin a.val) (j n : ℕ) (x : Ω),
    a.val.Coprime s.val →
    letI : NeZero s.val := ⟨s.property.ne'⟩
    ProfiniteInt.Divides s.val (M.z (liftedSample M b a α.val j x) +
      (liftedIndex b a α.val j n : ProfiniteInt)) ↔
    ProfiniteInt.Divides s.val (M.z x + (n : ProfiniteInt))

/-- Once the divisor, offset and segment are given, each long background event
pulls back to the short background on that slice. -/
def backgroundStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (M : PrefixModel Ω)
    {κ : ℝ} {N : ℕ} (b : Table κ N) (a : ℕ+) (α j : ℕ),
    (initialInformation M.toPrefixData b).comap (liftedSample M b a α j) ≤
      sourceInformation M.toPrefixData b

/-- On every fixed auxiliary slice, the joint test law conditional on the short
background is the same product uniform law. The auxiliary draws are independent of
the original sample, so testing on slices gives the conditional law with all tags recorded. -/
def conditionalPhasesStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (b : Table κ N) {Ω : Type*} [MeasurableSpace Ω] (M : PrefixData Ω),
      ConstantConditionalLaw (M.M (shortCutoff b)) (sourceInformation M b)
        (testPhases M B b)
        (Measure.pi fun p : ↥(testPrimesAt B b) => uniformOn (univ : Set (Fin p.val.val)))

/-- Conditional on the full short background, including the auxiliary draws, the test
phases on the original sample have the product uniform law. -/
def conditionalPhasesWithAuxiliaryStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (b : Table κ N) {Ω : Type*} [MeasurableSpace Ω]
      (M : PrefixData Ω) (π : CodingWeightSpec.DivisorLaw),
      ConstantConditionalLaw ((auxiliaryLaw b π).prod (M.M (shortCutoff b)))
        (MeasurableSpace.prod ⊤ (sourceInformation M b))
        (testPhases M B b ∘ (Prod.snd : Auxiliary b π × Ω → Ω))
        (Measure.pi fun p : ↥(testPrimesAt B b) => uniformOn (univ : Set (Fin p.val.val)))

def auxiliaryType := type_of% @Auxiliary
def auxiliaryLawType := type_of% @auxiliaryLaw

def shortCutoffType := type_of% @shortCutoff
def segmentCountType := type_of% @segmentCount
def liftedSampleType := type_of% @liftedSample
def liftedIndexType := type_of% @liftedIndex
def fixedIndexLawType := type_of% @fixedIndexLaw
def jointLawType := type_of% @jointLaw
@[instance_reducible] def sourceInformationType := type_of% @sourceInformation

end
end OrdinaryV89.CodingLiftSpec
