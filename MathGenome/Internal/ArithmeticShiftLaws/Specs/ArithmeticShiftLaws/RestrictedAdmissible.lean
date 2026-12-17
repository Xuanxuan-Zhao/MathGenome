import Mathlib.Data.Finsupp.Encodable
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ComponentFrequencies
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedPhases
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeCenter
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidualIID
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundEntropy

open Filter MeasureTheory
open ShiftLimits.ProcessSpec
open scoped BigOperators Topology

set_option synthInstance.maxSize 1024

namespace ArithmeticShiftLaws.RestrictedAdmissibleSpec

open CharacterDataSpec CharacterPhaseSpec BackgroundSpec
noncomputable section

abbrev MixedExponent (s : ℕ) (I : Type) :=
  CharacterExponent (Fin s) × CharacterExponent I

abbrev AdmissibleMixed {s : ℕ} (Γ : Set (CharacterExponent (Fin s))) (I : Type) :=
  {a : MixedExponent s I // a.1 ∈ Γ}

def mixedValue {s : ℕ} {I G : Type} [CommGroup G]
    (w : Fin s → G) (l : I → G) (a : MixedExponent s I) : G :=
  characterMonomial w a.1 * characterMonomial l a.2

abbrev SamplePoint (s : ℕ) (I J E : Type) :=
  (Point (Fin s) × (Path ((Fin s → Circle) × (I → Circle)) × E)) × Path (J → Circle)

def sampleLaw {s : ℕ} {I E : Type} [MeasurableSpace E]
    {Γ : Set (CharacterExponent (Fin s))}
    (N : ℕ+) (w : Fin s → CoreSpec.CompletePhase) (l : I → CoreSpec.CompletePhase)
    (t : Fin s → ℝ) (d : AdmissibleMixed Γ I → CharacterComparison)
    (j : ℕ) (obs : ℕ → E) : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E) :=
  (uniformPrefix N).map fun n : ℕ =>
    ((((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ),
      fun h i => frequencyPhase (t i) ((n : ℤ) + h)),
      ((fun h => (fun i => (w i).circleExtend ((n : ℤ) + h),
        fun i => (l i).circleExtend ((n : ℤ) + h))), obs n)),
      fun h a => (residualPhase (d a) (fun _ => mixedValue w l a.val) j).circleExtend
        ((n : ℤ) + h))

/-- The bounded-frequency factor at a positive macroscopic position. -/
def positionPhase (r : ℝ) (u : ℝ) : Circle := Circle.exp (r * Real.log u)

/-- The factor stripped from the mixed character, evaluated at the local residue. -/
def siteMultiplier (d : CharacterComparison) (c η : Circle) (r : ℝ)
    (z : ResidueSpecs.profiniteIntValue) (u : ℝ) : Circle :=
  c * η * positionPhase r u * PrimeCenterSpec.residueFactor d.character d.limitPhase z 0

/-- Joint extraction retains any prior observation limit under the same draw. -/
def extractRestrictedAdmissibleStatement : Prop :=
  ∀ {s : ℕ} {I E : Type} [Countable I] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (Γ : Set (CharacterExponent (Fin s)))
    (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E) (ρ : ProbabilityMeasure E),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    HasPolynomialFrequencyGrowth N t →
    (∀ a ∈ Γ, ComponentFrequencySpec.FixedCharacterDistance N
      (fun j => characterMonomial (w j) a) (fun _ => 0)) →
    (∀ i, RestrictedPhasesSpec.IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j n => l j i n)) →
    Tendsto (fun j => (uniformPrefix (N j)).map (obs j)) atTop (𝓝 ρ) →
    ∃ (φ : ℕ → ℕ) (d : AdmissibleMixed Γ I → CharacterComparison)
      (r : AdmissibleMixed Γ I → ℝ) (c η : AdmissibleMixed Γ I → Circle)
      (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E)),
      StrictMono φ ∧
      (∀ a, IsCharacterComparisonAlong (N ∘ φ) (fun j => mixedValue (w (φ j)) (l (φ j)) a.val) (d a) ∧
        Tendsto (d a).frequency atTop (𝓝 (r a)) ∧
        HasCharacterCentreLimit (N ∘ φ) (d a) (c a) ∧
        Tendsto (fun j => twist ((d a).frequency j) (N (φ j))) atTop (𝓝 (η a))) ∧
      Tendsto (fun j => sampleLaw (N (φ j)) (w (φ j)) (l (φ j)) (t (φ j)) d j (obs (φ j)))
        atTop (𝓝 μ) ∧
      μ.map (fun x => x.1.2.2) = ρ ∧
      IsBackgroundLimitAlong (N ∘ φ) (t ∘ φ) (μ.map (fun x => x.1.1)) ∧
      (∀ᵐ x ∂μ.toMeasure, ∀ (h : ℤ) (a : AdmissibleMixed Γ I),
        mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 a.val =
          siteMultiplier (d a) (c a) (η a) (r a)
            (ResidueSpecs.translateValue h x.1.1.1) x.1.1.2.1 * x.2 h a)

/-- Test the conditional product identity against every measurable event of
the full background. The coefficient at each site is the integral of the
corresponding residual coordinate at site zero. -/
def HasAdmissibleMoments {s : ℕ} {I E : Type} [MeasurableSpace E]
    {Γ : Set (CharacterExponent (Fin s))}
    (d : AdmissibleMixed Γ I → CharacterComparison) (r : AdmissibleMixed Γ I → ℝ)
    (c η : AdmissibleMixed Γ I → Circle)
    (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E)) : Prop :=
  ∀ (H : Finset ℤ) (a : ℤ → AdmissibleMixed Γ I) (B : Set (Point (Fin s))),
    MeasurableSet B →
    (∫ x in (fun x => x.1.1) ⁻¹' B,
      ∏ h ∈ H, ((mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 (a h).val : Circle) : ℂ) ∂μ.toMeasure) =
    ∫ x in (fun x => x.1.1) ⁻¹' B,
      ∏ h ∈ H, (siteMultiplier (d (a h)) (c (a h)) (η (a h)) (r (a h))
        (ResidueSpecs.translateValue h x.1.1.1) x.1.1.2.1 : ℂ) *
        (∫ y, (y.2 0 (a h) : ℂ) ∂μ.toMeasure) ∂μ.toMeasure

def restrictedAdmissibleMomentsStatement : Prop :=
  APhaseEstimatesSpec.PhaseResidualFactorization →
  ∀ {s : ℕ} {I E : Type} [Countable I] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (Γ : Set (CharacterExponent (Fin s)))
    (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E)
    (d : AdmissibleMixed Γ I → CharacterComparison) (r : AdmissibleMixed Γ I → ℝ)
    (c η : AdmissibleMixed Γ I → Circle)
    (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E)),
    (∀ a, IsCharacterComparisonAlong N (fun j => mixedValue (w j) (l j) a.val) (d a)) →
    IsBackgroundLimitAlong N t (μ.map (fun x => x.1.1)) →
    Tendsto (fun j => sampleLaw (N j) (w j) (l j) (t j) d j (obs j)) atTop (𝓝 μ) →
    (∀ᵐ x ∂μ.toMeasure, ∀ (h : ℤ) (a : AdmissibleMixed Γ I),
      mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 a.val =
        siteMultiplier (d a) (c a) (η a) (r a)
          (ResidueSpecs.translateValue h x.1.1.1) x.1.1.2.1 * x.2 h a) →
    HasAdmissibleMoments d r c η μ

/-- Convergence in probability under the prefix law of each row. -/
def ConcentratesAt (N : ℕ → ℕ+) (g : ℕ → CoreSpec.CompletePhase) (b : Circle) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => (uniformPrefix (N j)).toMeasure {n | ε < dist (g j n) b})
      atTop (𝓝 0)

/-- When every exponent is admissible and the residual rows concentrate at
constants, no arithmetic factorization input is needed. -/
def restrictedDeterministicMomentsStatement : Prop :=
  ∀ {s : ℕ} {I E : Type} [Countable I] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+)
    (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E)
    (d : AdmissibleMixed (Set.univ : Set (CharacterExponent (Fin s))) I → CharacterComparison)
    (r : AdmissibleMixed (Set.univ : Set (CharacterExponent (Fin s))) I → ℝ)
    (c η : AdmissibleMixed (Set.univ : Set (CharacterExponent (Fin s))) I → Circle)
    (μ : ProbabilityMeasure (SamplePoint s I
      (AdmissibleMixed (Set.univ : Set (CharacterExponent (Fin s))) I) E)),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => sampleLaw (N j) (w j) (l j) (t j) d j (obs j)) atTop (𝓝 μ) →
    (∀ a, ∃ b : Circle, ConcentratesAt N
      (fun j => residualPhase (d a) (fun k => mixedValue (w k) (l k) a.val) j) b) →
    (∀ᵐ x ∂μ.toMeasure, ∀ (h : ℤ)
      (a : AdmissibleMixed (Set.univ : Set (CharacterExponent (Fin s))) I),
      mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 a.val =
        siteMultiplier (d a) (c a) (η a) (r a)
          (ResidueSpecs.translateValue h x.1.1.1) x.1.1.2.1 * x.2 h a) →
    HasAdmissibleMoments d r c η μ

end
end ArithmeticShiftLaws.RestrictedAdmissibleSpec
