import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeKernel
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Filter
open scoped Topology

namespace ComplexShiftLimits.LatticeLiftSpec

open ShiftSpec NoiseSpec LatticeSpec LatticeKernelSpec

noncomputable section

variable {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
variable (b : Module.Basis (Fin m) ℤ Λ)

def projectWord (x : Path (Torus s)) : Path (Torus m) :=
  fun j => torusProjection b (x j)

theorem measurable_projectWord : Measurable (projectWord b) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro i
  have hc : Continuous (fun z : Torus s => torusProjection b z i) := by
    change Continuous (fun z : Torus s => ∏ k : Fin s, z k ^ (b i : ExponentVector s) k)
    exact continuous_finsetProd _ fun k _ => (continuous_apply k).zpow _
  exact hc.measurable.comp (measurable_pi_apply j)

def projectedLaw (X : ProcessLaw (Torus s)) : ProcessLaw (Torus m) :=
  ⟨(X : Measure (Path (Torus s))).map (projectWord b),
    ⟨by rw [Measure.map_apply (measurable_projectWord b) MeasurableSet.univ]; simp⟩⟩

def wordCharacter {n : ℕ} (F : Finset ℤ) (v : ℤ → ExponentVector n)
    (x : Path (Torus n)) : ℂ :=
  ∏ j ∈ F, (torusCharacter (v j) (x j) : ℂ)

/-- The Haar tag in each fibre, in the coordinates of a right inverse. -/
def tagWord (σ : Torus m → Torus s) (hσ : IsMeasurableTorusSection b σ)
    (x : Path (Torus s)) : Path (torusKernel b) :=
  fun j => ⟨(σ (torusProjection b (x j)))⁻¹ * x j, by
    change torusProjection b ((σ (torusProjection b (x j)))⁻¹ * x j) = 1
    rw [map_mul, map_inv, hσ.2 _, inv_mul_cancel]⟩

def canonicalTorusSectionStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ), IsMeasurableTorusSection b (torusSection b)

def torusLiftSectionIndependentStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) {σ : Torus m → Torus s}
    (hσ : IsMeasurableTorusSection b σ),
    torusLiftKernelWithSection b σ hσ.1 = torusLiftKernel b

def torusLiftConditionalProductStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (w : Path (Torus m)),
    torusLiftKernel b w = Measure.infinitePi (fun j => torusFibreKernel b (w j)) ∧
    (torusLiftKernel b w).map (projectWord b) = Measure.dirac w

def torusLiftOffLatticeMomentStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (W : ProcessLaw (Torus m))
    (F : Finset ℤ) (v : ℤ → ExponentVector s),
    (∃ j ∈ F, v j ∉ Λ) → mixedTorusMoment (torusLiftLaw b W) F v = 0

def torusLiftOnLatticeMomentStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (W : ProcessLaw (Torus m))
    (F : Finset ℤ) (u : ℤ → ExponentVector m),
    mixedTorusMoment (torusLiftLaw b W) F (fun j => latticeRowMap b (u j)) =
      mixedTorusMoment W F u

/-- An exponent belonging to the lattice at each tested site has unique basis
coordinates there. -/
def torusLiftMomentCoordinatesStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (F : Finset ℤ) (v : ℤ → ExponentVector s),
    (∀ j ∈ F, v j ∈ Λ) →
      ∃ u : ℤ → ExponentVector m, ∀ j ∈ F, latticeRowMap b (u j) = v j

def torusLawReconstructionStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (X : ProcessLaw (Torus s)), characterLattice X ≤ Λ → X = torusLiftLaw b (projectedLaw b X)

def projectedFullLatticeStatement : Prop :=
  ∀ {s m : ℕ} (X : ProcessLaw (Torus s))
    (b : Module.Basis (Fin m) ℤ (characterLattice X)),
    characterLattice (projectedLaw b X) = ⊤

def torusLiftTagLawStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) {σ : Torus m → Torus s}
    (hσ : IsMeasurableTorusSection b σ) (W : ProcessLaw (Torus m)),
    ((torusLiftLaw b W : ProcessLaw (Torus s)) : Measure _).map
        (fun x => (projectWord b x, tagWord b σ hσ x)) =
      (W : Measure _).prod
        (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure _)

/-- Indicators of measurable events in the extra coordinates form determining
weights. This statement allows arbitrary measurable spaces for those coordinates. -/
def weightedTorusLiftTagLawStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) {σ : Torus m → Torus s}
    (hσ : IsMeasurableTorusSection b σ)
    {A : Type*} [MeasurableSpace A] (μ : ProbabilityMeasure (Path (Torus s) × A)),
    (∀ (F : Finset ℤ) (v : ℤ → ExponentVector s), (∃ j ∈ F, v j ∉ Λ) →
      ∀ (U : Set A), MeasurableSet U →
        (∫ p in Prod.snd ⁻¹' U, wordCharacter F v p.1 ∂(μ : Measure _)) = 0) →
    (μ : Measure (Path (Torus s) × A)).map (fun p => ((projectWord b p.1, p.2), tagWord b σ hσ p.1)) =
      ((μ : Measure (Path (Torus s) × A)).map (fun p => (projectWord b p.1, p.2))).prod
        (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure _)

/-- A family of weights determines the finite complex integrals over events
in the extra coordinates, for bounded measurable integrands. -/
def DeterminesWeightedMoments {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    (μ : Measure (B × A)) (weights : Set (A → ℂ)) : Prop :=
  ∀ (g : B × A → ℂ), Measurable g → (∀ p, ‖g p‖ ≤ 1) →
    (∀ w ∈ weights, (∫ p, w p.2 * g p ∂μ) = 0) →
    ∀ (U : Set A), MeasurableSet U →
      (∫ p in Prod.snd ⁻¹' U, g p ∂μ) = 0

def determiningWeightsTorusLiftTagLawStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) {σ : Torus m → Torus s}
    (hσ : IsMeasurableTorusSection b σ)
    {A : Type*} [MeasurableSpace A] (μ : ProbabilityMeasure (Path (Torus s) × A))
    (weights : Set (A → ℂ)),
    DeterminesWeightedMoments (μ : Measure (Path (Torus s) × A)) weights →
    (∀ (F : Finset ℤ) (v : ℤ → ExponentVector s), (∃ j ∈ F, v j ∉ Λ) →
      ∀ w ∈ weights, (∫ p, w p.2 * wordCharacter F v p.1
        ∂(μ : Measure (Path (Torus s) × A))) = 0) →
    (μ : Measure (Path (Torus s) × A)).map
        (fun p => ((projectWord b p.1, p.2), tagWord b σ hσ p.1)) =
      ((μ : Measure (Path (Torus s) × A)).map (fun p => (projectWord b p.1, p.2))).prod
        (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure _)

/-- A bounded pointwise approximation of each generating event by test
weights is enough. The constant weight gives the total integral. -/
def determiningWeightsOfGeneratingEventsStatement : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [mA : MeasurableSpace A]
    (μ : Measure (B × A)) [IsFiniteMeasure μ]
    (weights : Set (A → ℂ)) (events : Set (Set A)),
    mA = MeasurableSpace.generateFrom events → IsPiSystem events →
    (fun _ => 1) ∈ weights →
    (∀ U ∈ events, ∃ w : ℕ → A → ℂ, (∀ n, w n ∈ weights ∧ Measurable (w n)) ∧
      (∀ n a, ‖w n a‖ ≤ 1) ∧
      ∀ a, Tendsto (fun n => w n a) atTop (𝓝 (U.indicator (fun _ => 1) a))) →
    DeterminesWeightedMoments μ weights

/-- The full marked law can be sampled by adjoining independent tags to the
joint projected word and mark, then translating the tags in every fibre. -/
def weightedTorusLiftLawStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) {σ : Torus m → Torus s}
    (_hσ : IsMeasurableTorusSection b σ)
    {A : Type*} [MeasurableSpace A] (μ : ProbabilityMeasure (Path (Torus s) × A))
    (weights : Set (A → ℂ)),
    DeterminesWeightedMoments (μ : Measure (Path (Torus s) × A)) weights →
    (∀ (F : Finset ℤ) (v : ℤ → ExponentVector s), (∃ j ∈ F, v j ∉ Λ) →
      ∀ w ∈ weights, (∫ p, w p.2 * wordCharacter F v p.1
        ∂(μ : Measure (Path (Torus s) × A))) = 0) →
    μ.toMeasure =
      (((μ : Measure (Path (Torus s) × A)).map
          (fun p => (projectWord b p.1, p.2))).prod
        (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure (Path (torusKernel b)))).map
          (fun p => ((fun j => σ (p.1.1 j) * (p.2 j : Torus s)), p.1.2))

/-- Indicator tests on a generating residue π-system times real continuous
position weights determine the marked moments. -/
def residuePositionWeightsDetermineStatement : Prop :=
  ∀ {B R V : Type*} [MeasurableSpace B] [mR : MeasurableSpace R]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (B × (R × V))) [IsFiniteMeasure μ]
    (cylinders : Set (Set R)), mR = MeasurableSpace.generateFrom cylinders →
    IsPiSystem cylinders → Set.univ ∈ cylinders →
    DeterminesWeightedMoments μ
      {w | ∃ U ∈ cylinders, ∃ f : C(V, ℝ),
        w = fun p => U.indicator (fun _ => (f p.2 : ℂ)) p.1}

abbrev projectWordType := type_of% @projectWord
abbrev projectedLawType := type_of% @projectedLaw
abbrev wordCharacterType := type_of% @wordCharacter
abbrev tagWordType := type_of% @tagWord
abbrev DeterminesWeightedMomentsType := type_of% @DeterminesWeightedMoments

end

end ComplexShiftLimits.LatticeLiftSpec
