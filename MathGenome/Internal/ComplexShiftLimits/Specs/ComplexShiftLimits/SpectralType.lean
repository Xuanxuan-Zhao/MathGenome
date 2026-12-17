import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.OrbitDensity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterOrbits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WrappedTop

open MeasureTheory
open scoped ComplexInnerProductSpace

namespace ComplexShiftLimits.SpectralTypeSpec

noncomputable section

abbrev haar : Measure Circle := OrbitDensitySpec.haar

/-- A finite measure concentrated on a countable set, allowing the zero measure. -/
def PurePoint (σ : FiniteMeasure Circle) : Prop :=
  ∃ s : Set Circle, s.Countable ∧ (σ : Measure Circle) sᶜ = 0

def Mixed (σ : FiniteMeasure Circle) : Prop :=
  ∃ (p a : FiniteMeasure Circle), PurePoint p ∧
    (a : Measure Circle) ≪ haar ∧
    (σ : Measure Circle) = (p : Measure Circle) + (a : Measure Circle)

def UnitaryMixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ F : H, ∃ σ : FiniteMeasure Circle, Mixed σ ∧
    OrbitDensitySpec.IsUnitarySpectralMeasure U F σ

def RealizationMixed {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X → X) : Prop :=
  ∃ (h : MeasurePreserving S μ μ) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
    U.toLinearIsometry = Lp.compMeasurePreservingₗᵢ ℂ S h ∧ UnitaryMixed U

def ObservedMixed {E : Type*} [MeasurableSpace E]
    (μ : Measure (ShiftSpec.Path E)) : Prop :=
  ∀ F : Lp ℂ 2 μ, ∃ σ : FiniteMeasure Circle, Mixed σ ∧
    SpectralDataSpec.IsSpectralMeasure F σ

/-- The actual spectral measure of multiplication by a circle-valued function. -/
def multiplierMeasureStatement : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {ν : Measure X} (g : Lp ℂ 2 ν)
    {m : X → Circle}, Measurable m →
    ∃ σ : FiniteMeasure Circle,
      (σ : Measure Circle) =
        (ν.withDensity (fun x => ENNReal.ofReal (‖g x‖ ^ 2))).map m ∧
      ∀ n : ℤ, SpectralDataSpec.circleMoment σ n =
        ∫ x, (m x : ℂ) ^ n * (g x * star (g x)) ∂ν

/-- The positive-degree nonconstant scalar multipliers give absolutely continuous
measures on a random top, and the constant multipliers give point measures. -/
def scalarMultiplierTypeStatement : Prop :=
  ∀ (ν : Measure Circle) (g : Lp ℂ 2 ν) (c : Circle) (b : ℤ)
    (σ : FiniteMeasure Circle),
    (σ : Measure Circle) =
      (ν.withDensity (fun t => ENNReal.ofReal (‖g t‖ ^ 2))).map
        (fun t => c * t ^ b) →
    (b = 0 → PurePoint σ) ∧ (b ≠ 0 → ν ≪ haar → (σ : Measure Circle) ≪ haar)

open CharacterOrbitsSpec in
/-- One polynomial with an arbitrary fixed top, including degree zero. Use a
residue depth with no cap at active good primes, the finite cap at bad primes,
and cap zero at omitted primes to obtain the paper's raw residue group. -/
def frozenBackgroundStatement : Prop :=
  ∀ (d : ResidueFourierSpec.Depth) (k : ℕ) (t : Circle),
    RealizationMixed (backgroundMeasure d (m := 1) (fun _ => k))
      (backgroundShift (fun _ => t))

open CharacterOrbitsSpec in
/-- The law of the leading phase is unrestricted at degree zero. In positive
degree the assumption is supplied by Haar or the wrapped leading law. -/
def randomBackgroundStatement : Prop :=
  ∀ (d : ResidueFourierSpec.Depth) (k : ℕ) (ν : Measure (Fin 1 → Circle))
      [IsProbabilityMeasure ν],
    (0 < k → ν.map (fun t => t 0) ≪ haar) →
    RealizationMixed (randomMeasure d (m := 1) (fun _ => k) ν) randomShift

/-- Adding the independent two-sided innovations preserves the conclusion. -/
def iidExtensionStatement : Prop :=
  ∀ {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) (ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X → X) (e : X ≃ᵐ X), (⇑e : X → X) = S →
    RealizationMixed μ S →
    RealizationMixed (IidErgodicProduct.Specs.law μ ν) (IidErgodicProduct.Specs.shift S)

/-- Restriction to the closed subspace pulled back from an observed path
preserves every signed moment. -/
def observedRestrictionStatement : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} {ρ : Measure (ShiftSpec.Path E)}
    {S : X → X} (observe : X → ShiftSpec.Path E)
    (h : MeasurePreserving observe μ ρ)
    (heq : observe ∘ S =ᵐ[μ] ShiftSpec.shift ∘ observe)
    (hS : MeasurePreserving S μ μ)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
    U.toLinearIsometry = Lp.compMeasurePreservingₗᵢ ℂ S hS →
    ∀ (F : Lp ℂ 2 ρ) (σ : FiniteMeasure Circle),
      OrbitDensitySpec.IsUnitarySpectralMeasure U (Lp.compMeasurePreserving observe h F) σ ↔
        SpectralDataSpec.IsSpectralMeasure F σ

open AbstractMaskSpec in
/-- Fixed-top versions, including the degree-zero case at all top values. -/
def frozenMaskStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t : Circle),
    ObservedMixed (frozenMaskLaw M r ρ k t : Measure (ShiftSpec.Path ℂ))

open AbstractMaskSpec in
def haarMaskStatement : Prop :=
  ∀ M : ResidueMask, ObservedMixed (haarMaskLaw M : Measure (ShiftSpec.Path ℂ))

open ComplexModelSpec in
/-- The observed complex law, in all branches of the classification. -/
def complexModelStatement : Prop :=
  ∀ (m : ComplexModelData), IsAdmissibleComplexModel m →
    ObservedMixed (complexModelLaw m : Measure (ShiftSpec.Path ℂ))

end
end ComplexShiftLimits.SpectralTypeSpec
