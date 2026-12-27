import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LocalDecomposition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_05

noncomputable section
universe u
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace Specs.JointAnalysis.AN03.C05_07
open _root_.D11.Ch03 _root_.D11.Ch13.RegularMeasureDifferentiation
open _root_.D11.Ch13.MeasureDifferentiation _root_.D11.Ch14.ScalarInterfaces
open _root_.D11.Ch13.RegularShrinking
open Specs.D11.Ch03.LebesgueMeasures Specs.D11.Ch14.ExtendedSignedVariant
open Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned
open Specs.D11.Ch13.AveragesMaximalDefinition

/-- Both classes of sets use inverse real volume acting on the scalar. -/
def Limits {n : ℕ} [NeZero n] {K : Type} [RCLike K]
    (v : Set (Point n) → K) (a : K) (x : Point n) : Prop :=
  ScalarNiceLimit v a x ∧
  ∀ {ι : Type u} (l : Filter ι) (e : ι → Point n ≃ᵢ Point n) (s : ι → ℝ),
    (∀ i, 0 < s i) → (∀ i, x ∈ closedCube (e i) (s i)) → Tendsto s l (𝓝 0) →
    (∀ i, 0 < lebesgue_value n (closedCube (e i) (s i)) ∧
      lebesgue_value n (closedCube (e i) (s i)) < ∞) ∧
    Tendsto (fun i => (lebesgue_value n (closedCube (e i) (s i))).toReal⁻¹ •
      v (closedCube (e i) (s i))) l (𝓝 a)

def Conclusion {n : ℕ} [NeZero n] {K : Type} [RCLike K]
    [MeasurableSpace K] [BorelSpace K]
    (v w : Set (Point n) → K) (σ : Measure (Point n)) (f : Point n → K) : Prop :=
  locallyIntegrable_value f ∧ IsFiniteMeasureOnCompacts σ ∧
  ∃ N : Set (Point n), MeasurableSet[lebesgueSpace_value n] N ∧ lebesgue_value n N = 0 ∧
    ∀ x ∉ N, Limits.{u} v (f x) x ∧ Limits.{u} w 0 x ∧
      Limits.{u} (fun E => (σ E).toReal) 0 x

def positive : Prop :=
  ∀ {n : ℕ} [NeZero n] (ν : Measure (Point n))
    [IsFiniteMeasureOnCompacts ν] [Measure.OuterRegular ν],
    (∃ f σ, DensityDecomposition ν σ f) ∧
    ∀ f σ, DensityDecomposition ν σ f →
      Conclusion.{u} (fun E => (ν E).toReal) (fun E => (σ E).toReal) σ f

def signed : Prop :=
  ∀ {n : ℕ} [NeZero n] (ν : ExtendedSignedMeasure (Point n))
    [IsFiniteMeasureOnCompacts (variation_value ν)] [Measure.OuterRegular (variation_value ν)],
    ∃ a s f, Decomposition ν volume a s ∧ Density volume a f ∧
      SignedLocallyFinite ν ∧ SignedLocallyFinite s ∧
      Conclusion.{u} (signedValue ν) (signedValue s) (variation_value s) f

def complex : Prop :=
  ∀ {n : ℕ} [NeZero n] (ν : ComplexMeasure (Point n))
    [IsFiniteMeasureOnCompacts ν.variation] [Measure.OuterRegular ν.variation],
    ∃ a s f, Specs.D11.Ch15.LebesgueDecompositionFiniteTarget.Decomposition ν volume a s ∧
      Specs.D11.Ch15.LebesgueDecompositionSigmaFinite.ScalarDensity volume a f ∧
      Conclusion.{u} (fun E => ν E) (fun E => s E) s.variation f

def signed_given : Prop :=
  ∀ {n : ℕ} [NeZero n] (ν a s : ExtendedSignedMeasure (Point n))
    [IsFiniteMeasureOnCompacts (variation_value ν)] [Measure.OuterRegular (variation_value ν)],
    (∀ E, ν.value E = a.value E + s.value E) →
    variation_value a ≪ volume → variation_value s ⟂ₘ volume →
    ∀ (f g : Point n → ℝ), Density volume a f →
    @Measurable _ _ (lebesgueSpace_value n) _ g → f =ᵐ[lebesgue_value n] g →
    SignedLocallyFinite ν ∧ SignedLocallyFinite s ∧
    Conclusion.{u} (signedValue ν) (signedValue s) (variation_value s) g

def complex_given : Prop :=
  ∀ {n : ℕ} [NeZero n] (ν a s : ComplexMeasure (Point n))
    [IsFiniteMeasureOnCompacts ν.variation] [Measure.OuterRegular ν.variation],
    ν = a + s → a.variation ≪ volume → s.variation ⟂ₘ volume →
    ∀ (g : Point n → ℂ), @Measurable _ _ (lebesgueSpace_value n) _ g →
    Integrable g (lebesgue_value n) →
    (∀ E, MeasurableSet E → a E = ∫ y in E, g y ∂lebesgue_value n) →
    Conclusion.{u} (fun E => ν E) (fun E => s E) s.variation g

end Specs.JointAnalysis.AN03.C05_07
