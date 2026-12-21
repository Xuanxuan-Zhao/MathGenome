import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set MeasureTheory
open scoped ContDiff Manifold

namespace GeoEleven

variable {P E V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of Taylor series in the second variable whose coefficients are jointly continuous. -/
def HasContinuousPartialTaylorOn (f : P → E → V)
    (D : P → E → FormalMultilinearSeries ℝ E V) (U : Set P) (W : Set E) : Prop :=
  (∀ p ∈ U, HasFTaylorSeriesUpToOn ∞ (f p) (D p) W) ∧
  ∀ n : ℕ, ContinuousOn (fun q : P × E => D q.1 q.2 n) (U ×ˢ W)

/-- On each parameter neighborhood, the family locally extends in the coordinate variable,
with jointly continuous derivatives of every order in that variable. -/
def HasLocalPartialSmoothExtensions (f : P → E → V) (s : Set E) : Prop :=
  ∀ p : P, ∀ x ∈ s, ∃ (U : Set P) (W : Set E) (g : P → E → V)
    (D : P → E → FormalMultilinearSeries ℝ E V),
    IsOpen U ∧ p ∈ U ∧ IsOpen W ∧ x ∈ W ∧
    HasContinuousPartialTaylorOn g D U W ∧ ∀ q ∈ U, EqOn (g q) (f q) (s ∩ W)

end GeoEleven

namespace Specs.GeoEleven.SmoothParameterIntegral

open _root_.GeoEleven

/-- Integration over a compact parameter space preserves smoothness in coordinates, including
relative chart domains with unique derivatives. All derivatives are Bochner integrals. -/
def integral_contDiffOn_and_iteratedFDerivWithinType : Prop :=
  ∀ {P E V : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : Measure P) [IsFiniteMeasure μ] {s : Set E} {f : P → E → V} {a : P → ℝ},
    UniqueDiffOn ℝ s → HasLocalPartialSmoothExtensions f s → Continuous a →
    (∀ x ∈ s, HasSmoothExtensionAt (fun y => ∫ p, a p • f p y ∂μ) s x) ∧
    ContDiffOn ℝ ∞ (fun y => ∫ p, a p • f p y ∂μ) s ∧
    ∀ (n : ℕ) (x : E), x ∈ s →
      Integrable (fun p => a p • iteratedFDerivWithin ℝ n (f p) s x) μ ∧
      iteratedFDerivWithin ℝ n (fun y => ∫ p, a p • f p y ∂μ) s x =
        ∫ p, a p • iteratedFDerivWithin ℝ n (f p) s x ∂μ

/-- With a boundaryless source model, ordinary smoothness supplies the local extensions
used by the integration theorem. -/
def ambientSmooth_of_contMDiff_boundarylessType : Prop :=
  ∀ {M A V H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : ModelWithCorners ℝ A H) [I.Boundaryless] [IsManifold I ∞ M] {f : M → V},
    ContMDiff I 𝓘(ℝ, V) ∞ f → AmbientSmooth I 𝓘(ℝ, V) f

/-- The manifold case in the volume's ambient-extension convention. The derivative formula
uses the full coordinate tangent space, also at boundary points. -/
def integral_ambientSmooth_and_chartDerivativesType : Prop :=
  ∀ {P M A E V H K : Type*}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace H] [TopologicalSpace K] [ChartedSpace H P] [ChartedSpace K M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (I : ModelWithCorners ℝ A H) (J : ModelWithCorners ℝ E K)
    (μ : Measure P) [IsFiniteMeasure μ] {f : P × M → V} {a : P → ℝ},
    AmbientSmooth (I.prod J) 𝓘(ℝ, V) f → Continuous a →
    AmbientSmooth J 𝓘(ℝ, V) (fun x => ∫ p, a p • f (p, x) ∂μ) ∧
    ContMDiff J 𝓘(ℝ, V) ∞ (fun x => ∫ p, a p • f (p, x) ∂μ) ∧
    ∀ (x : M) (n : ℕ),
      Integrable (fun p => a p • iteratedFDerivWithin ℝ n
        (fun z => f (p, (extChartAt J x).symm z)) (extChartAt J x).target (extChartAt J x x)) μ ∧
      iteratedFDerivWithin ℝ n
        (fun z => ∫ p, a p • f (p, (extChartAt J x).symm z) ∂μ)
        (extChartAt J x).target (extChartAt J x x) =
        ∫ p, a p • iteratedFDerivWithin ℝ n
          (fun z => f (p, (extChartAt J x).symm z)) (extChartAt J x).target (extChartAt J x x) ∂μ

/-- For an ambient-smooth atlas in the variable being differentiated, the formula holds at
every point of each preferred chart's target. -/
def integral_iteratedFDerivWithin_extChartAtType : Prop :=
  ∀ {P M A E V H K : Type*}
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace M] [TopologicalSpace H] [TopologicalSpace K]
    [ChartedSpace H P] [ChartedSpace K M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (I : ModelWithCorners ℝ A H) (J : ModelWithCorners ℝ E K)
    (μ : Measure P) [IsFiniteMeasure μ] {f : P × M → V} {a : P → ℝ},
    HasAmbientSmoothAtlas J M → AmbientSmooth (I.prod J) 𝓘(ℝ, V) f → Continuous a →
    ∀ (x : M) (n : ℕ) (y : E), y ∈ (extChartAt J x).target →
      Integrable (fun p => a p • iteratedFDerivWithin ℝ n
        (fun z => f (p, (extChartAt J x).symm z)) (extChartAt J x).target y) μ ∧
      iteratedFDerivWithin ℝ n
        (fun z => ∫ p, a p • f (p, (extChartAt J x).symm z) ∂μ)
        (extChartAt J x).target y =
        ∫ p, a p • iteratedFDerivWithin ℝ n
          (fun z => f (p, (extChartAt J x).symm z)) (extChartAt J x).target y ∂μ

end Specs.GeoEleven.SmoothParameterIntegral
