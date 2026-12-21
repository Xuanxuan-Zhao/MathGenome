import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory Module
open scoped ContDiff Manifold ENNReal

namespace Specs.GeoEleven.DensityChange
open DensityDefs DensityMeasure

variable {E F G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P]

local notation "𝕀" => 𝓘(ℝ, E)
local notation "𝕁" => 𝓘(ℝ, F)
local notation "𝕂" => 𝓘(ℝ, G)

def absJacobian_continuousOnStatement : Prop :=
  ∀ (h : finrank ℝ E = finrank ℝ F) (f : M → N) (s : Set M)
    (d : DensityFieldValue (M := M) 𝕀) (u : DensityFieldValue (M := N) 𝕁),
    IsOpen s → ContMDiffOn 𝕀 𝕁 ∞ f s →
    SmoothFieldValue 𝕀 d → SmoothFieldValue 𝕁 u →
    PositiveFieldValue 𝕀 d → PositiveFieldValue 𝕁 u →
    ContinuousOn (absJacobianValue 𝕀 𝕁 h f d u) s

def absJacobian_compStatement : Prop :=
  ∀ (h : finrank ℝ E = finrank ℝ F) (k : finrank ℝ F = finrank ℝ G)
    (f : M → N) (g : N → P) (d : DensityFieldValue (M := M) 𝕀)
    (u : DensityFieldValue (M := N) 𝕁) (v : DensityFieldValue (M := P) 𝕂) (x : M),
    PositiveFieldValue 𝕀 d → PositiveFieldValue 𝕁 u →
    MDifferentiableAt 𝕀 𝕁 f x → MDifferentiableAt 𝕁 𝕂 g (f x) →
    absJacobianValue 𝕀 𝕂 (h.trans k) (g ∘ f) d v x =
      absJacobianValue 𝕁 𝕂 k g u v (f x) * absJacobianValue 𝕀 𝕁 h f d u x

/-- Pullback on the domain where the differential is invertible. -/
noncomputable def pullbackDensity (f : M → N) (s : Set M)
    (hf : ∀ x ∈ s, (mfderiv 𝕀 𝕁 f x).IsInvertible)
    (u : DensityFieldValue (M := N) 𝕁) (x : s) : DensityValue (TangentSpace 𝕀 x.1) :=
  pullbackValue (hf x.1 x.2).choose.toLinearEquiv (u (f x.1))

def pullbackDensityType := type_of% (@pullbackDensity)

def pullbackDensity_applyStatement : Prop :=
  ∀ (h : finrank ℝ E = finrank ℝ F) (f : M → N) (s : Set M)
    (hf : ∀ x ∈ s, (mfderiv 𝕀 𝕁 f x).IsInvertible)
    (d : DensityFieldValue (M := M) 𝕀) (u : DensityFieldValue (M := N) 𝕁),
    PositiveFieldValue 𝕀 d →
    ∀ (x : s) {ι : Type} [Fintype ι] (b : Basis ι ℝ (TangentSpace 𝕀 x.1)),
      (pullbackDensity f s hf u x).val b =
        absJacobianValue 𝕀 𝕁 h f d u x.1 * (d x.1).val b

def pullbackDensity_positiveStatement : Prop :=
  ∀ (f : M → N) (s : Set M) (hf : ∀ x ∈ s, (mfderiv 𝕀 𝕁 f x).IsInvertible)
    (u : DensityFieldValue (M := N) 𝕁), PositiveFieldValue 𝕁 u →
    ∀ x : s, IsPositiveValue (pullbackDensity f s hf u x)

/-- Smoothness of the pullback coefficients on the intersections of chart domains
with the open domain of the map. Values of the coefficient elsewhere are irrelevant. -/
def pullbackDensity_smoothStatement : Prop :=
  ∀ (f : M → N) (s : Set M)
    (hf : ∀ x ∈ s, (mfderiv 𝕀 𝕁 f x).IsInvertible)
    (u : DensityFieldValue (M := N) 𝕁)
    (v : DensityFieldValue (M := M) 𝕀),
    IsOpen s → ContMDiffOn 𝕀 𝕁 ∞ f s → SmoothFieldValue 𝕁 u →
    (∀ x : s, v x.1 = pullbackDensity f s hf u x) →
    ∀ p : M, ContMDiffOn 𝕀 𝓘(ℝ, ℝ) ∞
      (chartCoefficientValue 𝕀 v (Module.finBasis ℝ E) p) (s ∩ (extChartAt 𝕀 p).source)

def isInvertible_mfderiv_openDiffeomorphStatement : Prop :=
  ∀ (f : OpenPartialHomeomorph M N),
    ContMDiffOn 𝕀 𝕁 ∞ f f.source → ContMDiffOn 𝕁 𝕀 ∞ f.symm f.target →
    ∀ x ∈ f.source, (mfderiv 𝕀 𝕁 f x).IsInvertible

section Measure

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]

def densityMeasure_imageStatement : Prop :=
  ∀ (h : finrank ℝ E = finrank ℝ F) (f : OpenPartialHomeomorph M N)
    (d : DensityFieldValue (M := M) 𝕀) (u : DensityFieldValue (M := N) 𝕁)
    (μ : Measure M) (ν : Measure N),
    ContMDiffOn 𝕀 𝕁 ∞ f f.source → ContMDiffOn 𝕁 𝕀 ∞ f.symm f.target →
    SmoothFieldValue 𝕀 d → SmoothFieldValue 𝕁 u →
    PositiveFieldValue 𝕀 d → PositiveFieldValue 𝕁 u →
    IsDensityMeasure d μ → IsDensityMeasure u ν →
    ∀ s : Set M, MeasurableSet s → s ⊆ f.source →
      ν (f '' s) = ∫⁻ x in s, ENNReal.ofReal (absJacobianValue 𝕀 𝕁 h f d u x) ∂μ

def densityMeasure_lintegral_imageStatement : Prop :=
  ∀ (h : finrank ℝ E = finrank ℝ F) (f : OpenPartialHomeomorph M N)
    (d : DensityFieldValue (M := M) 𝕀) (u : DensityFieldValue (M := N) 𝕁)
    (μ : Measure M) (ν : Measure N),
    ContMDiffOn 𝕀 𝕁 ∞ f f.source → ContMDiffOn 𝕁 𝕀 ∞ f.symm f.target →
    SmoothFieldValue 𝕀 d → SmoothFieldValue 𝕁 u →
    PositiveFieldValue 𝕀 d → PositiveFieldValue 𝕁 u →
    IsDensityMeasure d μ → IsDensityMeasure u ν →
    ∀ (s : Set M), MeasurableSet s → s ⊆ f.source →
    ∀ (g : N → ℝ≥0∞), Measurable g →
      (∫⁻ y in f '' s, g y ∂ν) =
        ∫⁻ x in s, ENNReal.ofReal (absJacobianValue 𝕀 𝕁 h f d u x) * g (f x) ∂μ

def densityMeasure_integral_imageStatement : Prop :=
  ∀ (h : finrank ℝ E = finrank ℝ F) (f : OpenPartialHomeomorph M N)
    (d : DensityFieldValue (M := M) 𝕀) (u : DensityFieldValue (M := N) 𝕁)
    (μ : Measure M) (ν : Measure N),
    ContMDiffOn 𝕀 𝕁 ∞ f f.source → ContMDiffOn 𝕁 𝕀 ∞ f.symm f.target →
    SmoothFieldValue 𝕀 d → SmoothFieldValue 𝕁 u →
    PositiveFieldValue 𝕀 d → PositiveFieldValue 𝕁 u →
    IsDensityMeasure d μ → IsDensityMeasure u ν →
    ∀ (s : Set M), MeasurableSet s → s ⊆ f.source →
    ∀ (g : N → ℝ), IntegrableOn g (f '' s) ν →
      (∫ y in f '' s, g y ∂ν) =
        ∫ x in s, absJacobianValue 𝕀 𝕁 h f d u x * g (f x) ∂μ

def densityMeasure_preservingStatement : Prop :=
  ∀ (h : finrank ℝ E = finrank ℝ F) (f : OpenPartialHomeomorph M N)
    (hf : ∀ x ∈ f.source, (mfderiv 𝕀 𝕁 f x).IsInvertible)
    (d : DensityFieldValue (M := M) 𝕀) (u : DensityFieldValue (M := N) 𝕁)
    (μ : Measure M) (ν : Measure N),
    ContMDiffOn 𝕀 𝕁 ∞ f f.source → ContMDiffOn 𝕁 𝕀 ∞ f.symm f.target →
    SmoothFieldValue 𝕀 d → SmoothFieldValue 𝕁 u →
    PositiveFieldValue 𝕀 d → PositiveFieldValue 𝕁 u →
    IsDensityMeasure d μ → IsDensityMeasure u ν →
    (∀ x : f.source, pullbackDensity f f.source hf u x = d x.1) →
    Measure.map f (μ.restrict f.source) = ν.restrict f.target

end Measure


def absJacobian_continuousOnType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
    absJacobian_continuousOnStatement (E := E) (F := F) (M := M) (N := N)

def absJacobian_compType : Prop :=
  ∀ {E F G M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    [TopologicalSpace P] [ChartedSpace G P],
    absJacobian_compStatement (E := E) (F := F) (M := M) (N := N) (G := G) (P := P)

def pullbackDensity_applyType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
    pullbackDensity_applyStatement (E := E) (F := F) (M := M) (N := N)

def pullbackDensity_positiveType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
    pullbackDensity_positiveStatement (E := E) (F := F) (M := M) (N := N)

def pullbackDensity_smoothType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
    pullbackDensity_smoothStatement (E := E) (F := F) (M := M) (N := N)

def isInvertible_mfderiv_openDiffeomorphType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
    isInvertible_mfderiv_openDiffeomorphStatement (E := E) (F := F) (M := M) (N := N)

def densityMeasure_imageType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N],
    densityMeasure_imageStatement (E := E) (F := F) (M := M) (N := N)

def densityMeasure_lintegral_imageType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N],
    densityMeasure_lintegral_imageStatement (E := E) (F := F) (M := M) (N := N)

def densityMeasure_integral_imageType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N],
    densityMeasure_integral_imageStatement (E := E) (F := F) (M := M) (N := N)

def densityMeasure_preservingType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N],
    densityMeasure_preservingStatement (E := E) (F := F) (M := M) (N := N)

end Specs.GeoEleven.DensityChange
