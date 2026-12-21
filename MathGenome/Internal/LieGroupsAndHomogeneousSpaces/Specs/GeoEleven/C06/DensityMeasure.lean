import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityDefs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Regular

open Set MeasureTheory Module
open scoped Manifold ContDiff ENNReal

namespace Specs.GeoEleven.DensityMeasure

open DensityDefs

section Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M]

/-- Integration in one chart. The reference Lebesgue measure gives mass one to
the parallelepiped of the same basis used to evaluate the density. -/
noncomputable def chartIntegral {ι : Type} [Fintype ι]
    (b : Basis ι ℝ E) (d : DensityFieldValue (M := M) 𝓘(ℝ, E))
    (p : M) (s : Set M) : ℝ≥0∞ :=
  ∫⁻ y in (extChartAt 𝓘(ℝ, E) p) '' s,
    ENNReal.ofReal (chartCoefficientValue 𝓘(ℝ, E) d b p
      ((extChartAt 𝓘(ℝ, E) p).symm y)) ∂b.addHaar

/-- The measure agrees with density integration on all Borel subsets of each chart. -/
def IsDensityMeasure (d : DensityFieldValue (M := M) 𝓘(ℝ, E)) (μ : Measure M) : Prop :=
  ∀ (p : M) (s : Set M), MeasurableSet s → s ⊆ (extChartAt 𝓘(ℝ, E) p).source →
    μ s = chartIntegral (Module.finBasis ℝ E) d p s

def chartIntegralType := type_of% (@chartIntegral)
def IsDensityMeasureType := type_of% (@IsDensityMeasure)

def chartIntegral_overlapStatement [BorelSpace M] [SecondCountableTopology M] [T2Space M] : Prop :=
  ∀ (d : DensityFieldValue (M := M) 𝓘(ℝ, E)) (p q : M) (s : Set M),
    MeasurableSet s → s ⊆ (extChartAt 𝓘(ℝ, E) p).source →
    s ⊆ (extChartAt 𝓘(ℝ, E) q).source →
    chartIntegral (Module.finBasis ℝ E) d p s = chartIntegral (Module.finBasis ℝ E) d q s

def existsUnique_densityMeasureStatement [BorelSpace M] [SecondCountableTopology M] [T2Space M] : Prop :=
  ∀ (d : DensityFieldValue (M := M) 𝓘(ℝ, E)),
    SmoothFieldValue 𝓘(ℝ, E) d → PositiveFieldValue 𝓘(ℝ, E) d →
    ∃! μ : Measure M, IsDensityMeasure d μ

def densityMeasure_regularStatement [BorelSpace M] [SecondCountableTopology M] [T2Space M] : Prop :=
  ∀ (d : DensityFieldValue (M := M) 𝓘(ℝ, E)) (μ : Measure M),
    SmoothFieldValue 𝓘(ℝ, E) d → PositiveFieldValue 𝓘(ℝ, E) d →
    IsDensityMeasure d μ → μ.Regular ∧ μ.InnerRegular ∧
      (∀ s : Set M, IsCompact s → μ s < ⊤) ∧
      (∀ s : Set M, IsOpen s → s.Nonempty → 0 < μ s)

def densityMeasure_smulStatement [BorelSpace M] [SecondCountableTopology M] [T2Space M] : Prop :=
  ∀ (d u : DensityFieldValue (M := M) 𝓘(ℝ, E)) (μ : Measure M) (a : ℝ),
    0 < a → IsDensityMeasure d μ →
    (∀ (x : M) {ι : Type} [Fintype ι] (b : Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x)),
      (u x).val b = a * (d x).val b) →
    IsDensityMeasure u (ENNReal.ofReal a • μ)

end Manifold

def chartIntegral_overlapType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M],
    chartIntegral_overlapStatement (E := E) (M := M)

def existsUnique_densityMeasureType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M],
    existsUnique_densityMeasureStatement (E := E) (M := M)

def densityMeasure_regularType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M],
    densityMeasure_regularStatement (E := E) (M := M)

def densityMeasure_smulType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M],
    densityMeasure_smulStatement (E := E) (M := M)

section Product

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local instance : ChartedSpace (E × F) (M × N) :=
  inferInstanceAs (ChartedSpace (ModelProd E F) (M × N))

local instance : IsManifold 𝓘(ℝ, E × F) ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) M N

/-- Product density values in the canonical product splitting of the tangent space. -/
def densityMeasure_prodStatement
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] : Prop :=
  ∀ (d : DensityFieldValue (M := M) 𝓘(ℝ, E))
    (u : DensityFieldValue (M := N) 𝓘(ℝ, F))
    (v : DensityFieldValue (M := M × N) 𝓘(ℝ, E × F))
    (μ : Measure M) (ν : Measure N),
    SmoothFieldValue 𝓘(ℝ, E) d → PositiveFieldValue 𝓘(ℝ, E) d →
    SmoothFieldValue 𝓘(ℝ, F) u → PositiveFieldValue 𝓘(ℝ, F) u →
    IsDensityMeasure d μ → IsDensityMeasure u ν →
    (∀ z : M × N, ((v z).val : FrameValues (TangentSpace 𝓘(ℝ, E × F) z)) =
      (productValues (d z.1) (u z.2) : FrameValues _)) →
    IsDensityMeasure v (μ.prod ν)

end Product

def densityMeasure_prodType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N],
    densityMeasure_prodStatement (E := E) (F := F) (M := M) (N := N)


end Specs.GeoEleven.DensityMeasure
