import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSubstitution
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open MeasureTheory Set

namespace Specs.OrdinaryV89

abbrev Coordinates (d : ℕ) := Fin d → ℝ

noncomputable def coordinateDerivative {d : ℕ} (F : Coordinates d → Coordinates d)
    (x : Coordinates d) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
    (fderiv ℝ F x).toLinearMap

noncomputable def densityMeasure {d : ℕ} (ρ : Coordinates d → ℝ) :
    Measure (Coordinates d) :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- Equality of the two chart measures on all corresponding Borel subsets of
an overlap is equivalent to the pointwise density transformation law. -/
def chartDensityStatement : Prop :=
  ∀ {d : ℕ} {U V : Set (Coordinates d)} {F : Coordinates d → Coordinates d}
    {ρ σ : Coordinates d → ℝ},
    IsOpen U → IsOpen V → ContDiffOn ℝ 1 F U → InjOn F U → MapsTo F U V →
    ContinuousOn ρ U → ContinuousOn σ V →
    (∀ x ∈ U, 0 < ρ x) → (∀ y ∈ V, 0 < σ y) →
    ((∀ E : Set (Coordinates d), MeasurableSet E → E ⊆ U →
        densityMeasure ρ E = densityMeasure σ (F '' E)) ↔
      ∀ x ∈ U, ρ x = σ (F x) * |(fderiv ℝ F x).det|)

/-- The metric pullback equation gives the transformation law of the
Riemannian volume density at each point. -/
def metricDensityStatement : Prop :=
  ∀ {d : ℕ} {F : Coordinates d → Coordinates d} {x : Coordinates d}
    {G H : Matrix (Fin d) (Fin d) ℝ},
    G.PosDef → H.PosDef →
    G = (coordinateDerivative F x).transpose * H * coordinateDerivative F x →
    Real.sqrt G.det = Real.sqrt H.det * |(fderiv ℝ F x).det|

def height (x : Coordinates 3) : ℝ := x 2
def upperHalfSpace : Set (Coordinates 3) := {x | 0 < height x}

noncomputable def halfSpaceMetric (x : Coordinates 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((height x) ^ 2)⁻¹ • 1

noncomputable def halfSpaceDensity (x : Coordinates 3) : ℝ := ((height x) ^ 3)⁻¹

def halfSpaceDensityStatement : Prop :=
  ∀ x ∈ upperHalfSpace, Real.sqrt (halfSpaceMetric x).det = halfSpaceDensity x

/-- A Riemannian isometry pulls back the metric at its image to the metric
at the source. The statement uses that pointwise condition. -/
def halfSpaceJacobianStatement : Prop :=
  ∀ {F : Coordinates 3 → Coordinates 3} {x : Coordinates 3},
    x ∈ upperHalfSpace → F x ∈ upperHalfSpace →
    halfSpaceMetric x = (coordinateDerivative F x).transpose *
      halfSpaceMetric (F x) * coordinateDerivative F x →
    |(fderiv ℝ F x).det| = (height (F x) / height x) ^ 3

/-- Each local isometric transition preserves hyperbolic volume on every
Borel subset of its domain. -/
def halfSpaceOverlapStatement : Prop :=
  ∀ {U : Set (Coordinates 3)} {F : Coordinates 3 → Coordinates 3},
    IsOpen U → U ⊆ upperHalfSpace → MapsTo F U upperHalfSpace →
    ContDiffOn ℝ 1 F U → InjOn F U →
    (∀ x ∈ U, halfSpaceMetric x = (coordinateDerivative F x).transpose *
      halfSpaceMetric (F x) * coordinateDerivative F x) →
    ∀ E : Set (Coordinates 3), MeasurableSet E → E ⊆ U →
      densityMeasure halfSpaceDensity E = densityMeasure halfSpaceDensity (F '' E)

universe u v

/-- Quotient charts are expressed as maps from the quotient to their open
sets of lifts. On an overlap the change of lifts locally agrees with an
isometry, as it does on the open domain of each possible group translate.
The resulting measure gives the hyperbolic volume on every chart and is
computed by using the first chart in a countable covering sequence. -/
def quotientVolumeStatement : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {ι : Type v} (e : ι → OpenPartialHomeomorph M (Coordinates 3)) (cover : ℕ → ι),
    (⋃ n, (e (cover n)).source) = univ →
    (∀ i, (e i).target ⊆ upperHalfSpace) →
    (∀ i j, ∀ x ∈ e i '' ((e i).source ∩ (e j).source),
      ∃ (W : Set (Coordinates 3)) (F : Coordinates 3 → Coordinates 3),
        IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ 1 F W ∧
        EqOn F (e j ∘ (e i).symm) W ∧
        halfSpaceMetric x = (coordinateDerivative F x).transpose *
          halfSpaceMetric (F x) * coordinateDerivative F x) →
    ∃! μ : Measure M,
      (∀ i, ∀ E : Set M, MeasurableSet E → E ⊆ (e i).source →
        μ E = densityMeasure halfSpaceDensity (e i '' E)) ∧
      (∀ E : Set M, MeasurableSet E →
        μ E = ∑' n, densityMeasure halfSpaceDensity
          (e (cover n) '' (E ∩ disjointed (fun k => (e (cover k)).source) n)))

end Specs.OrdinaryV89
