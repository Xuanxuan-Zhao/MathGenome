import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace Specs.AN06.Maximal

abbrev RadonPoint := Geometry.Point

variable {d : ℕ}

/-- Both values are normalized by the native Lebesgue volume of the same Borel set. -/
def RadonRatioLimits {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (L : Filter ι) (E : ι → Set (RadonPoint d))
    (ν σ : Set (RadonPoint d) → F) (a : F) : Prop :=
  Tendsto (fun i => (volume.real (E i))⁻¹ • ν (E i)) L (𝓝 a) ∧
  Tendsto (fun i => (volume.real (E i))⁻¹ • σ (E i)) L (𝓝 0)

/-- The local Lebesgue decomposition on bounded Borel sets and the two limits on a
single conull set, uniformly in the sense of quantifying over all admissible families
at each point. Cube limits use the positive full side length as the shrinking scale. -/
def RadonDensityConclusion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν σ : Set (RadonPoint d) → F) (f : RadonPoint d → F) : Prop :=
  LocallyIntegrable f volume ∧
  (∀ (E : Set (RadonPoint d)), MeasurableSet E → Bornology.IsBounded E →
    ν E = σ E + ∫ y in E, f y ∂volume) ∧
  ∀ᵐ x ∂(volume : Measure (RadonPoint d)),
    (∀ (c : ℝ), 0 < c → ∀ E : ℝ → Set (RadonPoint d),
      (∀ᶠ r in 𝓝[>] (0 : ℝ),
        MeasurableSet (E r) ∧ E r ⊆ ball x r ∧
          ENNReal.ofReal c * volume (ball x r) ≤ volume (E r)) →
      RadonRatioLimits (𝓝[>] (0 : ℝ)) E ν σ (f x)) ∧
    RadonRatioLimits (𝓝[>] (0 : ℝ)) (ball x) ν σ (f x) ∧
    RadonRatioLimits
      (𝓟 {Q : Geometry.CubeValue d | Q.1 = x} ⊓
        comap (fun Q : Geometry.CubeValue d => (Q.2 : ℝ)) (𝓝[>] (0 : ℝ)))
      Geometry.cubeSetValue ν σ (f x) ∧
    (∀ G : Geometry.DyadicGridData d, Geometry.IsDyadicGridValue G →
      RadonRatioLimits
        (𝓟 {q : G.Index | x ∈ Geometry.dyadicBoxValue (G.cube q)} ⊓
          comap (fun q : G.Index => ((G.cube q).2 : ℝ)) (𝓝[>] (0 : ℝ)))
        (fun q : G.Index => Geometry.dyadicBoxValue (G.cube q)) ν σ (f x))

def positiveRadonDifferentiationType : Prop :=
  ∀ {d : ℕ} [NeZero d] (ν : Measure (RadonPoint d)) [IsFiniteMeasureOnCompacts ν],
    ∀ (f : RadonPoint d → ℝ),
      (f =ᵐ[volume] fun x => (ν.rnDeriv volume x).toReal) →
      RadonDensityConclusion ν.real (ν.singularPart volume).real f

/-- The two locally finite Jordan measures may both have infinite total mass.
Their difference denotes the signed measure on bounded Borel sets. -/
def signedRadonDifferentiationType : Prop :=
  ∀ {d : ℕ} [NeZero d] (νplus νminus : Measure (RadonPoint d))
    [IsFiniteMeasureOnCompacts νplus] [IsFiniteMeasureOnCompacts νminus],
    νplus ⟂ₘ νminus → ∀ (f : RadonPoint d → ℝ),
      (f =ᵐ[volume] fun x => (νplus.rnDeriv volume x).toReal -
        (νminus.rnDeriv volume x).toReal) →
      RadonDensityConclusion (fun E => νplus.real E - νminus.real E)
        (fun E => (νplus.singularPart volume).real E - (νminus.singularPart volume).real E) f

def complexRadonDifferentiationType : Prop :=
  ∀ {d : ℕ} [NeZero d] (ν : ComplexMeasure (RadonPoint d)) (f : RadonPoint d → ℂ),
    (f =ᵐ[volume] ν.rnDeriv volume) →
    RadonDensityConclusion ν (ν.singularPart volume) f

end Specs.AN06.Maximal
