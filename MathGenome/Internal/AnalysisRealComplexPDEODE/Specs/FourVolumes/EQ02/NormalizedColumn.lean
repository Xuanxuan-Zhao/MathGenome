import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.LevinsonOperator
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves

open Set Filter MeasureTheory Topology FourVolumes.EQ02 FourVolumes.EQ02.Levinson

def Specs.FourVolumes.EQ02.normalizedColumn : Prop :=
  ∀ {n : ℕ} (L : Fin n → ℝ → ℂ) (R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (k : Fin n) (a C : ℝ) (S : Set (Fin n)), 0 ≤ C →
    (∀ j, ContinuousOn (L j) (Ici a)) → IntegrableOn R (Ici a) →
    Separation L k a C S →
    ∀ (T : ℝ), a ≤ T → ∀ z : Column n T,
    (∀ t j, z t j = entry L R k S z t j) →
    LocallyACOn (Ici T) (value z) ∧
    (∀ᵐ t ∂volume.restrict (Ici T), HasDerivAt (value z)
      (fun j => (L j t - L k t) * value z t j + (R t (value z t)) j) t) ∧
    Tendsto (value z) atTop (𝓝 (fun j => if j = k then 1 else 0))
