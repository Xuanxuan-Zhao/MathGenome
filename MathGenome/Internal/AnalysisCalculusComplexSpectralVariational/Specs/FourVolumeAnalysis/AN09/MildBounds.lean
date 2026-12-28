import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Mild

noncomputable section
open Set MeasureTheory ExpandedFA.Semigroups InhomogeneousEvolutionSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.MildBoundsSpec

def existence : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < b →
    ∀ (x : X) (f : ℝ → X), IntegrableOn f (Icc 0 (b : ℝ)) →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    (∀ t ∈ Icc 0 (b : ℝ),
      IntervalIntegrable (fun s => T.operators (t - s).toNNReal (f s)) volume 0 t) ∧
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, T.operators (t - s).toNNReal (f s))
      (Icc 0 (b : ℝ)) ∧
    MildSpec.IsMildSolution T b x f (MildSpec.duhamel T x f) ∧
    MildSpec.duhamel T x f 0 = x ∧
    ∀ g : ℝ → X, f =ᵐ[volume.restrict (Icc 0 (b : ℝ))] g →
      ∀ t ∈ Icc 0 (b : ℝ),
        (∫ s in (0 : ℝ)..t, T.operators (t - s).toNNReal (f s)) =
        (∫ s in (0 : ℝ)..t, T.operators (t - s).toNNReal (g s))

def stability : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x y : X) (f g u v : ℝ → X),
    MildSpec.IsMildSolution T b x f u → MildSpec.IsMildSolution T b y g v →
    supNorm b (fun t => u t - v t) ≤
      intervalBound T b * (‖x - y‖ + ∫ s in (0 : ℝ)..(b : ℝ), ‖f s - g s‖)

end FourVolumeAnalysis.AN09.MildBoundsSpec
