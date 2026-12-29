import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KSampling

open scoped ENNReal
namespace JointExpansions.AN13.KFunctionalSpec
open ScaleDataSpec RealMethodSpec

def laws : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (t : ℝ), 0 < t →
    (∀ f g, kFunctional i (f + g) t ≤ kFunctional i f t + kFunctional i g t) ∧
    (∀ (c : 𝕜) f, kFunctional i (c • f) t = ‖c‖ * kFunctional i f t)

def quasi : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (θ : InterpolationTheta) (q : ScaleExponent),
    quasiNormOnFinite 𝕜 (realMethodNorm i θ q)

def operator : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']
    {X' : Type*} [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    (i : InterpolationInclusion 𝕜 Y X) (j : InterpolationInclusion 𝕜 Y' X')
    (T : X →L[𝕜] X') (U : Y →L[𝕜] Y'), (∀ y, T (i.val y) = j.val (U y)) →
    ∀ (θ : InterpolationTheta) (q : ScaleExponent) (f : X),
    (∀ t : ℝ, 0 < t → kFunctional j (T f) t ≤ max ‖T‖ ‖U‖ * kFunctional i f t) ∧
    realMethodNorm j θ q (T f) ≤ ENNReal.ofReal (max ‖T‖ ‖U‖) * realMethodNorm i θ q f ∧
    (f ∈ realMethodSpace i θ q → T f ∈ realMethodSpace j θ q)

def comparisons.{u,v,w} : Prop :=
  KSamplingSpec.properties.{u,v,w} ∧ KSamplingSpec.sampling.{u,v,w} ∧ KSamplingSpec.allScales.{u,v,w}

end JointExpansions.AN13.KFunctionalSpec
