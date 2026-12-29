import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.RealMethod

open Set MeasureTheory
namespace JointExpansions.AN13.KSamplingSpec
open ScaleDataSpec RealMethodSpec

def properties : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (f : X),
    MonotoneOn (kFunctional i f) (Ioi 0) ∧
    AntitoneOn (fun t => kFunctional i f t / t) (Ioi 0) ∧
    Measurable (fun t : ↥(Ioi (0 : ℝ)) => kFunctional i f t.val) ∧
    ∀ t : ℝ, max 1 ‖i.val‖ ≤ t → kFunctional i f t = ‖f‖

def sampling : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (θ : InterpolationTheta) (q : ScaleExponent)
    (r : ℝ), 0 < r →
    scaleEquivalent (realMethodTerm i θ q) (fun f => ellQ q fun j : ℕ =>
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * θ.val * r) *
        kFunctional i f ((2 : ℝ) ^ (-(j : ℝ) * r))))

def allScales : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (θ : InterpolationTheta) (q : ScaleExponent),
    scaleEquivalent (realMethodNorm i θ q) (realMethodAll i θ q)

end JointExpansions.AN13.KSamplingSpec
