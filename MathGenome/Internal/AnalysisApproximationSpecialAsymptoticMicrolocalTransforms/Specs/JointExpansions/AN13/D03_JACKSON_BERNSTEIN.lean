import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.BernsteinToK

namespace JointExpansions.AN13.JacksonBernsteinSpec
open SchemeSpec RealMethodSpec ScaleDataSpec

def equivalence : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (i : InterpolationInclusion 𝕜 Y X)
    (r J B : ℝ) (hr : 0 < r), 0 < J → 0 < B →
    (∀ n, S.V n ⊆ Set.range i.val) →
    (∀ (n : ℕ+) (y : Y), schemeError S n (i.val y) ≤ J * (n.val : ℝ) ^ (-r) * ‖y‖) →
    (∀ (n : ℕ+) (y : Y), i.val y ∈ S.V n → ‖y‖ ≤ B * (n.val : ℝ) ^ r * ‖i.val y‖) →
    ∀ (s : {s : ℝ // 0 < s}) (hs : s.val < r) (q : ScaleExponent),
    let θ : InterpolationTheta := ⟨s.val / r, div_pos s.property hr, (div_lt_one hr).2 hs⟩
    approximationSpace S s q = realMethodSpace i θ q ∧
    scaleEquivalent (approximationNorm S s q) (realMethodNorm i θ q)

end JointExpansions.AN13.JacksonBernsteinSpec
