import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Scheme
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.RealMethod

namespace JointExpansions.AN13.BernsteinSpec

/-- The sum uses j = m+1, with m ranging from 0 to k-1. -/
def bernsteinToK : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : SchemeSpec.Scheme 𝕜 X) (i : InterpolationInclusion 𝕜 Y X)
    (r B s : ℝ), 0 < r → 0 < B → 0 < s → s < r →
    (∀ n, S.V n ⊆ Set.range i.val) →
    (∀ (n : ℕ+) (y : Y), i.val y ∈ S.V n →
      ‖y‖ ≤ B * (n.val : ℝ) ^ r * ‖i.val y‖) →
    let C := 2 + 3 * B + 4 * B * (S.κ.val : ℝ) ^ r * (2 : ℝ) ^ s
    0 < C ∧ ∀ (f : X) (k : ℕ),
      let a := fun j : ℕ => (2 : ℝ) ^ ((j : ℝ) * s) * SchemeSpec.schemeError S (2 ^ j) f
      (2 : ℝ) ^ ((k : ℝ) * s) * RealMethodSpec.kFunctional i f (2 ^ (-((k : ℝ) * r))) ≤
        C * (a k + 2 ^ (-((k : ℝ) * (r - s))) * ‖f‖ +
          ∑ m ∈ Finset.range k, (2 : ℝ) ^ (-(((k : ℝ) - (m + 1 : ℝ)) * (r - s))) * a m)

end JointExpansions.AN13.BernsteinSpec
