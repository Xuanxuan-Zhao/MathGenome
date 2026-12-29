import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CubeEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FormCounting

noncomputable section
namespace JointExpansions.AN19.Spectral

def Expected.bracketing : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (V : E n → ℝ) (hc : Continuous V) (hp : periodicLift L V),
    let P := torus hn L h hL hh V hc hp
    formDomain P = {u | ∃ g, weakGradient P u g} ∧
    (∃ c, Resolvent P c) ∧
    ∀ (M : ℕ) (hM : 0 < M),
      let Q := cube hn L h hL hh M hM
      let values := fun k => V '' closure (Q k false 0).region
      let D := fun k => Q k true (sSup (values k))
      let N := fun k => Q k false (sInf (values k))
      ∀ a : ℝ,
        ((∑ k, countBelow (D k) a) ≤ countBelow P a ∧
          countBelow P a ≤ ∑ k, countBelow (N k) a) ∧
        ((∑ k, countThrough (D k) a) ≤ countThrough P a ∧
          countThrough P a ≤ ∑ k, countThrough (N k) a)

end JointExpansions.AN19.Spectral
