import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Translations

namespace FourVolumes.EQ01
universe u v w

def ehrlingType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (i : X →L[ℝ] B) (j : B →L[ℝ] Y), Translation.IsCompactInclusionChain i j →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      ‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖

end FourVolumes.EQ01
