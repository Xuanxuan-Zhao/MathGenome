import MathGenome.Internal.RealAnalysis.D11.Ch12.ScalarStieltjesCorrespondence
import MathGenome.Internal.RealAnalysis.D11.Ch14.ScalarIntegration

open Set MeasureTheory
open D11.Ch12.ScalarStieltjesCorrespondence D11.Ch14.ScalarIntegration

namespace Specs.NotesR057.D11.U161

/-- R057-D11-161. A common jump contributes twice to the sum. -/
def commonJump : Prop :=
  let F : ℝ → ℝ := (Ici 0).indicator (fun _ => 1)
  let G := F
  let δ := (Measure.dirac (0 : ℝ)).toSignedMeasure
  NBV F ∧ NBV G ∧ ¬ ContinuousAt F 0 ∧ ¬ ContinuousAt G 0 ∧
  stieltjesMeasure F = δ ∧ stieltjesMeasure G = δ ∧
  ∀ a b : ℝ, a < 0 → 0 < b →
    ∃ hFG : signedIntegrable (stieltjesMeasure G) ((Ioc a b).indicator F),
    ∃ hGF : signedIntegrable (stieltjesMeasure F) ((Ioc a b).indicator G),
      let I := signedIntegral (stieltjesMeasure G) ((Ioc a b).indicator F) hFG
      let J := signedIntegral (stieltjesMeasure F) ((Ioc a b).indicator G) hGF
      let D := F b * G b - F a * G a
      I = 1 ∧ J = 1 ∧ D = 1 ∧ I + J = 2 ∧ I + J ≠ D

end Specs.NotesR057.D11.U161
