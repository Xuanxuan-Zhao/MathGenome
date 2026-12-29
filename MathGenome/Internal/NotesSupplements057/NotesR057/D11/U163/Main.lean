import MathGenome.Internal.RealAnalysis.D11.Ch12.NormalizedStieltjes
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U163.Limits

/-! R057-D11-163. Countable changes of representatives.
Only right limits and the limit at minus infinity enter the normalization.
The complete normed additive group includes both real and complex scalars. -/

open Set Filter
open scoped Topology
open D11.Ch12
open D11.Ch12.NormalizedStieltjes D11.Ch12.ScalarStieltjesCorrespondence

namespace NotesR057.D11.U163

variable {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {F G : ℝ → E} {s : Set ℝ}

theorem rightNormalization_eq_of_countable (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : ∀ x, Tendsto F (𝓝[>] x) (𝓝 (F.rightLim x)))
    (hg : ∀ x, Tendsto G (𝓝[>] x) (𝓝 (G.rightLim x)))
    (bf : Tendsto F atBot (𝓝 (limUnder atBot F)))
    (bg : Tendsto G atBot (𝓝 (limUnder atBot G))) :
    rightNormalization F = rightNormalization G := by
  funext x
  exact congrArg₂ (· - ·) (rightLimit_eq_of_countable hs h (hf x) (hg x))
    (atBotLimit_eq_of_countable hs h bf bg)

theorem measure_eq_of_countable (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : ∀ x, Tendsto F (𝓝[>] x) (𝓝 (F.rightLim x)))
    (hg : ∀ x, Tendsto G (𝓝[>] x) (𝓝 (G.rightLim x)))
    (bf : Tendsto F atBot (𝓝 (limUnder atBot F)))
    (bg : Tendsto G atBot (𝓝 (limUnder atBot G)))
    (hn : NBV (rightNormalization F)) :
    NBV (rightNormalization G) ∧
    stieltjesMeasure (rightNormalization F) = stieltjesMeasure (rightNormalization G) ∧
    ∀ x : ℝ, stieltjesMeasure (rightNormalization F) {x} =
      stieltjesMeasure (rightNormalization G) {x} := by
  have he := rightNormalization_eq_of_countable hs h hf hg bf bg
  rw [← he]
  exact ⟨hn, rfl, fun _ => rfl⟩

theorem globallyBV_normalization_eq_of_countable (hs : s.Countable) (h : EqOn F G sᶜ)
    (hF : GloballyBV F) (hG : GloballyBV G) :
    NBV (rightNormalization F) ∧ NBV (rightNormalization G) ∧
    rightNormalization F = rightNormalization G ∧
    stieltjesMeasure (rightNormalization F) = stieltjesMeasure (rightNormalization G) ∧
    ∀ x : ℝ, stieltjesMeasure (rightNormalization F) {x} =
      stieltjesMeasure (rightNormalization G) {x} ∧
      stieltjesMeasure (rightNormalization F) {x} = F.rightLim x - F.leftLim x ∧
      stieltjesMeasure (rightNormalization G) {x} = G.rightLim x - G.leftLim x ∧
      F.rightLim x - F.leftLim x = G.rightLim x - G.leftLim x := by
  obtain ⟨nf, rf, _, af⟩ := right_normalization F hF
  obtain ⟨ng, rg, _, ag⟩ := right_normalization G hG
  have bf := ((globallyBV_iff_boundedVariationOn F).mp hF).tendsto_atBot_limUnder
  have bg := ((globallyBV_iff_boundedVariationOn G).mp hG).tendsto_atBot_limUnder
  have he := rightNormalization_eq_of_countable hs h rf rg bf bg
  obtain ⟨_, hm, ha⟩ := measure_eq_of_countable hs h rf rg bf bg nf
  exact ⟨nf, ng, he, hm, fun x =>
    ⟨ha x, af x, ag x, (af x).symm.trans ((ha x).trans (ag x))⟩⟩

end NotesR057.D11.U163
