import MathGenome.Internal.RealAnalysis.Specs.D11.Ch12.NormalizedStieltjes

/-! R057-D11-163. Countable changes of representatives.
Only right limits and the limit at minus infinity enter the normalization.
The complete normed additive group includes both real and complex scalars. -/

open Set Filter
open scoped Topology
open Specs.D11.Ch12
open Specs.D11.Ch12.NormalizedStieltjes Specs.D11.Ch12.ScalarStieltjesCorrespondence

namespace Specs.NotesR057.D11.U163

def rightNormalization_eq_of_countable : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {F G : ℝ → E} {s : Set ℝ},
    ∀ (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : ∀ x, Tendsto F (𝓝[>] x) (𝓝 (F.rightLim x)))
    (hg : ∀ x, Tendsto G (𝓝[>] x) (𝓝 (G.rightLim x)))
    (bf : Tendsto F atBot (𝓝 (limUnder atBot F)))
    (bg : Tendsto G atBot (𝓝 (limUnder atBot G))),
    rightNormalization_value F = rightNormalization_value G

def measure_eq_of_countable : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {F G : ℝ → E} {s : Set ℝ},
    ∀ (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : ∀ x, Tendsto F (𝓝[>] x) (𝓝 (F.rightLim x)))
    (hg : ∀ x, Tendsto G (𝓝[>] x) (𝓝 (G.rightLim x)))
    (bf : Tendsto F atBot (𝓝 (limUnder atBot F)))
    (bg : Tendsto G atBot (𝓝 (limUnder atBot G)))
    (hn : NBV_value (rightNormalization_value F)),
    NBV_value (rightNormalization_value G) ∧
    stieltjesMeasure_value (rightNormalization_value F) = stieltjesMeasure_value (rightNormalization_value G) ∧
    ∀ x : ℝ, stieltjesMeasure_value (rightNormalization_value F) {x} =
      stieltjesMeasure_value (rightNormalization_value G) {x}

def globallyBV_normalization_eq_of_countable : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {F G : ℝ → E} {s : Set ℝ},
    ∀ (hs : s.Countable) (h : EqOn F G sᶜ)
    (hF : GloballyBV_value F) (hG : GloballyBV_value G),
    NBV_value (rightNormalization_value F) ∧ NBV_value (rightNormalization_value G) ∧
    rightNormalization_value F = rightNormalization_value G ∧
    stieltjesMeasure_value (rightNormalization_value F) = stieltjesMeasure_value (rightNormalization_value G) ∧
    ∀ x : ℝ, stieltjesMeasure_value (rightNormalization_value F) {x} =
      stieltjesMeasure_value (rightNormalization_value G) {x} ∧
      stieltjesMeasure_value (rightNormalization_value F) {x} = F.rightLim x - F.leftLim x ∧
      stieltjesMeasure_value (rightNormalization_value G) {x} = G.rightLim x - G.leftLim x ∧
      F.rightLim x - F.leftLim x = G.rightLim x - G.leftLim x

end Specs.NotesR057.D11.U163
