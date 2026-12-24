import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MWidthTail
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.M161

open CPuzzleDef CHeightDef Limits MRegime MWidthTail Scales

/-- Lemma 16.1. The same free ultrafilter is used for the orbit segments,
the effective times, and the rescaled return. -/
def width_drop_return_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r e : ℕ → ℝ) (x : ℕ → ℂ) (q m : ℕ → ℕ) (relative : Bool),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    let l := freeFilter U
    let y n := lagPoint c (x n) (q n)
    let u n := lagHeight c Γ (x n) (q n) (m n)
    let W n := terminalWidth relative c Γ (x n) (q n) (m n)
    (∀ᶠ n in l, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n)) →
    ∀ (M κ C : ℝ), 0 ≤ M → 0 < κ → 0 < C →
    (∀ᶠ n in l, (∀ i ∈ Finset.Ico 1 (q n), u n i ≤ ENNReal.ofReal M) ∧
      (∀ i ∈ Finset.Ico 1 (q n), κ * r n ≤ ‖y n i‖) ∧ 0 < e n ∧ e n ≤ C) →
    (if relative then Tendsto (fun n => (u n 0).toReal) l atTop
      else ∀ᶠ n in l, u n 0 ≤ ENNReal.ofReal M) →
    Asymptotics.IsBigO l (fun n => W n (q n)) e →
    (∃ γ : ℝ, 0 < γ ∧ ∀ i ∈ effectiveTimes c U r,
      (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) →
      ∃ L : EReal, (γ : EReal) ≤ L ∧
        Tendsto (fun n => ((W n (i n) / e n : ℝ) : EReal)) l (𝓝 L)) →
    (Tendsto (fun n => W n (q n) / e n) l (𝓝 0) ∨
      ¬ WidthTailStable U c Γ relative x q m r) →
    ∃ D : ℕ → ℕ, IsWidthDropReturn U c Γ relative x q m e D ∧
      (relative = true → (∀ᶠ n in l, e n = 1) →
        ∀ w : ℂ, w ≠ 0 → Tendsto (fun n => y n 0 / (r n : ℂ)) l (𝓝 w) →
        Tendsto (fun n => y n (D n) / (r n : ℂ)) l (𝓝 w) ∧
        ∃ s : ℝ, 0 < s ∧
          CompactConvergesOn l (fun _ => Set.univ) (Base.disk w s)
            (rescaledIterate c r D) id)

end Specs.YeChenExp.M161
