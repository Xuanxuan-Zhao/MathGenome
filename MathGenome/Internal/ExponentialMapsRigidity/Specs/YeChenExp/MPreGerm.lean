import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVanishingData

open Filter
open scoped Topology

namespace Specs.YeChenExp.MPreGerm

/-- The preliminary germ in §15.4, along the original free ultrafilter.
This construction allows the identity germ. -/
def vanishing_width_preliminary_germ_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    ∃ (T : ℕ → ℕ) (w η : ℝ) (G : ℂ → ℂ), 0 < w ∧ 0 < η ∧
      let F := Limits.freeFilter U
      let D := Base.disk ζ η
      let y := fun n => CPuzzleDef.lagPoint c (x n) (q n)
      (∀ᶠ n in F, 1 ≤ T n ∧ T n < q n ∧
        w ≤ CWidthDef.relativeWidth c Γ (x n) (q n) m (T n)) ∧
      Tendsto (fun n => y n (T n) / (r n : ℂ)) F (𝓝 ζ) ∧
      (∀ᶠ n in F, Base.UnivalentOn D (Scales.rescaledIterate c r T n)) ∧
      Limits.HolomorphicConvergesOn F (fun _ => D) D (Scales.rescaledIterate c r T) G ∧
      Base.UnivalentOn D G ∧ G ζ = ζ ∧ deriv G ζ = 1

end Specs.YeChenExp.MPreGerm
