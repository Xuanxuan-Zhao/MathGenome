import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVanishingData

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.M151

open Base Limits MVanishingData Scales

/-- Points fixed with multiplier one by a nonidentity local limit at an effective
time. The disk and time may vary with the point, with scales and ultrafilter fixed. -/
def parabolicLimitPoints (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) : Set ℂ :=
  {ζ | ∃ (a : ℂ) (η : ℝ) (i : ℕ → ℕ) (G : ℂ → ℂ),
    ζ ∈ disk a η ∧ i ∈ effectiveTimes c U r ∧
    HolomorphicConvergesOn (freeFilter U) (fun _ => Set.univ)
      (disk a η) (rescaledIterate c r i) G ∧
    G ζ = ζ ∧ deriv G ζ = 1 ∧ ¬ EqOn G id (disk a η)}

/-- Theorem 15.1. The source point can be zero. For fixed scales and ultrafilter,
both the parabolic limit points and the possible endpoints of vanishing-width
histories are countable. -/
def parabolic_germ_at_vanishing_width_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ), IsScale U r →
    (∀ (μ : ℂ → ℂ) (Γ : Set ℂ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
      VanishingWidthHistory c μ Γ U r m x q ζ →
      ∃ (T : ℕ → ℕ) (w η : ℝ) (G : ℂ → ℂ), 0 < w ∧ 0 < η ∧
        let F := freeFilter U
        let D := disk ζ η
        let y := fun n => CPuzzleDef.lagPoint c (x n) (q n)
        (∀ᶠ n in F, 1 ≤ T n ∧ T n < q n ∧
          w ≤ CWidthDef.relativeWidth c Γ (x n) (q n) m (T n)) ∧
        T ∈ effectiveTimes c U r ∧
        Tendsto (fun n => y n (T n) / (r n : ℂ)) F (𝓝 ζ) ∧
        (∀ᶠ n in F, UnivalentOn D (rescaledIterate c r T n)) ∧
        HolomorphicConvergesOn F (fun _ => D) D (rescaledIterate c r T) G ∧
        UnivalentOn D G ∧ G ζ = ζ ∧ deriv G ζ = 1 ∧ ¬ EqOn G id D) ∧
    (parabolicLimitPoints c U r).Countable ∧
    {ζ : ℂ | ∃ (μ : ℂ → ℂ) (Γ : Set ℂ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ),
      VanishingWidthHistory c μ Γ U r m x q ζ}.Countable

end Specs.YeChenExp.M151
