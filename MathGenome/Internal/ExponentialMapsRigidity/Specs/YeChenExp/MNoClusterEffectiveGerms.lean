import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales

open Filter Set Metric

namespace Specs.YeChenExp.MNoClusterEffectiveGerms

open Limits MRegime Scales

/-- Effective first visits give univalent limit germs at zero with
arbitrarily small nonzero marked values, along the given scales and ultrafilter. -/
def exists_small_effective_germ_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ),
    MRegime c μ → IsScale U r → ∀ ε : ℝ, 0 < ε →
      ∃ (i : ℕ → ℕ) (ρ : ℝ) (G : ℂ → ℂ),
        i ∈ effectiveTimes c U r ∧ (∀ᶠ n in freeFilter U, 0 < i n) ∧
          0 < ρ ∧ InjOn G (ball 0 ρ) ∧ 0 < ‖G 0‖ ∧ ‖G 0‖ < ε ∧
          HolomorphicConvergesOn (freeFilter U) (fun _ => univ)
            (ball 0 ρ) (rescaledIterate c r i) G

end Specs.YeChenExp.MNoClusterEffectiveGerms
