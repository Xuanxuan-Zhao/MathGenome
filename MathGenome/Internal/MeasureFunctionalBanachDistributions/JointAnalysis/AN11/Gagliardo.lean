import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Gagliardo
import MathGenome.Internal.FourierSobolev.P102.Fractional.Space

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal
namespace JointAnalysis.AN11
universe u

/-- Intrinsic fractional Sobolev space with the inherited sum norm. -/
abbrev gagliardo {d : ℕ} (𝕜 : Type u) [RCLike 𝕜] (G : Set (Domain d))
    (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule 𝕜 (Ambient d 𝕜 G s p) :=
  Space 𝕜 G s p

theorem gagliardo_identification {d : ℕ} {𝕜 : Type u} [RCLike 𝕜]
    {G : Set (Domain d)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (_hG : IsOpen G) (_hs : 0 < s) (_hs' : s < 1) (hp : p ≠ ∞) :
    Function.Injective (@firstProjection d 𝕜 _ G s p _) ∧
    (∀ f : Lp 𝕜 p (domainMeasure G),
      (∃ v : gagliardo 𝕜 G s p, firstProjection v = f) ↔ seminorm G s p f < ∞) ∧
    (∀ v : gagliardo 𝕜 G s p,
      ‖v‖ = ‖firstProjection v‖ + (seminorm G s p (firstProjection v)).toReal) :=
  ⟨firstProjection_injective, firstProjection_range_seminorm hp, space_norm hp⟩

end JointAnalysis.AN11
