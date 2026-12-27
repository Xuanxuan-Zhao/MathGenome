import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.Space

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal
namespace Specs.JointAnalysis.AN11
universe u

/-- Shared graph for C04-10 and the intrinsic part of D03-09.
The graph itself is defined even outside the fractional parameter range. -/
def gagliardoType := {d : ℕ} → (𝕜 : Type u) → [RCLike 𝕜] →
  (G : Set (Domain d)) → (s : ℝ) → (p : ℝ≥0∞) → [Fact (1 ≤ p)] →
  Submodule 𝕜 (Ambient d 𝕜 G s p)

def gagliardoValue : gagliardoType := @Space

/-- The graph identifies exactly the finite-seminorm Lebesgue classes.
The P102 seminorm takes the p-th root of the diagonal-zero double integral. -/
def gagliardoIdentification : Prop :=
  ∀ {d : ℕ} {𝕜 : Type u} [RCLike 𝕜] {G : Set (Domain d)} {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)], IsOpen G → 0 < s → s < 1 → p ≠ ∞ →
    Function.Injective (@firstProjection d 𝕜 _ G s p _) ∧
    (∀ f : Lp 𝕜 p (domainMeasure G),
      (∃ v : Space 𝕜 G s p, firstProjection v = f) ↔ seminorm G s p f < ∞) ∧
    (∀ v : Space 𝕜 G s p,
      ‖v‖ = ‖firstProjection v‖ + (seminorm G s p (firstProjection v)).toReal)

end Specs.JointAnalysis.AN11
