import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.SubcriticalWhole
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.MorreyWhole
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.ACL

open MeasureTheory TopologicalSpace P102.U4
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

def WholeSubcritical : Prop := P102.Sobolev.SubcriticalWholeExpected.Inequality

def WholeMorrey : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (d : ℕ), 1 ≤ d →
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], (d : ℝ≥0∞) < p →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 (⊤ : Opens (Space d)) 1 p,
    ∃ f : Space d → 𝕜, Continuous f ∧ P102.Sobolev.MorreyWhole.Represents u f ∧
      (∀ x, ‖f x‖ ≤ C * ‖u‖) ∧
      ∀ x y, ‖f x - f y‖ ≤ C * ‖u‖ *
        ‖x - y‖ ^ (if p = ⊤ then (1 : ℝ) else 1 - (d : ℝ) / p.toReal)

def WholeLineAC : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜], ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : Sobolev 𝕜 (⊤ : Opens (Space 1)) 1 1,
    ∃ f : Space 1 → 𝕜, Continuous f ∧ P102.Sobolev.MorreyWhole.Represents u f ∧
      (∀ x, ‖f x‖ ≤ C * ‖u‖) ∧
      ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun t => f (ACL.line 0 0 t)) a b

end JointAnalysis.AN11.Expected
