import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow.Spec

/-- The inverse chart uses w = 1/y. The two charts cover the sphere minus 1. -/
def chartsIII (f : ℂ → ℂ → ℂ) : Prop :=
  (∀ x y : ℂ, x ≠ 0 → y ≠ 1 → AnalyticAt ℂ (fun z : ℂ × ℂ => f z.1 z.2) (x,y)) ∧
  ∃ g : ℂ → ℂ → ℂ,
    (∀ x w : ℂ, x ≠ 0 → w ≠ 1 → AnalyticAt ℂ (fun z : ℂ × ℂ => g z.1 z.2) (x,w)) ∧
    ∀ x w : ℂ, x ≠ 0 → w ≠ 0 → w ≠ 1 → g x w = f x w⁻¹

def energyIII : Prop :=
  ∀ p : Parameters,
    let P : ℂ → ℂ → ℂ := fun _ y => -8/(y-1) - 8/(y-1)^2
    ∃ l j : ℂ → ℂ → ℂ, chartsIII P ∧ chartsIII l ∧ chartsIII j ∧
      ∀ x y : ℂ, III.regular x y →
        deriv (III.m x) y + 2 * A .III x y * III.m x y = 0 ∧
        III.PrimitiveAt p P x y ∧ III.L x y = l x y ∧ III.J p P x y = j x y

/-- For the zero row all three extensions are entire in the finite chart. -/
def energyIII₀ : Prop :=
  ∀ p : Parameters,
    let P : ℂ → ℂ → ℂ := fun _ _ => 0
    ∃ l j : ℂ → ℂ → ℂ,
      (∀ z : ℂ × ℂ, AnalyticAt ℂ (fun t : ℂ × ℂ => P t.1 t.2) z ∧
        AnalyticAt ℂ (fun t : ℂ × ℂ => l t.1 t.2) z ∧
        AnalyticAt ℂ (fun t : ℂ × ℂ => j t.1 t.2) z) ∧
      ∀ x y : ℂ, III₀.regular x y →
        deriv (III₀.m x) y + 2 * A .III x y * III₀.m x y = 0 ∧
        III₀.PrimitiveAt p P x y ∧ III₀.L x y = l x y ∧ III₀.J p P x y = j x y

end JointExpansions.AN14.Painleve.EnergyRow.Spec
