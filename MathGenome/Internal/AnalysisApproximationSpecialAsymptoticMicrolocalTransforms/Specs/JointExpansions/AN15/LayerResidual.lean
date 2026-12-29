import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.InnerLayer

noncomputable section
namespace JointExpansions.AN15.LayerResidual
open InnerLayer

def layerSum (a b : ℝ → ℝ) (d : ℕ → ℝ) (N : ℕ) (ε x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), ε^j * profile (a 0) (poly a b d j) (x/ε)

/-- The estimate holds for arbitrary left correction values and every rate below a(0). -/
def residualSpec : Prop :=
  ∀ (N : ℕ) (a b : ℝ → ℝ) (d : ℕ → ℝ) (κ : ℝ),
    ContDiffOn ℝ (N+1 : ℕ) a (Set.Icc 0 1) →
    ContDiffOn ℝ (N+1 : ℕ) b (Set.Icc 0 1) →
    0 < κ → κ < a 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let u := layerSum a b d N ε
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        |ε * deriv (deriv u) x + a x * deriv u x + b x * u x| ≤
          C * ε^N * Real.exp (-κ * (x/ε))) ∧
      |u 1| ≤ C * Real.exp (-κ * (1/ε))

end JointExpansions.AN15.LayerResidual
