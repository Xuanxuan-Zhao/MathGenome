import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Distributions.TestFunctionLFTopology

/-! R057-D16-1038. Local signed graph and sharpness of chart regularity. -/
open Set TopologicalSpace ExpandedFA.Distributions

namespace Specs.NotesR057.D16.U1038

def graphPatch : Prop :=
  ∀ {n : ℕ} (Ω U : Opens (Domain (n+1)))
    {r : Domain (n+1) → ℝ} {x : Domain (n+1)}, x ∈ U →
    ContDiffOn ℝ 1 r U → r x = 0 →
    (∀ y ∈ U, y ∈ Ω ↔ r y < 0) →
    0 < ∑ k : Fin (n+1), (fderiv ℝ r x (coordinateVector k)) ^ 2 →
    ∃ (i : Fin (n+1)) (g : Domain n → ℝ) (σ : ℝ) (W : Opens (Domain (n+1))),
      x ∈ W ∧ g (i.removeNth x) = x i ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      σ ^ 2 = 1 ∧
      (∀ y ∈ W, y ∈ Ω ↔ σ * (y i - g (i.removeNth y)) < 0) ∧
      (∀ y ∈ W, y ∈ frontier (Ω : Set (Domain (n+1))) ↔ g (i.removeNth y) = y i)

def shearExample : Prop :=
  let g := fun t : ℝ => t * |t|
  let F := fun p : ℝ × ℝ => (p.1, p.2 - g p.1)
  let G := fun p : ℝ × ℝ => (p.1, p.2 + g p.1)
  ContDiff ℝ 1 g ∧ (∀ t, deriv g t = 2 * |t|) ∧
    ¬ DifferentiableAt ℝ (deriv g) 0 ∧
    ContDiff ℝ 1 F ∧ ContDiff ℝ 1 G ∧
    Function.LeftInverse G F ∧ Function.RightInverse G F ∧
    (∀ t, (G (t, 0)).2 = g t) ∧ ¬ ContDiffAt ℝ 2 G (0, 0)

end Specs.NotesR057.D16.U1038
