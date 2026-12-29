import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MixedCubes
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.FlatGraph

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace JointExpansions.AN13.Grid.Expected

def adaptiveGraph : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (p : ℝ), 1 ≤ p → ∀ L : ℝ≥0, ∃ C : ℝ, 0 < C ∧
  ∀ φ : Point m → ℝ, Set.MapsTo φ (omega m) (Set.Icc 0 1) →
    LipschitzOnWith L φ (omega m) → ∀ n : ℕ, 1 ≤ n →
    ∃ t : Tree (m+1), complexity t ≤ n ∧
      eLpNorm (graphStep φ - leafAverages t (graphStep φ)) (ENNReal.ofReal p)
        (domainMeasure (m+1)) ≤ ENNReal.ofReal (C * (n : ℝ)^(-1/(p*m)))

def adaptiveStep : Prop :=
  ∀ (c : ℝ), c ∈ Set.Icc (0 : ℝ) 1 → ∀ (n : ℕ), 1 ≤ n →
    ∃ t : Tree 1, complexity t ≤ n ∧
    ∀ (p : ℝ), 1 ≤ p → ∀ {K : Type} [RCLike K] (A B : K),
    let f := fun x : Point 1 => A + if c < x 0 then B else 0
    eLpNorm (f - leafAverages t f) (ENNReal.ofReal p) (domainMeasure 1) ≤
      ENNReal.ofReal (‖B‖ * (2 : ℝ)^(-((n-1 : ℕ) : ℝ)/p))

def uniformObstruction : Prop :=
  Flat.lowerType ∧
  ∀ {d : ℕ} (i : Fin d) (J : ℕ) (p : ℝ), 1 ≤ p →
    ∀ {K : Type} [RCLike K] (g : Point d → K),
    (∀ q ∈ fullGrid d J, ∃ c, ∀ᵐ x ∂volume.restrict (box q), g x = c) →
    ENNReal.ofReal ((1/2 : ℝ) * (3 : ℝ)^(-1/p) *
      ((fullGrid d J).card : ℝ)^(-1/(p*d))) ≤
      eLpNorm (fun x => (if 1/3 < x i then (1 : K) else 0) - g x)
        (ENNReal.ofReal p) (domainMeasure d)

end JointExpansions.AN13.Grid.Expected
