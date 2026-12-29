import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PrincipalSlice

noncomputable section
open Filter Topology TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.Principal
open Conversion

def TailsExpected.tails : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → phaseRepresentation U Ω φ m a K →
    ∀ {ρ : E N → ℂ}, FrequencyCutoff ρ →
    ContDiffOn ℝ ∞ (amplitude φ a χ ρ (generating Q)) W ∧
    ∀ p ∈ W, ∀ β, Admissible Ω W β → (∀ᶠ z in 𝓝 (p, center Q p), β z = 1) →
      ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ ∀ (t : ℝ) (j : ℕ),
        JetBound V (fun R q => amplitude φ a χ ρ (generating Q) (dilate q R) -
          near φ a χ Q β R q) t j

end JointExpansions.AN19.Principal
