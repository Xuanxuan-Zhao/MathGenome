import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Fundamental

open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Fundamental.Spec
open scoped ContDiff
namespace FourVolumes.EQ01.C04_09.Spec

/-- Equality on a ball is tested on all ambient tests supported inside it.
The solutions are given by whole-space representatives. -/
def solvability (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ {n : ℕ} (P : MvPolynomial (Fin n) 𝕜), P ≠ 0 →
    ∀ (c : Space n) (r : ℝ),
      (∀ F : WholeDist n 𝕜, ∃ u : WholeDist n 𝕜,
        ∀ φ : Test 𝕜 (⊤ : Domain n), tsupport φ ⊆ Metric.ball c r →
          Operator P u φ = F φ) ∧
      (∀ f : Space n → 𝕜, ContDiff ℝ ∞ f →
        ∃ g : Space n → 𝕜, ContDiff ℝ ∞ g ∧
          ∀ φ : Test 𝕜 (⊤ : Domain n), tsupport φ ⊆ Metric.ball c r →
            Operator P (P201.regularDistribution ⊤ g) φ = P201.regularDistribution ⊤ f φ)

def realType : Prop := solvability ℝ
def complexType : Prop := solvability ℂ

end FourVolumes.EQ01.C04_09.Spec
