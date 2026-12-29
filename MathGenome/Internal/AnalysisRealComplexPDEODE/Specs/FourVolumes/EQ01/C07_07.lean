import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_06

namespace FourVolumes.EQ01.C07_07.Spec
open FourVolumes.EQ01.Forms.Spec

def Brezzi : Prop :=
  ∀ {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : Coupling V V) (b : Coupling V Q) (M α β : ℝ),
    0 < β → C07_06.Spec.Lower b β → HasBound (𝕜 := ℝ) a M →
    0 < α → (∀ k ∈ kernel b, α * ‖k‖ ^ 2 ≤ a k k) →
    ∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ), ∃ (u : V) (p : Q),
      a u + transpose b p = f ∧ constraint b u = g ∧
      ‖u‖ ≤ α⁻¹ * ‖f‖ + (1 + M / α) * β⁻¹ * ‖g‖ ∧
      ‖p‖ ≤ β⁻¹ * (‖f‖ + M * ‖u‖) ∧
      ∀ (v : V) (q : Q), a v + transpose b q = f → constraint b v = g →
        v = u ∧ q = p

end FourVolumes.EQ01.C07_07.Spec
