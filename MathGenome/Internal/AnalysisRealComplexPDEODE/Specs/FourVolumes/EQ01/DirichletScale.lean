import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletEmbedding
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GradientNorm
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple

noncomputable section
namespace FourVolumes.EQ01.DirichletScale.Spec
open Forms.Spec Triple.Spec GradientNorm.Spec Spatial.Spec TopologicalSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

abbrev Paths (T : {t : ℝ // 0 < t}) (X : Type) [NormedAddCommGroup X] :=
  MeasureTheory.Lp X 2 (Time.timeMeasure T)

def Transport {𝕜 V W H : Type} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (k : HilbertTriple 𝕜 W H)
    (E : V ≃L[𝕜] W) (D : Antidual 𝕜 V ≃L[𝕜] Antidual 𝕜 W) : Prop :=
  (∀ v, k.val (E v) = i.val v) ∧
  (∀ f v, D f (E v) = f v) ∧
  (∀ h, D (j i h) = j k h) ∧
  (∀ f, ‖D f‖ = sSup {r : ℝ | ∃ v, ‖E v‖ ≤ 1 ∧ r = ‖f v‖}) ∧
  ∀ T : {t : ℝ // 0 < t},
    (∃ P : Paths T V ≃L[𝕜] Paths T W, ∀ u, ∀ᵐ t ∂Time.timeMeasure T, P u t = E (u t)) ∧
    (∃ Q : Paths T (Antidual 𝕜 V) ≃L[𝕜] Paths T (Antidual 𝕜 W),
      ∀ d, ∀ᵐ t ∂Time.timeMeasure T, Q d t = D (d t)) ∧
    ∀ (x : ℝ → V) (y : ℝ → W), (∀ᵐ t ∂Time.timeMeasure T, y t = E (x t)) →
      (∀ r, IsRepresentative i T x r ↔ IsRepresentative k T y r) ∧
      ∀ (d : ℝ → Antidual 𝕜 V) (b : ℝ → Antidual 𝕜 W),
        (∀ᵐ t ∂Time.timeMeasure T, b t = D (d t)) →
        (HasEnergyDeriv i T x d ↔ HasEnergyDeriv k T y b)

def Scale : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n),
    Bornology.IsBounded (Ω : Set (Space n)) →
    ∃ _hc : CompleteSpace (GradientSpace 𝕜 Ω),
      SeparableSpace (GradientSpace 𝕜 Ω) ∧
      ∃ (i : HilbertTriple 𝕜 (H10 𝕜 Ω) (Lp 𝕜 Ω 2))
        (k : HilbertTriple 𝕜 (GradientSpace 𝕜 Ω) (Lp 𝕜 Ω 2))
        (E : H10 𝕜 Ω ≃L[𝕜] GradientSpace 𝕜 Ω)
        (D : Antidual 𝕜 (H10 𝕜 Ω) ≃L[𝕜] Antidual 𝕜 (GradientSpace 𝕜 Ω)),
        i.val = P201.hZeroUnderlying Ω ∧
        (∀ u, (E u).val = P201.hGradient u.val) ∧
        (∀ u, ‖E u‖ = ‖P201.hGradient u.val‖) ∧
        Transport i k E D

end FourVolumes.EQ01.DirichletScale.Spec
