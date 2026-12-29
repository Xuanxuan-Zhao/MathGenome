import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple

noncomputable section
namespace FourVolumes.EQ01.C06_02
open MeasureTheory Triple.Spec Forms.Spec

def statement : Prop :=
  ∀ {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}),
  Function.Injective (j i) ∧ Continuous (j i) ∧ DenseRange (j i) ∧
  (∀ h v, j i h v = paperInner 𝕜 h (i.val v)) ∧
  (∀ (x : ℝ → V) (d : ℝ → Antidual 𝕜 V),
    MemLp x 2 (Time.timeMeasure T) → MemLp d 2 (Time.timeMeasure T) →
    (HasEnergyDeriv i T x d ↔ ∀ (v : V) (η : ℝ → ℝ), Time.IsTimeTest T η →
      -(∫ t, deriv η t • paperInner 𝕜 (i.val (x t)) (i.val v) ∂Time.timeMeasure T) =
        ∫ t, η t • d t v ∂Time.timeMeasure T)) ∧
  (∀ (x : ℝ → V) (d e : ℝ → Antidual 𝕜 V),
    HasEnergyDeriv i T x d → HasEnergyDeriv i T x e →
    d =ᵐ[Time.timeMeasure T] e) ∧
  (∀ x : Lp V 2 (Time.timeMeasure T),
    (∃ d : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T),
      WithLp.toLp 2 (x, d) ∈ energySpace i T) ↔
      Time.MemTimeH1 T (fun t => J i (x t))) ∧
  IsClosed (energySpace i T) ∧
  (∃ S : Submodule 𝕜 (EnergyPair 𝕜 V T), (S : Set _) = energySpace i T ∧
    CompleteSpace S ∧ ∃ ip : InnerProductSpace 𝕜 S, ip.toNormedSpace = (inferInstance : NormedSpace 𝕜 S)) ∧
  ∀ p ∈ energySpace i T, ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2

end FourVolumes.EQ01.C06_02
