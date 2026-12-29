import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple

namespace FourVolumes.EQ01.EnergyTrace
open MeasureTheory Triple.Spec

def statement : Prop :=
  ∀ {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}),
  ∃ r : energySpace i T → ℝ → H,
    (∀ p, IsRepresentative i T p.val.ofLp.1 (r p) ∧
      (∀ s, IsRepresentative i T p.val.ofLp.1 s → Set.EqOn s (r p) (Set.Icc 0 T.val)) ∧
      ∀ t ∈ Set.Icc 0 T.val, ‖r p t‖ ^ 2 ≤
        T.val⁻¹ * ‖i.val.compLp p.val.ofLp.1‖ ^ 2 +
        2 * ‖p.val.ofLp.2‖ * ‖p.val.ofLp.1‖) ∧
    ∀ p, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q, dist q p < δ →
      ∀ t ∈ Set.Icc 0 T.val, dist (r q t) (r p t) < ε

end FourVolumes.EQ01.EnergyTrace
