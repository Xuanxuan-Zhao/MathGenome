import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple

namespace FourVolumes.EQ01.EnergyControl
open MeasureTheory Triple.Spec Forms.Spec Set
universe a b c

/-- Uniform estimate for a path tested against itself. The shift may have either sign.
The estimate applies even without separability of the Hilbert spaces. -/
def statement : Prop :=
  ∀ (M α ω : ℝ) (T : {t : ℝ // 0 < t}), 0 < α → ∃ C : ℝ, 0 < C ∧
  ∀ {𝕜 : Type a} {V : Type b} {H : Type c} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜),
    MeasurableFamily T A M → ShiftedCoercive i T A ω α →
    ∀ (f : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (g : H)
      (p : energySpace i T) (u : ℝ → H),
    IsRepresentative i T p.val.ofLp.1 u → ‖u 0‖ ≤ ‖g‖ →
    (∀ᵐ t ∂Time.timeMeasure T, p.val.ofLp.2 t (p.val.ofLp.1 t) +
      A t (p.val.ofLp.1 t) (p.val.ofLp.1 t) = f t (p.val.ofLp.1 t)) →
    (∀ᵐ t ∂Time.timeMeasure T, ‖p.val.ofLp.2 t‖ ≤ ‖f t‖ + M * ‖p.val.ofLp.1 t‖) →
    sSup ((fun t => ‖u t‖ ^ 2) '' Icc 0 T.val) +
      ‖p.val.ofLp.1‖ ^ 2 + ‖p.val.ofLp.2‖ ^ 2 ≤ C * (‖g‖ ^ 2 + ‖f‖ ^ 2)

end FourVolumes.EQ01.EnergyControl
