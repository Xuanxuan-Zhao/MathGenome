import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple

namespace FourVolumes.EQ01.C06_06
open MeasureTheory Triple.Spec Forms.Spec Set
universe a b c

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

def bound (C : ℝ) (T : {t : ℝ // 0 < t})
    (f : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (g : H)
    (p : EnergyPair 𝕜 V T) (u : ℝ → H) : Prop :=
  sSup ((fun t => ‖u t‖ ^ 2) '' Icc 0 T.val) +
    ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 ≤ C * (‖g‖ ^ 2 + ‖f‖ ^ 2)

def statement : Prop :=
  ∀ (M α ω : ℝ) (T : {t : ℝ // 0 < t}), 0 < α → ∃ C : ℝ, 0 < C ∧
  ∀ {𝕜 : Type a} {V : Type b} {H : Type c} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜),
    MeasurableFamily T A M → ShiftedCoercive i T A ω α →
    ∀ (f : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (g : H),
    (∃! p, IsEnergySolution i T (action A M) f g p) ∧
    ∀ p, IsEnergySolution i T (action A M) f g p →
    ∀ u, IsRepresentative i T p.ofLp.1 u →
    bound C T f g p u ∧
    ∀ (k : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (h : H) q,
      IsEnergySolution i T (action A M) k h q →
      ∀ v, IsRepresentative i T q.ofLp.1 v →
      bound C T (f - k) (g - h) (p - q) (u - v)
end FourVolumes.EQ01.C06_06
