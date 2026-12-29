import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier

open Set
namespace FourVolumes.EQ02.WeakOrderSpec

/-- Forward comparison on any common segment, with the residuals evaluated
on the original curve domains. The initial time may be any time of contact
or of strict separation. -/
def comparison : Prop :=
  ∀ {T : Set ℝ} {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    {I J : Set ℝ} {u v : ℝ → ℝ} {s t : ℝ},
    BarrierField T U f → LocalStateLipschitzOnTime T U f →
    BarrierCurve U I u → BarrierCurve U J v →
    s ≤ t → Icc s t ⊆ I ∩ J →
    (∀ x ∈ Ioo s t, barrierResidual f I u x ≤ barrierResidual f J v x) →
    u s ≤ v s →
    (∀ x ∈ Icc s t, u x ≤ v x) ∧
    (∀ a ∈ Icc s t, u a < v a → ∀ b ∈ Icc a t, u b < v b)

end FourVolumes.EQ02.WeakOrderSpec
