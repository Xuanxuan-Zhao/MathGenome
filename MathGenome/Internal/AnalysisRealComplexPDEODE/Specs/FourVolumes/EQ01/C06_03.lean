import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.EnergyTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Primitive

namespace FourVolumes.EQ01.C06_03
open MeasureTheory Triple.Spec Forms.Spec
open scoped ContDiff ComplexConjugate

universe a b c
def statement : Prop :=
  EnergyTrace.statement.{a,b,c} ∧
  ∀ {𝕜 : Type a} {V : Type b} {H : Type c} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}),
  letI := NormedSpace.restrictScalars ℝ 𝕜 V
  Dense {p : energySpace i T | ∃ u : ℝ → V, ContDiff ℝ ∞ u ∧
    p.val.ofLp.1 =ᵐ[Time.timeMeasure T] u ∧
    p.val.ofLp.2 =ᵐ[Time.timeMeasure T] J i ∘ deriv u} ∧
  ∀ (p q : energySpace i T) (u v : ℝ → H),
    IsRepresentative i T p.val.ofLp.1 u → IsRepresentative i T q.val.ofLp.1 v →
    AbsolutelyContinuousOnInterval (fun t => paperInner 𝕜 (u t) (v t)) 0 T.val ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T.val →
      paperInner 𝕜 (u t) (v t) - paperInner 𝕜 (u s) (v s) =
        ∫ r in s..t, p.val.ofLp.2 r (q.val.ofLp.1 r) + conj (q.val.ofLp.2 r (p.val.ofLp.1 r))) ∧
    ∀ᵐ t ∂Time.timeMeasure T, HasDerivAt (fun r => ‖u r‖ ^ 2)
      (2 * RCLike.re (p.val.ofLp.2 t (p.val.ofLp.1 t))) t

end FourVolumes.EQ01.C06_03
