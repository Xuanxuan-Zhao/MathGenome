import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtComplete

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace YeChenII.RtFirstSpec

open RtCompleteSpec Specs.YeChenII.FlowExist

/-- The flow parametrization in the compactifying plane coordinate. -/
def returnMap (F : Field) (σ : ℝ → ℂ) (w : ℂ) : ℂ :=
  flow F w.re (σ w.im)

def timeStrip (A J : Set ℝ) : Set ℂ :=
  {w | w.re ∈ A ∧ w.im ∈ J}

/-- Earliest return from a closed subinterval to the full transversal.
The caps are the frontier of the compactified region in its plane chart. -/
def firstReturn_type : Prop :=
  ∀ (S U poles : Set ℂ) (form X : ℂ → ℂ) (F : Field)
    (σ : ℝ → ℂ) (c d a b t₀ : ℝ),
    IsCompact S → IsOpen U → S ⊆ U → poles ⊆ S → poles.Finite →
    DifferentiableOn ℂ X U → DifferentiableOn ℂ form (U \ poles) →
    (∀ z ∈ U \ poles, form z * X z = 1) →
    (∀ p ∈ poles, X p = 0 ∧ ∃ r, 0 ≤ r.re ∧ SimpleTimePole form p r) →
    CompleteExtension S X F →
    c ≤ a → a < b → b ≤ d → 0 < t₀ →
    MapsTo σ (Icc c d) (interior S \ poles) → InjOn σ (Icc c d) →
    (∀ v ∈ Icc c d, HasDerivAt σ (Complex.I * X (σ v)) v) →
    (∀ v ∈ Icc a b, ∀ t ∈ Ioo 0 t₀,
      flow F t (σ v) ∉ frontier S ∧ flow F t (σ v) ∉ σ '' Icc c d) →
    (∀ v ∈ Icc a b, ∀ t > (0 : ℝ), flow F t (σ v) ∈ frontier S →
      (∀ s ∈ Ico 0 t, flow F s (σ v) ∉ frontier S) →
      ∃ s ∈ Ioo 0 t, flow F s (σ v) ∈ σ '' Icc c d) →
    ∃ (K : Set ℂ) (T v₀ u₀ : ℝ),
      IsCompact K ∧ K ⊆ S \ poles ∧
      (∫⁻ z in K, ENNReal.ofReal (‖form z‖ ^ 2) ∂volume) < ⊤ ∧
      t₀ ≤ T ∧ v₀ ∈ Icc a b ∧ u₀ ∈ Icc c d ∧ flow F T (σ v₀) = σ u₀ ∧
      (∀ v ∈ Icc a b, ∀ t ∈ Ioo 0 T, flow F t (σ v) ∉ σ '' Icc c d) ∧
      (∀ v ∈ Icc a b, ∀ t ∈ Icc 0 T, flow F t (σ v) ∉ frontier S) ∧
      MapsTo (returnMap F σ) (timeStrip (Icc 0 T) (Icc a b)) K ∧
      InjOn (returnMap F σ) (timeStrip (Ico 0 T) (Icc a b)) ∧
      (∀ L ∈ Ioo 0 T, ENNReal.ofReal (L * (b - a)) ≤
        ∫⁻ z in K, ENNReal.ofReal (‖form z‖ ^ 2) ∂volume) ∧
      (∀ w ∈ timeStrip (Icc 0 T) (Ioo a b),
        HasDerivAt (returnMap F σ) (X (returnMap F σ w)) w ∧
        ∀ h : ℂ, form (returnMap F σ w) * (fderiv ℝ (returnMap F σ) w) h = h) ∧
      (∀ δ : ℝ, u₀ = v₀ + δ → MapsTo (fun v => v + δ) (Icc a b) (Icc c d) →
        ∀ v ∈ Icc a b, flow F T (σ v) = σ (v + δ))

end YeChenII.RtFirstSpec
