import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGradientFunctional

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ContDiff RealInnerProductSpace
namespace A056.OT.Dynamic
open A056.Transport

def Spec.velocityRiesz : Prop :=
  ∀ {n : ℕ} {a b : ℝ}, a ≤ b →
  ∀ (μ : Curve n a b) (K : Kernel ℝ (E n)), Represents μ K →
  ∀ [m : MetricSpace (Law₂ n)], m.dist = Wp →
  ∀ f : ℝ → Law₂ n, (∀ t : Icc a b, f t = μ t) → AC2 f a b →
  let dt := volume.restrict (Icc a b)
  let M := Measure.compProd dt K
  let s := metricSpeed f (Icc a b)
  ∃ v : Velocity n, Measurable v ∧ MemLp v 2 M ∧
    (∃ V : Lp (E n) 2 M, v =ᵐ[M] V ∧
      V ∈ closure {G : Lp (E n) 2 M | ∃ p ∈ gradientPairs K, p.1 =ᵐ[M] G}) ∧
    (∀ p ∈ gradientPairs K, (∫ z, ⟪v z, p.1 z⟫ ∂M) = ∫ t, p.2 t ∂dt) ∧
    (∀ I : Set ℝ, MeasurableSet I →
      (∫ t in I, rms (K t) (fun x => v (t,x)) ^ 2 ∂dt) ≤ ∫ t in I, s t ^ 2 ∂dt) ∧
    (∀ᵐ t ∂dt, rms (K t) (fun x => v (t,x)) ≤ s t) ∧
    (∀ (c : ℝ → ℝ) (φ : E n → ℝ), ContDiff ℝ ∞ c → HasCompactSupport c →
      tsupport c ⊆ Ioo a b → ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let D := fun z : ℝ × E n => deriv c z.1 * φ z.2 + ⟪v z, c z.1 • gradient φ z.2⟫
      Integrable D M ∧ (∫ z, D z ∂M) = 0)
end A056.OT.Dynamic
