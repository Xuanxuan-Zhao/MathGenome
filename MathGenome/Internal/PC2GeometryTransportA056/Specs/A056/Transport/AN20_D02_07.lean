import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropySupport

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace A056.OT.Spec

def entropySubgradient : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (μ ν : Pp (E d) 2 (by norm_num))
    (ρ : E d → ℝ) (C : ℝ) (π : ProbabilityMeasure (E d × E d)),
    entropy μ.law ≠ ⊤ → entropy ν.law ≠ ⊤ →
    (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (ρ x)) = μ.law →
    (∀ x, 0 < ρ x) → ContDiff ℝ 1 ρ →
    (∀ x, ‖gradient (Real.log ∘ ρ) x‖ ≤ C * (1 + ‖x‖)) →
    IsPowerOptimal μ ν π →
    let h := Real.log ∘ ρ
    let D := fun z : E d × E d => ⟪gradient h z.1, z.2 - z.1⟫
    (↑(∫ z, D z ∂(π : Measure (E d × E d))) : EReal) ≤ entropy ν.law - entropy μ.law ∧
    ∀ (V : E d → ℝ) (K : ℝ), ContDiff ℝ 1 V →
      ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
      Integrable V (μ.law : Measure (E d)) → Integrable V (ν.law : Measure (E d)) →
      MemLp (gradient V) 2 (μ.law : Measure (E d)) →
      let G := fun z : E d × E d => ⟪gradient (h + V) z.1, z.2 - z.1⟫
      Integrable G (π : Measure (E d × E d)) ∧
      (↑((∫ z, G z ∂(π : Measure (E d × E d))) + K / 2 * Wp μ ν ^ 2 : ℝ) : EReal) ≤
        freeEnergy V ν.law - freeEnergy V μ.law

end A056.OT.Spec
