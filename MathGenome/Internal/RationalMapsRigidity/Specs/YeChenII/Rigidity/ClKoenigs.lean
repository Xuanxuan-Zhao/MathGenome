import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClParamdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section

namespace YeChenII.ClKoenigsSpec

open Set Filter Function
open scoped Topology
open DiskSpec RatdefsSpec DynSpec CyclesSpec ClParamdefsSpec

/-- Koenigs convergence for a centered holomorphic family of returns. -/
def koenigsReturn_type : Prop :=
  ∀ {m : ℕ} {b₀ : ParameterSpace m} {R ρ : ℝ} {G : ParameterSpace m × ℂ → ℂ},
    0 < R → 0 < ρ →
    DifferentiableOn ℂ G (Metric.ball b₀ R ×ˢ Metric.ball 0 ρ) →
    (∀ b ∈ Metric.ball b₀ R, G (b, 0) = 0) →
    let mult := fun b => deriv (fun z => G (b, z)) 0
    0 < ‖mult b₀‖ → ‖mult b₀‖ < 1 →
    ∃ (r s κ C : ℝ) (L : ParameterSpace m × ℂ → ℂ),
      0 < r ∧ r ≤ R ∧ 0 < s ∧ s ≤ ρ ∧ 0 < κ ∧ κ < 1 ∧ 0 < C ∧
      (∃ lower upper : ℝ, κ ^ 2 < lower ∧ upper < κ ∧
        ∀ b ∈ Metric.ball b₀ r, lower ≤ ‖mult b‖ ∧ ‖mult b‖ ≤ upper) ∧
      (∀ b ∈ Metric.ball b₀ r, ∀ z ∈ Metric.ball 0 s, ‖G (b, z)‖ ≤ κ * ‖z‖) ∧
      (∀ b ∈ Metric.ball b₀ r, ∀ z ∈ Metric.ball 0 s, ∀ n : ℕ,
        ‖(mult b)⁻¹ ^ (n + 1) * ((fun w => G (b, w))^[n + 1]) z -
          (mult b)⁻¹ ^ n * ((fun w => G (b, w))^[n]) z‖ ≤
          C * ‖mult b‖⁻¹ ^ (n + 1) * κ ^ (2 * n) * ‖z‖ ^ 2) ∧
      TendstoLocallyUniformlyOn
        (fun n x => (mult x.1)⁻¹ ^ n * ((fun z => G (x.1, z))^[n]) x.2)
        L atTop (Metric.ball b₀ r ×ˢ Metric.ball 0 s) ∧
      DifferentiableOn ℂ L (Metric.ball b₀ r ×ˢ Metric.ball 0 s) ∧
      ∀ b ∈ Metric.ball b₀ r,
        L (b, 0) = 0 ∧ HasDerivAt (fun z => L (b, z)) 1 0 ∧
        ∀ z ∈ Metric.ball 0 s, L (b, G (b, z)) = mult b * L (b, z)

/-- Phase coordinates of a continued exact cycle in a normalized coefficient chart.
The sphere charts are fixed in the parameter and the plane arguments are centered
at the continued cycle points. The radius of the inverse disk is common to all phases. -/
def koenigsCycle_type : Prop :=
  ∀ {d p : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    {b₀ : ParameterSpace (2 * d + 1)} {R : ℝ}
    (f : ParameterSpace (2 * d + 1) → Rat d)
    (a₀ : ParameterSpace (2 * d + 1) → S),
    0 < R →
    (∀ b ∈ Metric.ball b₀ R, ∃ h : b ∈ rationalChartDomain i,
      f b = ratInCoefficientChart (by omega : 1 ≤ d) i ⟨b, h⟩) →
    ParameterSphereHolomorphicOn (Metric.ball b₀ R) a₀ →
    (∀ b ∈ Metric.ball b₀ R, HasExactPeriod (f b) (a₀ b) (p + 1)) →
    0 < ‖returnMultiplier (f b₀) (a₀ b₀) (p + 1)‖ →
    ‖returnMultiplier (f b₀) (a₀ b₀) (p + 1)‖ < 1 →
    let a := fun b (j : Fin (p + 1)) => ratIterate (f b) j.val (a₀ b)
    ∃ (r s t : ℝ) (c : Fin (p + 1) → D12Complex.SphereCoordinate)
      (L K : Fin (p + 1) → ParameterSpace (2 * d + 1) × ℂ → ℂ),
      0 < r ∧ r ≤ R ∧ 0 < s ∧ 0 < t ∧
      let B := Metric.ball b₀ r
      let χ := fun j => D12Complex.sphereCoordinate (c j)
      let lift := fun b j z => (χ j).symm (χ j (a b j) + z)
      let mult := fun b => returnMultiplierIn (χ 0) (f b) (a b 0) (p + 1)
      let G := fun b z => χ 0 (ratIterate (f b) (p + 1) (lift b 0 z)) - χ 0 (a b 0)
      (∀ b ∈ B, 0 < ‖mult b‖ ∧ ‖mult b‖ < 1) ∧
      (∀ b ∈ B, ∀ z ∈ Metric.ball 0 s,
        ratIterate (f b) (p + 1) (lift b 0 z) ∈ (χ 0).source ∧ G b z ∈ Metric.ball 0 s) ∧
      TendstoLocallyUniformlyOn
        (fun n x => (mult x.1)⁻¹ ^ n * (G x.1)^[n] x.2) (L 0) atTop
        (B ×ˢ Metric.ball 0 s) ∧
      (∀ j, DifferentiableOn ℂ (L j) (B ×ˢ Metric.ball 0 s) ∧
        DifferentiableOn ℂ (K j) (B ×ˢ Metric.ball 0 t) ∧
        ∀ b ∈ B, a b j ∈ (χ j).source ∧
          (∀ z ∈ Metric.ball (0 : ℂ) s, χ j (a b j) + z ∈ (χ j).target) ∧
          L j (b, 0) = 0 ∧ K j (b, 0) = 0 ∧
          Set.InjOn (fun z => L j (b, z)) (Metric.ball 0 s) ∧
          (∀ w ∈ Metric.ball 0 t, K j (b, w) ∈ Metric.ball 0 s ∧
            L j (b, K j (b, w)) = w)) ∧
      (∀ b ∈ B, HasDerivAt (fun z => L 0 (b, z)) 1 0) ∧
      ∃ u : ℝ, 0 < u ∧ u ≤ s ∧
        ∀ b ∈ B, ∀ z ∈ Metric.ball (0 : ℂ) u, ∀ j : Fin (p + 1),
          let k := if h : j.val + 1 < p + 1 then (⟨j.val + 1, h⟩ : Fin (p + 1)) else 0
          let y := ratIterate (f b) 1 (lift b j z)
          let w := χ k y - χ k (a b k)
          y ∈ (χ k).source ∧ w ∈ Metric.ball 0 s ∧
          L k (b, w) = (if j.val + 1 < p + 1 then 1 else mult b) * L j (b, z)

end YeChenII.ClKoenigsSpec
