import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MGaps

open Function Set Metric

namespace Specs.YeChenExp.MFirstRestrictions

/-- The pullback disks before maximal restriction, and the first positive
entry times of their images. The restrictions use the open parameter disks. -/
def first_entry_restrictions_type : Prop :=
  ∀ (c : Exp.Parameter) (x : ℂ) (n : ℕ) (κ : ℝ) (ψ χ : ℂ → ℂ),
    ¬ Exp.Hyperbolic c → x ≠ 0 → 0 < n →
    MGaps.priorLogMax c n x < κ → κ < MGaps.orbitLogModulus c n x →
    D12Complex.BiholomorphicPair Base.unitDisk
      {z : ℂ | z.re < -κ - Real.log ‖(c : ℂ)‖} ψ χ →
    ψ 0 = (Exp.f c)^[n - 1] x →
    let r := Real.exp (-κ)
    ∃ (s : ℕ → ℝ) (g : ℕ → ℂ → ℂ),
      s n = 1 ∧ EqOn (g (n - 1)) ψ Base.unitDisk ∧
      (∀ j < n,
        0 < s j ∧ s j ≤ s (j + 1) ∧
        Base.UnivalentOn (Base.disk 0 (s (j + 1))) (g j) ∧
        g j 0 = (Exp.f c)^[j] x ∧
        (∀ v ∈ Base.disk 0 (s j), r < ‖g j v‖) ∧
        (∀ t : ℝ, t ≤ s (j + 1) →
          (∀ v ∈ Base.disk 0 t, r < ‖g j v‖) → t ≤ s j) ∧
        (s j < s (j + 1) → ∃ v : ℂ, ‖v‖ = s j ∧ ‖g j v‖ = r)) ∧
      (∀ j, j + 1 < n → ∀ v ∈ Base.disk 0 (s (j + 1)),
        Exp.f c (g j v) = g (j + 1) v) ∧
      (∀ j < n, ∀ z ∈ g j '' Base.disk 0 (s (j + 1)),
        (Exp.f c)^[n - j] z ∈ Base.disk 0 r ∧
        ∀ k, 0 < k → k < n - j → r < ‖(Exp.f c)^[k] z‖) ∧
      (∀ j < n, ∀ k < n, j ≠ k →
        Disjoint (g j '' Base.disk 0 (s (j + 1))) (g k '' Base.disk 0 (s (k + 1)))) ∧
      (∀ j < n, ∃ p ∈ closedBall (0 : ℂ) r, p ∉ g j '' Base.disk 0 (s (j + 1)))

end Specs.YeChenExp.MFirstRestrictions
