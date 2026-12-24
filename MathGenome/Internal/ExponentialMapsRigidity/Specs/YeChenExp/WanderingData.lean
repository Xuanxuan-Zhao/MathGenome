import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FatouComponents
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field

open Set Function MeasureTheory D12Complex

namespace Specs.YeChenExp.WanderingData

/-- A wandering component has a tail of distinct components avoiding the
omitted value, with each transition a biholomorphism. -/
def wandering_tail_type : Prop :=
  ∀ (c z : ℂ), c ≠ 0 → z ∈ Julia.Fatou c →
    Injective (fun j : ℕ => Julia.fatouComponent c ((Exp.f c)^[j] z)) →
    ∃ N : ℕ,
      let U := fun j : ℕ => Julia.fatouComponent c ((Exp.f c)^[j + N] z)
      Injective U ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (∀ j, 0 ∉ U j) ∧
        ∀ j, IsBiholomorphism (U j) (U (j + 1)) (Exp.f c)

/-- The initial component contains two disjoint closed disks of positive radius. -/
def wandering_disks_type : Prop :=
  ∀ U : Set ℂ, IsOpen U → U.Nonempty →
    ∃ (x y : ℂ) (r s : ℝ), 0 < r ∧ 0 < s ∧
      Metric.closedBall x r ⊆ U ∧ Metric.closedBall y s ⊆ U ∧
      Disjoint (Metric.closedBall x r) (Metric.closedBall y s)

/-- The disk coefficients generate a complex two-dimensional family modulo
planar null sets. The forward data satisfy the pullback rule on consecutive
components, and the global coefficients are obtained by first entry. -/
def wandering_coefficients_type : Prop :=
  ∀ (c : ℂ) (U : ℕ → Set ℂ), c ≠ 0 →
    Pairwise (fun i j => Disjoint (U i) (U j)) →
    (∀ j, IsBiholomorphism (U j) (U (j + 1)) (Exp.f c)) →
    ∀ (x y : ℂ) (r s : ℝ), 0 < r → 0 < s →
    let A := Metric.closedBall x r
    let B := Metric.closedBall y s
    A ⊆ U 0 → B ⊆ U 0 → Disjoint A B →
    ∃ μ₁ μ₂ : ℂ → ℂ,
      (∀ a b : ℂ,
        let μ := fun z => a * μ₁ z + b * μ₂ z
        let seed := fun z => A.indicator (fun _ => a) z + B.indicator (fun _ => b) z
        let T := ⋃ j, U j
        Measurable μ ∧ (∀ z, ‖μ z‖ ≤ ‖a‖ + ‖b‖) ∧
        Field.InvariantCoefficient (Exp.f c) μ ∧ EqOn μ seed (U 0) ∧
        ∃ β : ℕ → ℂ → ℂ,
          (∀ j, Measurable (β j)) ∧ EqOn (β 0) seed (U 0) ∧
          (∀ j, EqOn (Field.pullback (Exp.f c) (β (j + 1))) (β j) (U j)) ∧
          (∀ z n j, (Exp.f c)^[n] z ∈ U j →
            (∀ k < n, (Exp.f c)^[k] z ∉ T) →
            μ z = Field.pullback ((Exp.f c)^[n]) (β j) z) ∧
          (∀ z, (∀ n : ℕ, (Exp.f c)^[n] z ∉ T) → μ z = 0)) ∧
      ∀ a b : ℂ, (fun z => a * μ₁ z + b * μ₂ z) =ᵐ[Base.planeArea] 0 →
        a = 0 ∧ b = 0

end Specs.YeChenExp.WanderingData
