import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Annulus

open Filter Finset
open scoped Topology

namespace ShiftLimits.Mixing.CommonCentreSpec

noncomputable section

/-- The ordinary mean on the integer interval `(l, r]`. -/
def subintervalMean (l r : ℕ) (b : OrdinaryV89.ArithmeticSequence) : ℂ :=
  LocalUniformity.finiteAverage (Ioc l r) b

/-- The ordinary, equally weighted average over starts `1 ≤ u ≤ t*N`. -/
def prefixCubeAverage (s m : ℕ) (b : OrdinaryV89.ArithmeticSequence)
    (t : ℝ) (N : ℕ) : ℝ :=
  LocalUniformity.finiteAverage (Icc 1 (NonzeroModelSpec.scale t N))
    (OrdinaryV89.A s m b)

/-- Long subintervals have the same mean as their containing annulus, and the
annulus centres agree asymptotically with the prefix mean. The estimate for the
prefix takes the supremum over fixed positive dilations after the upper limit. -/
def commonCentre : Prop :=
  ∀ (select : ModelErrorSpec.TieRule), ModelErrorSpec.IsTieRule select →
    ∀ s : ℕ, 2 ≤ s → ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      let ε := fun m : ℕ ↦ C * (ModelErrorSpec.delta select s m +
        (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹))
      Tendsto ε atTop (𝓝 0) ∧
      ∀ (N : ℕ → ℕ) (f : ℕ → Phase), Phase.RowConditions N f →
        (∀ α : ℝ, 0 < α →
          let X := fun j ↦ NonzeroModelSpec.scale α (N j)
          let A := fun j ↦ SmallPrimeModel.intervalMean (X j : ℝ)
            (f j).toArithmeticSequence
          (∀ (η : ℝ), 0 < η → ∀ (l r : ℕ → ℕ),
            (∀ᶠ j in atTop, X j ≤ l j ∧ r j ≤ 2 * X j ∧
              η * (X j : ℝ) ≤ ((r j - l j : ℕ) : ℝ)) →
            let D := fun j ↦ subintervalMean (l j) (r j) (f j).toArithmeticSequence - A j
            (∀ m : ℕ, 1 ≤ m → limsup (fun j ↦ ‖D j‖) atTop ≤ K * ε m / η) ∧
            Tendsto D atTop (𝓝 0)) ∧
          Tendsto (fun j ↦ A j - Phase.mean (N j) (f j).toArithmeticSequence)
            atTop (𝓝 0)) ∧
        ∀ m : ℕ, 1 ≤ m →
          (⨆ t : {t : ℝ // 0 < t}, limsup (fun j ↦
            prefixCubeAverage s m
              (fun n ↦ (f j).toArithmeticSequence n -
                Phase.mean (N j) (f j).toArithmeticSequence) t (N j)) atTop) ≤ ε m

end
end ShiftLimits.Mixing.CommonCentreSpec
