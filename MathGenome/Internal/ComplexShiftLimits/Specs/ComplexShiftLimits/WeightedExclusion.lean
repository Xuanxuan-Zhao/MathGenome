import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Lattice
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MixedInverse

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.WeightedExclusionSpec

open Companion.ArrayDataSpec Companion.AnalyticDataSpec

/-- A character of a fixed tuple of phases, as a completely multiplicative phase. -/
noncomputable def characterPhase {s : ℕ} (f : Fin s → ShiftSpec.Phase)
    (v : LatticeSpec.ExponentVector s) : ShiftSpec.Phase :=
  ShiftLimits.Phase.ofFun (fun n => NoiseSpec.torusCharacter v (fun i => f i n))
    (by simp [NoiseSpec.torusCharacter]) (by simp [NoiseSpec.torusCharacter]) (by
      intro m n hm hn
      simp only [NoiseSpec.torusCharacter, ShiftLimits.Phase.map_mul _ hm hn, mul_zpow,
        Finset.prod_mul_distrib])

abbrev characterPhaseType := type_of% @characterPhase

/-- A surviving position-weighted character test forces one fixed primitive
character per site, simultaneously along a further subsequence of the original
cutoffs. The periodic weight can in particular be a fixed residue indicator. -/
def weightedCharacterApproximationStatement : Prop :=
  ∀ {s k : ℕ} {d : ℕ+} (N : ℕ → ℕ+) (f : Fin s → ShiftSpec.Phase)
    (h : Fin k → ℤ) (v : Fin k → LatticeSpec.ExponentVector s)
    (ψ : PeriodicWeight d) (W : ℝ → ℂ),
    Tendsto N atTop atTop → Function.Injective h → ContinuousOn W (Set.Icc 0 1) →
    (∃ δ > (0 : ℝ), ∃ᶠ m in atTop,
      δ ≤ ‖(∑ n ∈ Finset.Icc 1 (N m : ℕ),
        W ((n : ℝ) / ((N m : ℕ) : ℝ)) * (weightAt ψ (n : ℤ) *
          ∏ j, (NoiseSpec.torusCharacter (v j)
            (fun i => (f i).circleExtend ((n : ℤ) + h j)) : ℂ))) /
        ((N m : ℕ) : ℂ)‖) →
    ∃ (σ : ℕ → ℕ) (χ : Fin k → ResidueSpec.ModelCharacter)
      (t : ℕ → Fin k → ℝ) (C : ℝ), StrictMono σ ∧ 0 < C ∧
      ∀ m j, |t m j| ≤ C * ((N (σ m) : ℕ) : ℝ) ^ (max 2 k) ∧
        ShiftSpec.delta (N (σ m) : ℕ) (characterPhase f (v j))
          (twistPhase (χ j) (t m j)) ≤ C

end ComplexShiftLimits.WeightedExclusionSpec
