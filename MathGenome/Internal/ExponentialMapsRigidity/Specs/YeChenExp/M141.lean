import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Function Set
open scoped ENNReal

namespace Specs.YeChenExp.M141

open CPuzzleDef CHeightDef

/-- Proposition 14.1. The displacement and derivative bounds are stated
pointwise over the disk and time range, respectively. -/
def singular_orbit_scale_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ →
    ∃ δ C β : ℝ, 0 < δ ∧ 0 < C ∧ 0 < β ∧
      (∀ N : ℕ, 1 ≤ N →
        let s := (Exp.b c N).toReal
        let U := Base.disk 0 (δ * s)
        (∀ j : ℕ, 1 ≤ j → j ≤ N → Disjoint ((Exp.f c)^[j] '' U) U) ∧
        (∀ j : ℕ, j < N → ∀ z ∈ U, ‖(Exp.f c)^[j] z - Exp.a c j‖ ≤ Real.log 2) ∧
        ENNReal.ofReal (δ * s) ≤ MRegime.univalenceRadius ((Exp.f c)^[N]) ∧
        MRegime.univalenceRadius ((Exp.f c)^[N]) ≤ ENNReal.ofReal (C * s) ∧
        (∀ j : ℕ, j < N → s * ‖Exp.D c j‖ ≤ C) ∧
        δ * s ≤ centralRadius c Γ N ∧ centralRadius c Γ N ≤ C * s ∧
        (Exp.b c (2 * N)).toReal ≤ s ∧ s ≤ C * (Exp.b c (2 * N)).toReal ∧
        δ * (N : ℝ) ^ (-β) ≤ s) ∧
      (∀ K : ℝ, 1 ≤ K → ∃ H : ℝ, 0 < H ∧
        ∀ (x : ℂ) (q m i : ℕ), PuzzleAdmissible c Γ x q m →
          1 ≤ i → i ≤ q → (x ≠ 0 ∨ i < q) →
          ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q i‖ →
          (δ / K) * (Exp.b c i).toReal ≤ ‖lagPoint c x q i‖ ∧
          lagHeight c Γ x q m i ≤ ENNReal.ofReal H)

end Specs.YeChenExp.M141
