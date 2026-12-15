import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic

namespace OrdinaryV89.AffinePrimeWeightSpec

open LocalUniformity

/-- For fixed order, the bound holds for every signed step family. The threshold
may depend on the step family. The group Gowers norm averages over all cubes,
including those with repeated vertices. -/
def uniformBoundStatement : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
    ∀ d : Fin l → ℤ, (∀ j, d j ≠ 0) →
      ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
        let s := l + 1
        let D := Finset.univ.sup (fun j => (d j).natAbs)
        let M := 20 * (s + 1).factorial * (1 + D).factorial * P + 1
        ∀ w : ZMod M → ℂ,
          (∀ q, q.val ∉ primeBand P → w q = 0) →
          (∀ q, ‖w q‖ ≤ (P : ℝ) / (primeBandCount P : ℝ)) →
          CubeSpec.groupGowers s w ≤ C

end OrdinaryV89.AffinePrimeWeightSpec
