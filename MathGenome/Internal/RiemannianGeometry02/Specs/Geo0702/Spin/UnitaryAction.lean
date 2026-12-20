import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinModule
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

namespace Geo0702.Spin.UnitaryActionSpec

open CliffordSpec SpinModuleSpec
open SmoothManifolds.ModelData Set
open scoped ContDiff

abbrev Operator (m : ℕ) := Spinors m →L[ℂ] Spinors m

/-- The unitary group carries its usual embedded smooth structure in the
endomorphisms. Smoothness of the representation is expressed in this
ambient space in the covering charts. -/
def SmoothInCoverCharts {n m : ℕ} {f : SpinGroup n →* SpinCoverSpec.MatrixGroup.SO n}
    {A : SpinCoverSpec.MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)}
    (B : SpinCoverSpec.SpinGroupAtlas n f A) (ρ : SpinGroup n →* unitary (Operator m)) : Prop :=
  ∀ s x, x ∈ (B.chart s).target →
    ContDiffAt ℝ ∞ (fun z : Euclidean (SpinCoverSpec.MatrixGroup.dim n) =>
      (ρ ((B.chart s).symm ⟨z, mem_univ z⟩) : Operator m)) x.val

/-- Restriction of the real Clifford algebra representation on the prescribed
complex spinor module, with equivariance for the canonical conjugation cover. -/
def UnitaryAction : Prop :=
  ∀ (n m : ℕ) (hn : 2 ≤ n), (n = 2 * m ∨ n = 2 * m + 1) →
    ∃ π : Cl n →ₐ[ℝ] End m, (∀ v, π (ι n v) = action n m v) ∧
    ∃ ρ : SpinGroup n →* unitary (Operator m),
      (∀ s, ((ρ s : Operator m) : End m) = π (spinVal s)) ∧
      (∀ (e : SpinActionSpec.SO n ≃* SpinCoverSpec.MatrixGroup.SO n)
          (A : SpinCoverSpec.MatrixGroup.CayleyGroupAtlas n
            (Matrix.specialOrthogonalGroup (Fin n) ℝ))
          (B : SpinCoverSpec.SpinGroupAtlas n (SpinCoverSpec.frameCover hn e) A),
        SmoothInCoverCharts B ρ) ∧
      ∀ s v, ((ρ s : Operator m) : End m) * action n m v *
          (((ρ s)⁻¹ : unitary (Operator m)) : Operator m).toLinearMap =
        action n m ((SpinActionSpec.q n hn s).val v)

end Geo0702.Spin.UnitaryActionSpec
