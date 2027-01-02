import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.LocalOrientation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Instances.Matrix
noncomputable section
namespace IndexGeometry.TOP08.MarkedLinearDegree
open Matrix CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {n : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev origin (n : ℕ) := localPair (Fin n → ℝ) 0
abbrev homologyZ (n : ℕ) := relativeHomologyFunctor ℤ ℤ (n : ℤ)

lemma mulVec_nonzero {A : Square n} (ha : A.det ≠ 0) {v : Fin n → ℝ} (hv : v ≠ 0) :
    A *ᵥ v ≠ 0 := by
  have hi : Function.Injective A.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha))
  exact fun h => hv (hi (h.trans (mulVec_zero A).symm))

def linearPair (A : Square n) (ha : A.det ≠ 0) : origin n ⟶ origin n :=
  ⟨TopCat.ofHom ⟨A.mulVec,continuous_const.matrix_mulVec continuous_id⟩,
    fun _ hv => mulVec_nonzero ha hv⟩

abbrev act (A : Square n) (ha : A.det ≠ 0) := (homologyZ n).map (linearPair A ha)

def expected : Prop :=
  ∀ (n : ℕ) (A : Square n) (h : A.det ≠ 0),
    act A h = if 0 < A.det then 𝟙 _ else -𝟙 _
end IndexGeometry.TOP08.MarkedLinearDegree
