import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ClassicalGroups

open scoped Quaternion ContDiff Manifold Matrix.Norms.Operator

namespace Specs.GeoEleven.QuaternionMatrices

open MatrixModels IsometryMatrices ClassicalGroups SpecialIsometries

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
abbrev UnitQuaternion := Metric.sphere (0 : ℍ) 1
abbrev SU₂ := SUValue 2

instance quaternionFinrankFact : Fact (Module.finrank ℝ ℍ = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

/-- The first row records the four real quaternion coordinates. -/
def matrixQuaternionValue (A : Mat₂) : ℍ :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

def matrixQuaternionType := Mat₂ → ℍ

/-- The complex matrix of a quaternion in the convention of Result D02.06. -/
def quaternionEntries (q : ℍ) : Mat₂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

abbrev quaternionMatrixType : Type := ℍ →ₐ[ℝ] Mat₂

def quaternionMatrixValue : quaternionMatrixType where
  toFun := quaternionEntries
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionEntries, Complex.ext_iff]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionEntries, Complex.ext_iff]
  map_add' q r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionEntries, Complex.ext_iff, add_comm]
  map_mul' q r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionEntries, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff,
        Complex.mul_re, Complex.mul_im] <;> constructor <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionEntries, Algebra.algebraMap_eq_smul_one, Complex.ext_iff]

def quaternionMatrix_entriesType : Prop :=
  ∀ q, quaternionMatrixValue q = quaternionEntries q

def quaternionMatrix_detType : Prop :=
  ∀ q, (quaternionMatrixValue q).det = ((Quaternion.normSq (R := ℝ) q : ℝ) : ℂ)

def unitQuaternionLieGroupType : Prop :=
  LieGroup (𝓡 3) ∞ UnitQuaternion

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence uses the sphere charts and the smoothly embedded matrix
Lie group structure on the existing special unitary subgroup. -/
def unitQuaternionSU2Type : Prop :=
  letI : StarModule ℝ Mat₂ := realStarModule ℂ Mat₂
  let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryModel Mat₂) - 1))
  ∃ c : ChartedSpace B SU₂,
    letI := c
    MatrixGroupGeometry (E := B) (subgroupMatrixValValue SU₂)
      (Subtype.val : traceZeroSkewHermitian 2 → Mat₂) ∧
    ∃ e : UnitQuaternion ≃* SU₂,
      ContMDiff (𝓡 3) 𝓘(ℝ, B) ∞ e ∧
      ContMDiff 𝓘(ℝ, B) (𝓡 3) ∞ e.symm ∧
      (∀ q, subgroupMatrixValValue SU₂ (e q) = quaternionMatrixValue (q : ℍ)) ∧
      (∀ U, (e.symm U : ℍ) = matrixQuaternionValue (subgroupMatrixValValue SU₂ U))

end Specs.GeoEleven.QuaternionMatrices
