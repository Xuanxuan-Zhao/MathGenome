import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SU2Sphere

open scoped Quaternion ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Specs.GeoEleven.QuaternionAction

open QuaternionMatrices MatrixModels IsometryMatrices SpecialIsometries

abbrev Mat₃ := Matrix (Fin 3) (Fin 3) ℝ
abbrev SO₃ := SOValue 3
abbrev SU2Model := EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryModel Mat₂) - 1))
abbrev SO3Model := IsometryModel Mat₃

/-- Quaternion with real part zero and the given coefficients in order i, j, k. -/
def imaginaryQuaternion (v : Fin 3 → ℝ) : ℍ := ⟨0, v 0, v 1, v 2⟩

def imaginaryCoordinates (q : ℍ) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

def imaginaryPart : Submodule ℝ ℍ where
  carrier := {q | q.re = 0}
  zero_mem' := rfl
  add_mem' := by
    intro q r hq hr
    change q.re + r.re = 0
    rw [show q.re = 0 from hq, show r.re = 0 from hr, add_zero]
  smul_mem' := by
    intro a q hq
    change a * q.re = 0
    rw [show q.re = 0 from hq, mul_zero]

def imaginaryBasisVector (j : Fin 3) : ℍ :=
  imaginaryQuaternion (Pi.single j 1)

/-- The columns of the ambient conjugation formula in the basis i, j, k. -/
def conjugationMatrix (q : ℍ) : Mat₃ :=
  Matrix.of (fun i j => imaginaryCoordinates (q * imaginaryBasisVector j * star q) i)

def conjugationMatrixType := ℍ → Mat₃

/-- The columns of the commutator with `u` on the imaginary quaternions. -/
def commutatorMatrix (u : ℍ) : Mat₃ :=
  Matrix.of (fun i j => imaginaryCoordinates
    (u * imaginaryBasisVector j - imaginaryBasisVector j * u) i)

def commutatorMatrixType := ℍ → Mat₃

def quaternionConjugationIsometryType : Prop :=
  ∀ (q : UnitQuaternion) (v : ℍ), v.re = 0 →
    ((q : ℍ) * v * star (q : ℍ)).re = 0 ∧
    ‖(q : ℍ) * v * star (q : ℍ)‖ = ‖v‖ ∧
    imaginaryQuaternion (conjugationMatrix (q : ℍ) *ᵥ imaginaryCoordinates v) =
      (q : ℍ) * v * star (q : ℍ)

def quaternionCommutatorActionType : Prop :=
  ∀ (u v : ℍ), u.re = 0 → v.re = 0 →
    imaginaryQuaternion (commutatorMatrix u *ᵥ imaginaryCoordinates v) = u * v - v * u

set_option backward.isDefEq.respectTransparency false in
def quaternionActionType : Prop :=
  ∃ c : ChartedSpace SU2Model SU₂, ∃ d : ChartedSpace SO3Model SO₃,
    letI := c
    letI := d
    IsManifold 𝓘(ℝ, SU2Model) ∞ SU₂ ∧ LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ ∧
    IsManifold 𝓘(ℝ, SO3Model) ∞ SO₃ ∧ LieGroup 𝓘(ℝ, SO3Model) ∞ SO₃ ∧
    ∃ f : SU₂ →* SO₃,
      (∀ U, subgroupMatrixValValue SO₃ (f U) =
        conjugationMatrix (matrixQuaternionValue (subgroupMatrixValValue SU₂ U))) ∧
      ContMDiff 𝓘(ℝ, SU2Model) 𝓘(ℝ, SO3Model) ∞ f ∧
      (∀ U, f U = 1 ↔ subgroupMatrixValValue SU₂ U = 1 ∨
        subgroupMatrixValValue SU₂ U = -1) ∧
      ∃ eSU : TangentSpace 𝓘(ℝ, SU2Model) (1 : SU₂) ≃ₗ[ℝ] imaginaryPart,
      ∃ eSO : TangentSpace 𝓘(ℝ, SO3Model) (1 : SO₃) ≃ₗ[ℝ] skewSymmetric 3,
        (∀ u, (eSU u : ℍ) = mfderiv 𝓘(ℝ, SU2Model) 𝓘(ℝ, ℍ)
          (matrixQuaternionValue ∘ subgroupMatrixValValue SU₂) 1 u) ∧
        (∀ w, (eSO w : Mat₃) = mfderiv 𝓘(ℝ, SO3Model) 𝓘(ℝ, Mat₃)
          (subgroupMatrixValValue SO₃) 1 w) ∧
        (∀ u, (eSO (LieGroups.groupHomDifferentialValue (E := SU2Model) (F := SO3Model) f u) : Mat₃) =
          commutatorMatrix (eSU u : ℍ)) ∧
        Function.Bijective (LieGroups.groupHomDifferentialValue (E := SU2Model) (F := SO3Model) f)

end Specs.GeoEleven.QuaternionAction
