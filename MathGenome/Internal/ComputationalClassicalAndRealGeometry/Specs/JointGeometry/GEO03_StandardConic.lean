import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Quadrics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Normal form and homogeneous parameters for an isotropic nonsingular plane conic. -/

namespace JointGeometry.StandardConicSpec

open Matrix

variable {K : Type*} [Field K]

def standardEval (v : Fin 3 → K) : K :=
  v 0 * v 2 - v 1 ^ 2

def standardLocus (K : Type*) [Field K] : Set (Projectivization K (Fin 3 → K)) :=
  {p | ∃ (v : Fin 3 → K) (hv : v ≠ 0),
    Projectivization.mk K v hv = p ∧ standardEval v = 0}

def quadraticCoordinates (s : Fin 2 → K) : Fin 3 → K :=
  ![s 0 ^ 2, s 0 * s 1, s 1 ^ 2]

theorem quadraticCoordinates_ne_zero {s : Fin 2 → K} (hs : s ≠ 0) :
    quadraticCoordinates s ≠ 0 := by
  intro h
  have h0 : s 0 ^ 2 = 0 := congrFun h 0
  have h1 : s 1 ^ 2 = 0 := congrFun h 2
  apply hs
  funext i
  fin_cases i
  · change s 0 = 0
    exact (mul_eq_zero.mp (by simpa only [pow_two] using h0)).elim id id
  · change s 1 = 0
    exact (mul_eq_zero.mp (by simpa only [pow_two] using h1)).elim id id

theorem quadraticCoordinates_smul (t : K) (s : Fin 2 → K) :
    quadraticCoordinates (t • s) = t ^ 2 • quadraticCoordinates s := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i) i
  · change (t * s 0) ^ 2 = t ^ 2 * s 0 ^ 2
    ring
  · change (t * s 0) * (t * s 1) = t ^ 2 * (s 0 * s 1)
    ring
  · change (t * s 1) ^ 2 = t ^ 2 * s 1 ^ 2
    ring

def parametrization : Projectivization K (Fin 2 → K) → Projectivization K (Fin 3 → K) :=
  Projectivization.lift
    (fun s => Projectivization.mk K (quadraticCoordinates s.1)
      (quadraticCoordinates_ne_zero s.2))
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t h
      change a = t • b at h
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
      exact ⟨t ^ 2, by
        change t ^ 2 • quadraticCoordinates b = quadraticCoordinates a
        rw [h, quadraticCoordinates_smul]⟩)

def parameterMatrix (e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) : Matrix (Fin 3) (Fin 3) K :=
  let a := e ![1, 0] 0
  let b := e ![0, 1] 0
  let c := e ![1, 0] 1
  let d := e ![0, 1] 1
  Matrix.of ![![a ^ 2, 2 * a * b, b ^ 2],
    ![a * c, a * d + b * c, b * d], ![c ^ 2, 2 * c * d, d ^ 2]]

def normalForm : Prop :=
  ∀ {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0) (H : QuadricsSpec.HomogeneousQuadric K (Fin 3)),
    QuadricsSpec.IsNonsingular H → (QuadricsSpec.zeroLocus H).Nonempty →
    ∃ (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (m : K), m ≠ 0 ∧
      (∀ v, QuadricsSpec.homogeneousEval H (e v) = m * standardEval v) ∧
      ∀ p, ProjectiveSpec.projectivity e p ∈ QuadricsSpec.zeroLocus H ↔ p ∈ standardLocus K

def parametrizationMk : Prop :=
  ∀ {K : Type*} [Field K] (s : Fin 2 → K) (hs : s ≠ 0),
    parametrization (Projectivization.mk K s hs) =
      Projectivization.mk K (quadraticCoordinates s) (quadraticCoordinates_ne_zero hs)

def parametrizationBijective : Prop :=
  ∀ {K : Type*} [Field K],
    Function.Injective (@parametrization K _) ∧ Set.range (@parametrization K _) = standardLocus K

def parameterChange : Prop :=
  ∀ {K : Type*} [Field K] (e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)),
    ∃ E : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K),
      E.toLinearMap = (parameterMatrix e).mulVecLin ∧
      (∀ s, E (quadraticCoordinates s) = quadraticCoordinates (e s)) ∧
      ∀ p, ProjectiveSpec.projectivity E (parametrization p) =
        parametrization (ProjectiveSpec.projectivity e p)

end JointGeometry.StandardConicSpec
