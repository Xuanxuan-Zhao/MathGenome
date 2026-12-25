import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_06_Rows

namespace JointGeometry.MultiplicationRows

open scoped Matrix
open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {I : Ideal (MvPolynomial (Fin n) K)}

local notation "B" => MvPolynomial (Fin n) K ⧸ I

theorem coordinateMatricesCommute (b : Module.Basis ι K B) (i j : Fin n) :
    Commute (coordinateMatrix b i) (coordinateMatrix b j) := by
  unfold Commute SemiconjBy coordinateMatrix
  simp only [← map_mul (Algebra.leftMulMatrix b)]
  rw [mul_comm]

section Extension

variable {L : Type*} [Field L] [Algebra K L]

/-- A row entry after matrix multiplication is the functional applied to the
corresponding column, viewed as a vector of the quotient algebra. -/
private theorem vecMul_coordinateMatrix_apply (b : Module.Basis ι K B)
    (φ : B →ₗ[K] L) (i : Fin n) (j : ι) :
    (((fun k => φ (b k)) ᵥ* (coordinateMatrix b i).map (algebraMap K L)) j) =
      φ (Ideal.Quotient.mk I (X i) * b j) := by
  rw [Matrix.vecMul_apply_eq_sum]
  simp only [Matrix.map_apply, coordinateMatrix, Algebra.leftMulMatrix_eq_repr_mul]
  calc
    _ = ∑ k, b.repr (Ideal.Quotient.mk I (X i) * b j) k • φ (b k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.smul_def, mul_comm]
    _ = φ (∑ k, b.repr (Ideal.Quotient.mk I (X i) * b j) k • b k) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := by rw [b.sum_repr]

/-- The proof works over every extension field of the coefficient field. -/
theorem solutionIffEigenrowOver (b : Module.Basis ι K B) (a : Fin n → L) :
    (∀ f ∈ I, aeval a f = 0) ↔
      ∃ row : ι → L, row ≠ 0 ∧
        ∀ i : Fin n, row ᵥ* (coordinateMatrix b i).map (algebraMap K L) = a i • row := by
  let q := Ideal.Quotient.mk I
  constructor
  · intro h
    let ev := Ideal.Quotient.liftₐ I (aeval a) h
    let φ := ev.toLinearMap
    refine ⟨fun j => φ (b j), ?_, ?_⟩
    · intro hz
      have hφ : φ = 0 := b.ext fun j => congrFun hz j
      have h1 : φ 1 = 1 := ev.map_one
      rw [hφ, LinearMap.zero_apply] at h1
      exact zero_ne_one h1
    · intro i
      funext j
      rw [vecMul_coordinateMatrix_apply b φ i j]
      change ev (q (X i) * b j) = a i * ev (b j)
      rw [map_mul]
      have he : ev (q (X i)) = aeval a (X i) :=
        Ideal.Quotient.lift_mk I (aeval a).toRingHom h
      rw [he, aeval_X]
  · rintro ⟨row, hrow, heigen⟩
    let φ : B →ₗ[K] L := b.constr L row
    have hb (j : ι) : φ (b j) = row j := b.constr_basis L row j
    have hmul (i : Fin n) (x : B) : φ (q (X i) * x) = a i * φ x := by
      have he : φ.comp (Algebra.lmul K B (q (X i))) = a i • φ := by
        apply b.ext
        intro j
        change φ (q (X i) * b j) = a i * φ (b j)
        rw [← vecMul_coordinateMatrix_apply b φ i j, hb j]
        simp only [hb]
        exact congrFun (heigen i) j
      exact DFunLike.congr_fun he x
    have hpoly (f : MvPolynomial (Fin n) K) : φ (q f) = aeval a f * φ 1 := by
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, show q (algebraMap K _ c) = algebraMap K B c from rfl,
          Algebra.algebraMap_eq_smul_one, map_smul, AlgHom.commutes, Algebra.smul_def]
      | add p r hp hr =>
        rw [map_add, map_add, map_add, add_mul, hp, hr]
      | mul_X p i hp =>
        rw [map_mul, mul_comm (q p), hmul, hp, map_mul, aeval_X,
          mul_left_comm (a i), ← mul_assoc]
    have hone : φ 1 ≠ 0 := by
      intro hz
      apply hrow
      funext j
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (b j)
      rw [← hb j, ← hf, hpoly, hz, mul_zero]
      rfl
    intro f hf
    have hq : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
    have hz := hpoly f
    rw [hq, map_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_right hone

end Extension

theorem solutionIffEigenrow (b : Module.Basis ι K B) (a : Fin n → AlgebraicClosure K) :
    (∀ f ∈ I, aeval a f = 0) ↔
      ∃ row : ι → AlgebraicClosure K, row ≠ 0 ∧
        ∀ i : Fin n,
          row ᵥ* (coordinateMatrix b i).map (algebraMap K (AlgebraicClosure K)) = a i • row :=
  solutionIffEigenrowOver b a

end JointGeometry.MultiplicationRows
