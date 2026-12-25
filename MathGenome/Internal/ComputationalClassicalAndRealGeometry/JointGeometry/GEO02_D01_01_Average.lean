import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_InvariantDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_01_Average
import Mathlib.Algebra.Group.Units.Equiv

namespace JointGeometry.GEO02.Invariants

open MvPolynomial

noncomputable section

variable {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G]

@[simp]
theorem substitution_one :
    substitution (1 : Matrix (Fin n) (Fin n) k) = AlgHom.id k (MvPolynomial (Fin n) k) := by
  classical
  apply MvPolynomial.algHom_ext
  intro j
  simp [Matrix.one_apply]

theorem substitution_mul (M N : Matrix (Fin n) (Fin n) k) :
    substitution (M * N) = (substitution M).comp (substitution N) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, substitution_X, map_sum, map_smul,
    Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem substitution_mem_degree (M : Matrix (Fin n) (Fin n) k) (d : ℕ)
    {f : MvPolynomial (Fin n) k} (hf : f ∈ degreePiece k n d) :
    substitution M f ∈ degreePiece k n d := by
  change f.IsHomogeneous d at hf
  change (aeval (fun j => ∑ i : Fin n, M i j • X i) f).IsHomogeneous d
  refine (one_mul d) ▸ hf.aeval _ (fun j => ?_)
  exact (degreePiece k n 1).sum_mem fun i _ =>
    (degreePiece k n 1).smul_mem _ (isHomogeneous_X k i)

private theorem substitution_inv_apply (A : MatrixRepresentation k n G)
    (g : G) (f : MvPolynomial (Fin n) k) :
    substitution (A g⁻¹) (substitution (A g) f) = f := by
  rw [← AlgHom.comp_apply, ← substitution_mul, ← map_mul, inv_mul_cancel, map_one,
    substitution_one, AlgHom.id_apply]

/-- The group element's action on the polynomial algebra, with the inverse
action given by substitution for the inverse group element. -/
def substitutionAlgEquiv (A : MatrixRepresentation k n G) (g : G) :
    MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k where
  __ := substitution (A g)
  invFun := substitution (A g⁻¹)
  left_inv := substitution_inv_apply A g
  right_inv f := by
    change substitution (A g) (substitution (A g⁻¹) f) = f
    simpa only [inv_inv] using substitution_inv_apply A g⁻¹ f

theorem substitution_graded_equiv (k : Type*) [Field k] (n : ℕ) (G : Type*) [Group G]
    (A : MatrixRepresentation k n G) (g : G) :
    ∃ e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k,
      e.toAlgHom = substitution (A g) ∧
        ∀ (d : ℕ) (f : MvPolynomial (Fin n) k), e f ∈ degreePiece k n d ↔ f ∈ degreePiece k n d := by
  refine ⟨substitutionAlgEquiv A g, rfl, fun d f => ?_⟩
  change substitution (A g) f ∈ degreePiece k n d ↔ f ∈ degreePiece k n d
  refine ⟨fun hf => ?_, substitution_mem_degree (A g) d⟩
  simpa only [substitution_inv_apply] using substitution_mem_degree (A g⁻¹) d hf

/-- The action of a group element restricted to the homogeneous component. -/
def degreeAction (A : MatrixRepresentation k n G) (d : ℕ) (g : G) :
    degreePiece k n d →ₗ[k] degreePiece k n d :=
  ((substitution (A g)).toLinearMap.comp (degreePiece k n d).subtype).codRestrict _
    (fun f => substitution_mem_degree (A g) d f.property)

variable [Fintype G]

theorem reynolds_mem_fixed (A : MatrixRepresentation k n G) (f : MvPolynomial (Fin n) k) :
    reynolds A f ∈ fixedSubalgebra A := by
  rw [mem_fixedSubalgebra, reynolds_apply]
  intro h
  rw [map_smul, map_sum]
  simp_rw [← AlgHom.comp_apply, ← substitution_mul, ← map_mul]
  exact congrArg (((Fintype.card G : k)⁻¹) • ·) <|
    Equiv.sum_comp (Equiv.mulLeft h) (fun g => substitution (A g) f)

theorem reynolds_of_fixed (A : MatrixRepresentation k n G) (hcard : IsUnit (Fintype.card G : k))
    {f : MvPolynomial (Fin n) k} (hf : f ∈ fixedSubalgebra A) : reynolds A f = f := by
  rw [mem_fixedSubalgebra] at hf
  simp only [reynolds_apply, hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ hcard.ne_zero, one_smul]

theorem reynolds_mul_of_fixed (A : MatrixRepresentation k n G)
    {a : MvPolynomial (Fin n) k} (ha : a ∈ fixedSubalgebra A) (f : MvPolynomial (Fin n) k) :
    reynolds A (a * f) = a * reynolds A f := by
  rw [mem_fixedSubalgebra] at ha
  simp only [reynolds_apply, map_mul, ha, Finset.mul_sum, mul_smul_comm]

theorem reynolds_mem_degree (A : MatrixRepresentation k n G) (d : ℕ)
    {f : MvPolynomial (Fin n) k} (hf : f ∈ degreePiece k n d) :
    reynolds A f ∈ degreePiece k n d := by
  rw [reynolds_apply]
  exact (degreePiece k n d).smul_mem _ <|
    (degreePiece k n d).sum_mem fun g _ => substitution_mem_degree (A g) d hf

/-- The Reynolds operator restricted to the homogeneous component. -/
def degreeReynolds (A : MatrixRepresentation k n G) (d : ℕ) :
    degreePiece k n d →ₗ[k] degreePiece k n d :=
  ((reynolds A).comp (degreePiece k n d).subtype).codRestrict _
    (fun f => reynolds_mem_degree A d f.property)

theorem reynolds_image_degree (A : MatrixRepresentation k n G)
    (hcard : IsUnit (Fintype.card G : k)) (d : ℕ) :
    ((degreePiece k n d).map (reynolds A)).comap (degreePiece k n d).subtype =
      degreeFixed A d := by
  ext f
  change (∃ x ∈ degreePiece k n d, reynolds A x = f.val) ↔ f.val ∈ fixedSubalgebra A
  constructor
  · rintro ⟨x, _, hx⟩
    rw [← hx]
    exact reynolds_mem_fixed A x
  · intro hf
    exact ⟨f, f.property, reynolds_of_fixed A hcard hf⟩

theorem range_degreeReynolds (A : MatrixRepresentation k n G)
    (hcard : IsUnit (Fintype.card G : k)) (d : ℕ) :
    LinearMap.range (degreeReynolds A d) = degreeFixed A d := by
  rw [← reynolds_image_degree A hcard d]
  ext f
  change (∃ x : degreePiece k n d, degreeReynolds A d x = f) ↔
    (∃ x ∈ degreePiece k n d, reynolds A x = f.val)
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩
  · rintro ⟨x, hxd, hx⟩
    exact ⟨⟨x, hxd⟩, Subtype.ext hx⟩

end

end JointGeometry.GEO02.Invariants
