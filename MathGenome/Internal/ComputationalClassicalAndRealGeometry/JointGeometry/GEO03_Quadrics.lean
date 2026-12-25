import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Quadrics
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix

namespace JointGeometry.Quadrics

@[inherit_doc QuadricsSpec.AffineQuadric]
abbrev AffineQuadric := QuadricsSpec.AffineQuadric
@[inherit_doc QuadricsSpec.affineEval]
noncomputable abbrev affineEval := @QuadricsSpec.affineEval
abbrev IsCritical := @QuadricsSpec.IsCritical
@[inherit_doc QuadricsSpec.IsOrthogonal]
abbrev IsOrthogonal := @QuadricsSpec.IsOrthogonal
@[inherit_doc QuadricsSpec.AffineEquivalent]
abbrev AffineEquivalent := @QuadricsSpec.AffineEquivalent
abbrev EuclideanEquivalent := @QuadricsSpec.EuclideanEquivalent
abbrev ScaledAffineEquivalent := @QuadricsSpec.ScaledAffineEquivalent
abbrev ScaledEuclideanEquivalent := @QuadricsSpec.ScaledEuclideanEquivalent
@[inherit_doc QuadricsSpec.eigenvalueMultiset]
noncomputable abbrev eigenvalueMultiset := @QuadricsSpec.eigenvalueMultiset

@[inherit_doc QuadricsSpec.symmetricMatrices]
abbrev symmetricMatrices := QuadricsSpec.symmetricMatrices
@[inherit_doc QuadricsSpec.HomogeneousQuadric]
abbrev HomogeneousQuadric := @QuadricsSpec.HomogeneousQuadric
@[inherit_doc QuadricsSpec.ProjectiveEquation]
abbrev ProjectiveEquation := @QuadricsSpec.ProjectiveEquation
@[inherit_doc QuadricsSpec.pairing]
abbrev pairing := @QuadricsSpec.pairing
abbrev homogeneousEval := @QuadricsSpec.homogeneousEval
@[inherit_doc QuadricsSpec.zeroLocus]
abbrev zeroLocus := @QuadricsSpec.zeroLocus
@[inherit_doc QuadricsSpec.projectiveLocus]
noncomputable abbrev projectiveLocus := @QuadricsSpec.projectiveLocus
@[inherit_doc QuadricsSpec.linearTerm]
abbrev linearTerm := @QuadricsSpec.linearTerm
@[inherit_doc QuadricsSpec.tangentSpace]
abbrev tangentSpace := @QuadricsSpec.tangentSpace
@[inherit_doc QuadricsSpec.IsNonsingular]
abbrev IsNonsingular := @QuadricsSpec.IsNonsingular

private theorem dotProduct_mulVec_comm {K ι : Type*} [Field K] [Fintype ι]
    {A : Matrix ι ι K} (hA : A.IsSymm) (x y : ι → K) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  simpa only [hA.eq] using Matrix.dotProduct_transpose_mulVec A x y

private theorem matrix_eq_of_quadratic_eq {K ι : Type*} [Field K] [Fintype ι]
    (h2 : (2 : K) ≠ 0) {A B : Matrix ι ι K} (hA : A.IsSymm) (hB : B.IsSymm)
    (hq : ∀ x : ι → K, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  have polar {M : Matrix ι ι K} (hM : M.IsSymm) (x y : ι → K) :
      2 * (x ⬝ᵥ (M *ᵥ y)) =
        (x + y) ⬝ᵥ (M *ᵥ (x + y)) - x ⬝ᵥ (M *ᵥ x) - y ⬝ᵥ (M *ᵥ y) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_mulVec_comm hM y x]
    ring
  have hbil (x y : ι → K) : x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := by
    apply mul_left_cancel₀ h2
    rw [polar hA, polar hB, hq (x + y), hq x, hq y]
  ext i j
  simpa [Matrix.mulVec_single_one, Matrix.col] using hbil (Pi.single i 1) (Pi.single j 1)

section Affine

variable {ι : Type*} [Fintype ι]

/-- The polynomial function determines each of its symmetric coefficient data. -/
theorem affineEval_injective : Function.Injective (@affineEval ι _) := by
  classical
  intro q r h
  have hc : q.c = r.c := by
    simpa [QuadricsSpec.affineEval] using congrFun h 0
  have hb : q.b = r.b := by
    have hdot (x : ι → ℝ) : q.b ⬝ᵥ x = r.b ⬝ᵥ x := by
      have hp := congrFun h x
      have hn := congrFun h (-x)
      simp only [affineEval, QuadricsSpec.affineEval, Matrix.mulVec_neg, neg_dotProduct,
        dotProduct_neg, neg_neg] at hp hn
      linarith only [hp, hn]
    funext i
    simpa using hdot (Pi.single i 1)
  have hquad (x : ι → ℝ) : x ⬝ᵥ (q.A *ᵥ x) = x ⬝ᵥ (r.A *ᵥ x) := by
    have hx := congrFun h x
    simpa [QuadricsSpec.affineEval, hb, hc] using hx
  have hA : q.A = r.A :=
    matrix_eq_of_quadratic_eq two_ne_zero q.symmetric r.symmetric hquad
  cases q
  cases r
  congr

/-- The roots of the characteristic polynomial are the eigenbasis list with multiplicity. -/
theorem eigenvalueMultiset_eq_eigenvalues [DecidableEq ι] (q : AffineQuadric ι)
    (h : q.A.IsHermitian) :
    eigenvalueMultiset q = Finset.univ.val.map h.eigenvalues := by
  simpa [QuadricsSpec.eigenvalueMultiset, Function.comp_def] using
    h.roots_charpoly_eq_eigenvalues

theorem eigenvalueMultiset_card [DecidableEq ι] (q : AffineQuadric ι) :
    (eigenvalueMultiset q).card = Fintype.card ι := by
  rw [eigenvalueMultiset_eq_eigenvalues q (Matrix.isHermitian_iff_isSymm.mpr q.symmetric)]
  simp

end Affine

section Homogeneous

variable {K ι : Type*} [Field K] [Fintype ι]

theorem pairing_comm (H : HomogeneousQuadric K ι) (x y : ι → K) :
    pairing H x y = pairing H y x :=
  dotProduct_mulVec_comm H.property x y

/-- In characteristic different from two the homogeneous polynomial determines its matrix. -/
theorem homogeneousEval_injective (h2 : (2 : K) ≠ 0) :
    Function.Injective (@homogeneousEval K ι _ _) := by
  intro H G h
  apply Subtype.ext
  exact matrix_eq_of_quadratic_eq h2 H.property G.property (congrFun h)

@[simp]
theorem linearTerm_apply (H : HomogeneousQuadric K ι) (x y : ι → K) :
    linearTerm H x y = 2 * pairing H x y :=
  rfl

theorem linearTerm_expansion (H : HomogeneousQuadric K ι) (x y : ι → K) (s : K) :
    homogeneousEval H (x + s • y) =
      homogeneousEval H x + s * linearTerm H x y + s ^ 2 * homogeneousEval H y := by
  simp only [linearTerm_apply, QuadricsSpec.homogeneousEval, QuadricsSpec.pairing,
    Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, dotProduct_mulVec_comm H.property y x]
  ring

theorem homogeneousEval_smul (H : HomogeneousQuadric K ι) (a : K) (x : ι → K) :
    homogeneousEval H (a • x) = a ^ 2 * homogeneousEval H x := by
  simp only [QuadricsSpec.homogeneousEval, QuadricsSpec.pairing, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem smul_homogeneousEval (a : K) (H : HomogeneousQuadric K ι) (x : ι → K) :
    homogeneousEval (a • H) x = a * homogeneousEval H x := by
  simp only [QuadricsSpec.homogeneousEval, QuadricsSpec.pairing, Submodule.coe_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

@[simp]
theorem mem_zeroLocus_mk (H : HomogeneousQuadric K ι) (x : ι → K) (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ zeroLocus H ↔ homogeneousEval H x = 0 := by
  change (∃ (y : ι → K) (hy : y ≠ 0),
    Projectivization.mk K y hy = Projectivization.mk K x hx ∧ homogeneousEval H y = 0) ↔ _
  constructor
  · rintro ⟨y, hy, heq, hzero⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K y x hy hx).mp heq
    change (a : K) • x = y at ha
    rw [← ha, homogeneousEval_smul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ a.ne_zero)
  · exact fun hzero => ⟨x, hx, rfl, hzero⟩

theorem zeroLocus_smul (a : K) (ha : a ≠ 0) (H : HomogeneousQuadric K ι) :
    zeroLocus (a • H) = zeroLocus H := by
  ext p
  induction p using Projectivization.ind with
  | h x hx => simp [smul_homogeneousEval, ha]

@[simp]
theorem projectiveLocus_mk (H : HomogeneousQuadric K ι) (hH : H ≠ 0) :
    projectiveLocus (Projectivization.mk K H hH) = zeroLocus H := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K H hH
  change (a : K) • H = (Projectivization.mk K H hH).rep at ha
  change zeroLocus (Projectivization.mk K H hH).rep = zeroLocus H
  rw [← ha, zeroLocus_smul _ a.ne_zero]

/-- The tangent subspace is independent of the representative of the point. -/
theorem tangentSpace_smul_point (H : HomogeneousQuadric K ι) (x : ι → K)
    (a : K) (ha : a ≠ 0) : tangentSpace H (a • x) = tangentSpace H x := by
  ext y
  change y ∈ (linearTerm H (a • x)).ker ↔ y ∈ (linearTerm H x).ker
  simp only [LinearMap.mem_ker, linearTerm_apply, QuadricsSpec.pairing, smul_dotProduct,
    smul_eq_mul]
  rw [mul_left_comm (2 : K) a]
  simp [ha]

/-- The tangent subspace is independent of the representative of the equation. -/
theorem tangentSpace_smul_form (H : HomogeneousQuadric K ι) (x : ι → K)
    (a : K) (ha : a ≠ 0) : tangentSpace (a • H) x = tangentSpace H x := by
  ext y
  change y ∈ (linearTerm (a • H) x).ker ↔ y ∈ (linearTerm H x).ker
  simp only [LinearMap.mem_ker, linearTerm_apply, QuadricsSpec.pairing, Submodule.coe_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [mul_left_comm (2 : K) a]
  simp [ha]

end Homogeneous

end JointGeometry.Quadrics
