import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_08_Hermite
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_08_HermiteUnique
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_08_Smith
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_08_SmithUnique

/-! Executable certificate verification and canonicality for integer matrix reductions. -/

namespace JointGeometry.CertifiedMatrixForms

open MatrixForms
open Specs.JointGeometry.CertifiedMatrixForms (IntMatrix HermiteCertificate)

/-- Verify the shape, transformation identity, and both inverse identities. -/
def checkHermite {m n : ℕ} (A : IntMatrix m n)
    (out : Specs.JointGeometry.Hermite.Result m n) : Bool :=
  decide (IsRowHermiteForm out.H ∧ out.H = out.U * A ∧
    out.U * out.V = 1 ∧ out.V * out.U = 1)

/-- Verify the shape and transformation identity, and test both determinants for ±1. -/
def checkSmith {m n : ℕ} (A : IntMatrix m n)
    (out : Specs.JointGeometry.SmithReduction.Result m n) : Bool :=
  decide (IsSmithForm out.diagonal ∧ out.diagonal = out.left * A * out.right ∧
    IsUnimodular out.left ∧ IsUnimodular out.right)

@[simp] theorem checkHermite_eq_true {m n : ℕ} (A : IntMatrix m n)
    (out : Specs.JointGeometry.Hermite.Result m n) :
    checkHermite A out = true ↔ HermiteCertificate A out :=
  Iff.of_eq decide_eq_true_eq

@[simp] theorem checkSmith_eq_true {m n : ℕ} (A : IntMatrix m n)
    (out : Specs.JointGeometry.SmithReduction.Result m n) :
    checkSmith A out = true ↔ Specs.JointGeometry.SmithReduction.Correct A out :=
  Iff.of_eq decide_eq_true_eq

private theorem rowLattice_left_mul_le {m n : ℕ} (A : IntMatrix m n)
    (U : IntMatrix m m) : rowLattice (U * A) ≤ rowLattice A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨U i, ?_⟩
  funext j
  simp [Finset.sum_apply, Matrix.mul_apply]

theorem hermiteCertificate_rowLattice :
    Specs.JointGeometry.CertifiedMatrixForms.hermiteCertificateRowLattice := by
  intro m n A out h
  obtain ⟨_, hH, _, hVU⟩ := h
  apply le_antisymm
  · rw [hH]
    exact rowLattice_left_mul_le A out.U
  · have hA : out.V * out.H = A := by rw [hH, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
    rw [← hA]
    exact rowLattice_left_mul_le out.H out.V

theorem smithCertificate_minorIdeals :
    Specs.JointGeometry.CertifiedMatrixForms.smithCertificateMinorIdeals := by
  intro m n A out h k
  obtain ⟨_, hD, hP, hQ⟩ := h
  rw [hD]
  exact SmithUnique.minorIdeal_invariant A out.left out.right hP hQ k

theorem certifiedReductions : Specs.JointGeometry.CertifiedMatrixForms.certifiedReductions := by
  refine ⟨@Hermite.rowHermite, @SmithReduction.smithReduction, @checkHermite, @checkSmith,
    @checkHermite_eq_true, @checkSmith_eq_true, ?_, ?_⟩
  · intro m n A
    have h : HermiteCertificate A (Hermite.rowHermite A) := Hermite.rowHermite_correct A
    refine ⟨(checkHermite_eq_true _ _).mpr h, ?_⟩
    intro out hout
    have hout := (checkHermite_eq_true _ _).mp hout
    exact rowHermite_unique hout.1 h.1
      ((hermiteCertificate_rowLattice A out hout).trans
        (hermiteCertificate_rowLattice A _ h).symm)
  · intro m n A
    have h := SmithReduction.smithReduction_correct A
    refine ⟨(checkSmith_eq_true _ _).mpr h, ?_⟩
    intro out hout
    obtain ⟨hD, hD_eq, hP, hQ⟩ := (checkSmith_eq_true _ _).mp hout
    obtain ⟨hE, hE_eq, hP', hQ'⟩ := h
    exact SmithUnique.smith_unique A _ _ _ _ _ _ hP hP' hQ hQ' hD_eq hE_eq hD hE

end JointGeometry.CertifiedMatrixForms
