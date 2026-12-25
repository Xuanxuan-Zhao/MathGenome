import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08_Hermite
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08_HermiteUnique
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08_Smith
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08_SmithUnique

/-! Independent certificate and computational specifications for GEO02-C05-08. -/

namespace Specs.JointGeometry.CertifiedMatrixForms

open MatrixForms (rowHermiteForm rowLattice)
open SmithUnique (minorIdeal)

abbrev IntMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

/-- The Hermite certificate contains a proposed inverse of the left transformation. -/
def HermiteCertificate {m n : ℕ} (A : IntMatrix m n) (out : Hermite.Result m n) : Prop :=
  rowHermiteForm out.H ∧ out.H = out.U * A ∧ out.U * out.V = 1 ∧ out.V * out.U = 1

abbrev SmithAlgorithm := {m n : ℕ} → IntMatrix m n → SmithReduction.Result m n

abbrev HermiteVerifier := {m n : ℕ} → IntMatrix m n → Hermite.Result m n → Bool
abbrev SmithVerifier := {m n : ℕ} → IntMatrix m n → SmithReduction.Result m n → Bool

def hermiteCertificateRowLattice : Prop :=
  ∀ {m n : ℕ} (A : IntMatrix m n) (out : Hermite.Result m n),
    HermiteCertificate A out → rowLattice out.H = rowLattice A

def smithCertificateMinorIdeals : Prop :=
  ∀ {m n : ℕ} (A : IntMatrix m n) (out : SmithReduction.Result m n),
    SmithReduction.Correct A out → ∀ k : ℕ, minorIdeal out.diagonal k = minorIdeal A k

/-- Total reductions and independent tests for arbitrary proposed certificates.
Each reduction passes its test and gives the same form matrix as any certificate
that passes for the same input, even when the transformations differ. -/
def certifiedReductions : Prop :=
  ∃ (hermite : Hermite.Algorithm) (smith : SmithAlgorithm)
    (checkHermite : HermiteVerifier) (checkSmith : SmithVerifier),
      (∀ {m n : ℕ} (A : IntMatrix m n) (out : Hermite.Result m n),
        checkHermite A out = true ↔ HermiteCertificate A out) ∧
      (∀ {m n : ℕ} (A : IntMatrix m n) (out : SmithReduction.Result m n),
        checkSmith A out = true ↔ SmithReduction.Correct A out) ∧
      (∀ {m n : ℕ} (A : IntMatrix m n),
        checkHermite A (hermite A) = true ∧
          ∀ out : Hermite.Result m n, checkHermite A out = true → out.H = (hermite A).H) ∧
      (∀ {m n : ℕ} (A : IntMatrix m n),
        checkSmith A (smith A) = true ∧
          ∀ out : SmithReduction.Result m n, checkSmith A out = true →
            out.diagonal = (smith A).diagonal)

end Specs.JointGeometry.CertifiedMatrixForms
