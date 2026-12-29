import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Data for AN-15 Lemma 3.5. The expansion uses AN19.fourier on AN19.E.
Symmetry, invertibility and smooth compact support are hypotheses of the
expansion, so these formulas can be used without passing proofs as arguments. -/
noncomputable section
namespace JointExpansions.AN15
open JointExpansions.AN19

def Expected.hessianSignatureType :=
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℤ

/-- Real characteristic roots are counted with algebraic multiplicity.
For a real symmetric matrix all eigenvalues are real. -/
def hessianSignature {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : ℤ :=
  let r := H.charpoly.roots
  (r.countP (fun t => 0 < t) : ℤ) - (r.countP (fun t => t < 0) : ℤ)

def Expected.coordPartialType :=
  {d : ℕ} → Fin d → (E d → ℂ) → E d → ℂ

/-- Ordinary coordinate derivative, without the Fourier factor in AN19.D. -/
def coordPartial {d : ℕ} (k : Fin d) (b : E d → ℂ) (y : E d) : ℂ :=
  fderiv ℝ b y (EuclideanSpace.single k (1 : ℝ))

def Expected.quadraticOpType :=
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (E d → ℂ) → E d → ℂ

/-- Contract the second derivatives of the amplitude with the inverse Hessian. -/
def quadraticOp {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : E d → ℂ) (y : E d) : ℂ :=
  ∑ j, ∑ k, (H⁻¹ j k : ℂ) * coordPartial j (coordPartial k b) y

def Expected.quadraticOpIterateType :=
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℕ → (E d → ℂ) → E d → ℂ

/-- The zeroth iterate is the identity on amplitudes. -/
def quadraticOpIterate {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    (E d → ℂ) → E d → ℂ :=
  (quadraticOp H)^[n]

end JointExpansions.AN15
