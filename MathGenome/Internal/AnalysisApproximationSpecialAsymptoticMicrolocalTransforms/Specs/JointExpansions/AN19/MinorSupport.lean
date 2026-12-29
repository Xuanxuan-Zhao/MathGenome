import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AnalyticData
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiberFactors
import Mathlib.RingTheory.Support
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section
open FourVolumes.AN05 Matrix
open scoped TensorProduct
namespace JointExpansions.AN19.MinorSpec

abbrev Coker {R : Type*} [CommRing R] {s r : ℕ} (A : Matrix (Fin s) (Fin r) R) :=
  (Fin s → R) ⧸ LinearMap.range A.mulVecLin

def fullMinor {s r : ℕ} (A : Matrix (Fin s) (Fin r) ℂ) : Prop :=
  ∃ j : Fin s ↪ Fin r, (A.submatrix id j).det ≠ 0

attribute [local instance] RingHom.ker_isPrime

def commonDenominator : Prop :=
  ∀ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (e : R →+* ℂ), Subsingleton (LocalizedModule (RingHom.ker e).primeCompl M) ↔
      ∃ a ∈ Module.annihilator R M, e a ≠ 0

/-- Center the base chart at the point under consideration. -/
def pullBase (n : ℕ) : (k : ℕ) → Rn n →+* Rn (n+k)
  | 0 => RingHom.id _
  | k+1 => (adjoinLast (n+k)).comp (pullBase n k)

abbrev Symbols (n : ℕ) := MvPolynomial (Fin n) (Rn n)

def atCovector {n : ℕ} (z : Cn n) : Symbols n →+* ℂ :=
  MvPolynomial.eval₂Hom (germValue 0) z

/-- In fiber coordinates centered at z the original variable is z_j + w_j. -/
def extend {n : ℕ} (z : Cn n) : Symbols n →+* Rn (n+n) :=
  MvPolynomial.eval₂Hom (pullBase n n) fun j =>
    FiberFactors.constantGerm (n+n) (z j) + coordinateGerm (Fin.natAdd n j)

def minorSupport : Prop :=
  ∀ {n s r : ℕ} (A : Matrix (Fin s) (Fin r) (Symbols n)) (z : Cn n),
    letI := (extend z).toAlgebra
    let e := atCovector z
    let D := fullMinor (A.map e)
    (Subsingleton (LocalizedModule (RingHom.ker e).primeCompl (Coker A)) ↔ D) ∧
    (Subsingleton (Coker (A.map (extend z))) ↔ D) ∧
    (Subsingleton (Rn (n+n) ⊗[Symbols n] Coker A) ↔ D) ∧
    (Nontrivial (Rn (n+n) ⊗[Symbols n] Coker A) ↔
      ∀ a ∈ Module.annihilator (Symbols n) (Coker A), e a = 0)

def boundary : Prop :=
  (∀ r (A : Matrix (Fin 0) (Fin r) ℂ), fullMinor A ∧
    ∀ j : Fin 0 ↪ Fin r, (A.submatrix id j).det = 1) ∧
  (∀ s r, r < s → ∀ A : Matrix (Fin s) (Fin r) ℂ, ¬fullMinor A ∧ Nontrivial (Coker A))

end JointExpansions.AN19.MinorSpec
