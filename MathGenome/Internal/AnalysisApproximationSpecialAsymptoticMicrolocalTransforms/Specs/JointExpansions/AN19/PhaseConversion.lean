import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_03
import Mathlib.LinearAlgebra.QuadraticForm.Signature

noncomputable section
open scoped Real ContDiff
namespace JointExpansions.AN19.Conversion

abbrev Space (m k N : ℕ) := (E m × E k) × E N
abbrev Idx (k N : ℕ) := Fin k ⊕ Fin N
variable {m k N : ℕ}

def axis : Idx k N → Space m k N
  | .inl i => ((0, EuclideanSpace.single i 1), 0)
  | .inr j => (0, EuclideanSpace.single j 1)

def H (φ : Space m k N → ℝ) (q : Space m k N) : Matrix (Idx k N) (Idx k N) ℝ :=
  fun i j => AN15.hess φ q (axis j) (axis i)

/-- Components ξ_J and defining variables φ_θ. -/
def partialsJ (φ : Space m k N → ℝ) (i : Idx k N) (q : Space m k N) :=
  fderiv ℝ φ q (axis i)

/-- Full coordinate Jacobian of (z_I, ξ_J, φ_θ). -/
def jac (φ : Space m k N → ℝ) (q : Space m k N) :=
  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0
    (fun i j => fderiv ℝ (partialsJ φ i) q ((EuclideanSpace.single j 1,0),0))
    (fun i j => fderiv ℝ (partialsJ φ i) q (axis (m := m) (k := k) (N := N) j))

def density (φ : Space m k N → ℝ) (q : Space m k N) := |(jac φ q).det|⁻¹

def sig (A : Matrix (Idx k N) (Idx k N) ℝ) :=
  AN15.hessianSignature (Matrix.reindex finSumFinEquiv finSumFinEquiv A)

def transition (φ : Space m k N → ℝ) (q : Space m k N) (a : ℂ) :=
  a * Complex.exp (Complex.I * π * ↑(sig (H φ q)) / 4) * ↑(Real.sqrt (density φ q))

def Expected.conversion : Prop :=
  ∀ {m k N : ℕ} {Ω : Set (Space m k N)} {φ : Space m k N → ℝ},
    NondegeneratePhase Ω φ → ∀ q ∈ criticalSet Ω φ,
    (jac φ q).det = (H φ q).det ∧ density φ q = |(H φ q).det|⁻¹ ∧
    ∀ R : ℝ, 0 < R →
      let p := (q.1, R • q.2)
      (H φ p).det = R ^ ((k : ℝ) - N) * (H φ q).det ∧
      sig (H φ p) = sig (H φ q) ∧
      ((jac φ q).det ≠ 0 → 0 < Real.sqrt (density φ p) ∧
        ∀ a : ℂ, transition φ p a =
          ↑(R ^ (((N : ℝ) - k) / 2) : ℝ) *
          (a * Complex.exp (Complex.I * π * ↑(sig (H φ q)) / 4) /
            ↑(Real.sqrt |(H φ q).det|)))

def mixed (S : E m × E k → ℝ) (q : Space m k k) :=
  inner ℝ q.1.2 q.2 + S (q.1.1,q.2)

def Expected.mixedPhase : Prop :=
  ∀ {m k : ℕ} (S : E m × E k → ℝ) (q : Space m k k),
    ContDiffAt ℝ ∞ S (q.1.1,q.2) →
    |(H (mixed S) q).det| = 1 ∧ sig (H (mixed S) q) = 0 ∧
    ∀ a, transition (mixed S) q a = a
end JointExpansions.AN19.Conversion
