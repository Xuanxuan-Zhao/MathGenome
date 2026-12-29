import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Signature

noncomputable section
namespace FourVolumes.EQ01.Inertia.Spec
open QuadraticMap QuadraticForm P201Specs.QuadraticClassification
open P201Specs.Operators FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Symbols.Spec

/-- Equivalent means an invertible linear substitution on real covectors
preserving the quadratic values, i.e. congruence for symmetric forms. -/
def classification : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → B.IsSymm →
    (Equivalent (matrixForm A) (matrixForm B) ↔
      sigPos (matrixForm A) = sigPos (matrixForm B) ∧
      sigNeg (matrixForm A) = sigNeg (matrixForm B) ∧
      Module.finrank ℝ (matrixForm A).radical = Module.finrank ℝ (matrixForm B).radical)

/-- Any prescribed signature condition in the nondegenerate case. -/
def signedModel {n : ℕ} (Q : QuadraticForm ℝ (Space n)) (C : ℕ → ℕ → Prop) : Prop :=
  ∃ w : Fin n → ℝ, (∀ i, w i = -1 ∨ w i = 1) ∧
    C {i | 0 < w i}.ncard {i | w i < 0}.ncard ∧ Equivalent Q (weightedSumSquares ℝ w)

def signatures : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    let Q := matrixForm A
    let p := sigPos Q
    let m := sigNeg Q
    let z := Module.finrank ℝ Q.radical
    p + m + z = n ∧
    (signedModel Q (fun r s => (r = 1 ∧ 1 ≤ s) ∨ (s = 1 ∧ 1 ≤ r)) ↔
      z = 0 ∧ ((p = 1 ∧ 1 ≤ m) ∨ (m = 1 ∧ 1 ≤ p))) ∧
    (signedModel Q (fun r s => 2 ≤ r ∧ 2 ≤ s) ↔ z = 0 ∧ 2 ≤ p ∧ 2 ≤ m)

def ellipticity : Prop := ellipticIffDefiniteStatement

/-- Specialize the shared operator test whenever its principal part is −q. -/
def operatorTest : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ∀ (D : Coefficients ℝ n 1 1 2) (x : Space n),
    (∀ ξ, principalSymbol D x ξ 0 0 = -(quadraticPrincipal A ξ : ℂ)) →
    (EllipticAt D x ↔ (matrixForm A).PosDef ∨ (-(matrixForm A)).PosDef)

abbrev V := Fin 2 → ℝ
def model (q f : V → ℝ) : Prop :=
  ∃ (k : ℝ) (_ : k ≠ 0) (L : V ≃ₗ[ℝ] V), ∀ x, q x = k * f (L x)

def planar : Prop :=
  ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    let q : V → ℝ := fun x => a*x 0^2 + 2*b*x 0*x 1 + c*x 1^2
    let d := b^2 - a*c
    (d < 0 → ((∀ x, x ≠ 0 → 0 < q x) ∨ (∀ x, x ≠ 0 → q x < 0)) ∧
      model q (fun y => y 0^2 + y 1^2)) ∧
    (0 < d → (∃ x y, 0 < q x ∧ q y < 0) ∧ model q (fun y => y 0*y 1)) ∧
    (d = 0 → (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 ∧
      model q (fun y => y 0^2))

end FourVolumes.EQ01.Inertia.Spec
