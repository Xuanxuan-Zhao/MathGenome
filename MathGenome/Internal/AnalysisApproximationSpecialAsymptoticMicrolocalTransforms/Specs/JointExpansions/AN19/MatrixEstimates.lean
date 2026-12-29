import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_02
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
open scoped ContDiff Matrix.Norms.L2Operator
namespace JointExpansions.AN19.MatrixEstimates
open Bookkeeping
abbrev Sq (q : ℕ) := Matrix (Fin q) (Fin q) ℂ
abbrev Vec (q : ℕ) := EuclideanSpace ℂ (Fin q)
variable {n q : ℕ}

def least (A : Sq q) : ℝ :=
  ⨅ v : {v : Vec q // ‖v‖ = 1}, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) A v.val‖

def elliptic (U : Set (E n)) (m : ℝ) (a : Mat n q q) (z : E n × E n) : Prop :=
  ∃ V : Set (E n × E n), IsOpen V ∧ z ∈ V ∧
    (∀ w ∈ V, w.1 ∈ U ∧ w.2 ≠ 0 ∧ ∀ r : ℝ, 0 < r → (w.1,r • w.2) ∈ V) ∧
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ w ∈ V, R ≤ ‖w.2‖ → c * rho w.2 ^ m ≤ least (a w)

namespace Expected
def stability : Prop := ∀ {q : ℕ} [NeZero q] (A B : Sq q),
  |least A - least B| ≤ ‖A - B‖

def inverseCriterion : Prop := ∀ {q : ℕ} [NeZero q] (A : Sq q) (c : ℝ), 0 < c →
  (c ≤ least A ↔ IsUnit A ∧ ‖Ring.inverse A‖ ≤ c⁻¹)

def inverseEstimates : Prop :=
  ∀ {n q : ℕ} [NeZero q] {U : Set (E n)} {m : ℝ} {a : Mat n q q},
    EntrywiseSym (IsSymbol U m) a →
    ∀ K ⊆ U, IsCompact K → ∀ c : ℝ, 0 < c → ∀ α β : MI n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ ξ, c * rho ξ ^ m ≤ least (a (x,ξ)) →
        IsUnit (a (x,ξ)) ∧ ∀ i j, ContDiffAt ℝ ∞ (fun w => Ring.inverse (a w) i j) (x,ξ) ∧
          ‖mixed α β (fun w => Ring.inverse (a w) i j) (x,ξ)‖ ≤ C * rho ξ ^ (-m - degree β)

def principalCriterion : Prop :=
  ∀ {n q : ℕ} [NeZero q] {U : Set (E n)} {m : ℝ} {a p : Mat n q q},
    (∀ i j, PrincipalHomogeneous U m (fun w => a w i j) (fun w => p w i j)) →
    ∀ z : E n × E n, z.1 ∈ U → z.2 ≠ 0 → (elliptic U m a z ↔ IsUnit (p z))
end Expected
end JointExpansions.AN19.MatrixEstimates
