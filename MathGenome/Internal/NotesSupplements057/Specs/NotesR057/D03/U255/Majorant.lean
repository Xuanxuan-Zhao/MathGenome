import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch13.Composition

/-! R057-D03-255. Normalization and geometric coefficients of the reciprocal. -/
noncomputable section
open SingleVariableAnalysis.Composition
namespace NotesR057.D03.U255

variable {K : Type*} [RCLike K]

def b (a : ℕ → K) (j : ℕ) : K := -(a 0)⁻¹ * a j

def V (a : ℕ → K) (r : ℝ) : ℝ := majorant (b a) r

def q (a : ℕ → K) (k : ℕ) : K :=
  (a 0)⁻¹ * coefficient (fun _ => (1 : K)) (b a) k

def expected_V_eq : Prop :=
  ∀ {K : Type*} [RCLike K] (a : ℕ → K) (r : ℝ),
    V a r = ∑' j : ℕ, (‖a (j+1)‖ / ‖a 0‖) * r^(j+1)

def expected_q_bound : Prop :=
  ∀ {K : Type*} [RCLike K] (a : ℕ → K), a 0 ≠ 0 → ∀ (r : ℝ), 0 < r →
    Summable (fun j => ‖a j‖ * r^j) → V a r < 1 →
    Summable (fun k => ‖q a k‖ * r^k) ∧
    (∑' k, ‖q a k‖ * r^k) ≤ 1 / (‖a 0‖ * (1 - V a r))

end NotesR057.D03.U255
