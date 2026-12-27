import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

noncomputable section
open scoped BigOperators
namespace Specs.JointAnalysis.AN08.SignLaw
universe u

def signType := ∀ {N : ℕ}, Fin N → (Fin N → Bool) → ℝ
def sign {N : ℕ} (i : Fin N) (ω : Fin N → Bool) : ℝ :=
  if ω i then 1 else -1

def expectationType := ∀ {N : ℕ}, ((Fin N → Bool) → ℝ) → ℝ
def expectation {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ := 𝔼 ω, f ω

def probabilityType := ∀ {N : ℕ}, Set (Fin N → Bool) → ℝ
open Classical in
def probability {N : ℕ} (A : Set (Fin N → Bool)) : ℝ :=
  expectation fun ω => if ω ∈ A then 1 else 0

def signSumType := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : ℕ}, (Fin N → E) → (Fin N → Bool) → E
def signSum {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (x : Fin N → E) (ω : Fin N → Bool) : E :=
  ∑ i, sign i ω • x i

def momentType := ∀ {E : Type u} [NormedAddCommGroup E] {N : ℕ},
  ℝ → ((Fin N → Bool) → E) → ℝ
/-- Used for positive p. The formula is total with Lean's real power conventions. -/
def moment {E : Type u} [NormedAddCommGroup E] {N : ℕ}
    (p : ℝ) (Z : (Fin N → Bool) → E) : ℝ :=
  (expectation fun ω => ‖Z ω‖ ^ p) ^ (1 / p)

/-- Product law tested against arbitrary functions on each coordinate. -/
def independentType : Prop := ∀ {N : ℕ} (f : Fin N → ℝ → ℝ),
  (expectation fun ω => ∏ i, f i (sign i ω)) =
    ∏ i, (f i 1 + f i (-1)) / 2

def fairType : Prop := ∀ {N : ℕ} (i : Fin N),
  probability {ω | sign i ω = 1} = 1 / 2 ∧
  probability {ω | sign i ω = -1} = 1 / 2

end Specs.JointAnalysis.AN08.SignLaw
