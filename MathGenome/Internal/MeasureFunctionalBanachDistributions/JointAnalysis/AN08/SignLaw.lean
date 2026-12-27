import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignLaw

noncomputable section
open scoped BigOperators
namespace JointAnalysis.AN08.SignLaw
universe u

def sign {N : ℕ} (i : Fin N) (ω : Fin N → Bool) : ℝ :=
  if ω i then 1 else -1

def expectation {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ := 𝔼 ω, f ω

open Classical in
def probability {N : ℕ} (A : Set (Fin N → Bool)) : ℝ :=
  expectation fun ω => if ω ∈ A then 1 else 0

def signSum {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (x : Fin N → E) (ω : Fin N → Bool) : E :=
  ∑ i, sign i ω • x i

/-- Used for positive p. The formula is total with Lean's real power conventions. -/
def moment {E : Type u} [NormedAddCommGroup E] {N : ℕ}
    (p : ℝ) (Z : (Fin N → Bool) → E) : ℝ :=
  (expectation fun ω => ‖Z ω‖ ^ p) ^ (1 / p)

variable {N : ℕ}

theorem expectation_eq (f : (Fin N → Bool) → ℝ) :
    expectation f = (∑ ω, f ω) / 2 ^ N := by
  simp [expectation, Fintype.expect_eq_sum_div_card]

theorem independent (f : Fin N → ℝ → ℝ) :
    (expectation fun ω => ∏ i, f i (sign i ω)) =
      ∏ i, (f i 1 + f i (-1)) / 2 := by
  rw [expectation_eq, Finset.prod_div_distrib]
  have h := Fintype.prod_sum (κ := fun _ : Fin N => Bool)
    (fun i b => f i (if b then 1 else -1))
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  rw [h]
  simp [sign]

theorem expectation_sign (i : Fin N) (g : ℝ → ℝ) :
    (expectation fun ω => g (sign i ω)) = (g 1 + g (-1)) / 2 := by
  have h := independent (fun j t => if j = i then g t else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    norm_num [hj]
  · simp

theorem fair (i : Fin N) :
    probability {ω | sign i ω = 1} = 1 / 2 ∧
    probability {ω | sign i ω = -1} = 1 / 2 := by
  classical
  have h : (-1 : ℝ) ≠ 1 := by norm_num
  constructor
  · simpa [probability, h, Ne.symm h] using expectation_sign i (fun t => if t = 1 then 1 else 0)
  · simpa [probability, h, Ne.symm h] using expectation_sign i (fun t => if t = -1 then 1 else 0)

theorem expectation_empty (f : (Fin 0 → Bool) → ℝ) :
    expectation f = f Fin.elim0 := by
  rw [expectation_eq]
  simp
  exact congrArg f (Subsingleton.elim _ _)

theorem signSum_empty {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin 0 → E) (ω : Fin 0 → Bool) : signSum x ω = 0 := by
  simp [signSum]

end JointAnalysis.AN08.SignLaw
