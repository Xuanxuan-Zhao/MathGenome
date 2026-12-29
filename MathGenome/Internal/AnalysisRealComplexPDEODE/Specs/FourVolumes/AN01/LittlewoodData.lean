import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
namespace Specs.FourVolumes.AN01.Littlewood

def bType := ℝ
def b : ℝ := Real.exp (-1)

def HType := ℝ → ℝ
def H (x : ℝ) : ℝ := if b ≤ x ∧ x ≤ 1 then 1 else 0

def tType := ℕ → {N : ℕ // 0 < N} → ℝ
def t (n : ℕ) (N : {N : ℕ // 0 < N}) : ℝ :=
  Real.exp (-(n : ℝ) / (N.val : ℝ))

/-- Index k represents the positive integer k + 1. -/
def errorTerm (P : Polynomial ℝ) (N : {N : ℕ // 0 < N}) (k : ℕ) : ℝ :=
  |P.eval (t (k + 1) N) - H (t (k + 1) N)| / ((k + 1 : ℕ) : ℝ)

def weightedTerm (a : ℕ → ℝ) (P : Polynomial ℝ) (N : {N : ℕ // 0 < N}) (n : ℕ) : ℝ :=
  a n * P.eval (t n N)

def EType := (P : Polynomial ℝ) → (N : {N : ℕ // 0 < N}) →
  Summable (errorTerm P N) → ℝ
def E (P : Polynomial ℝ) (N : {N : ℕ // 0 < N}) (_h : Summable (errorTerm P N)) : ℝ :=
  ∑' k, errorTerm P N k

def QType := (a : ℕ → ℝ) → (P : Polynomial ℝ) → (N : {N : ℕ // 0 < N}) →
  Summable (weightedTerm a P N) → ℝ
def Q (a : ℕ → ℝ) (P : Polynomial ℝ) (N : {N : ℕ // 0 < N})
    (_h : Summable (weightedTerm a P N)) : ℝ :=
  ∑' n, weightedTerm a P N n

def H_b : Prop := H b = 1
def H_t : Prop := ∀ (n : ℕ) (N : {N : ℕ // 0 < N}),
  H (t n N) = if n ≤ N.val then 1 else 0
def H_t_eq_one_iff : Prop := ∀ (n : ℕ) (N : {N : ℕ // 0 < N}),
  H (t n N) = 1 ↔ n ≤ N.val

end Specs.FourVolumes.AN01.Littlewood
