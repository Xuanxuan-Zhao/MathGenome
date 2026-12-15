import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace Specs.OrdinaryV89.ApOde

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The real-time exponential of a real or complex matrix. -/
noncomputable def flow (M : Matrix ι ι 𝕜) (t : ℝ) : Matrix ι ι 𝕜 :=
  exp ((t : 𝕜) • M)

noncomputable def term (M : Matrix ι ι 𝕜) (t : ℝ) (k : ℕ) : Matrix ι ι 𝕜 :=
  ((k.factorial : 𝕜)⁻¹) • ((t : 𝕜) • M) ^ k

noncomputable def solution (M : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) (t : ℝ) :
    EuclideanSpace 𝕜 ι := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι) (flow M t) v

/-- The real derivative system for the matrix acting on Euclidean space. -/
def Solves (M : Matrix ι ι 𝕜) (u : ℝ → EuclideanSpace 𝕜 ι) : Prop :=
  ∀ t, HasDerivAt u (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι) M (u t)) t

def normalConvergence : Prop :=
  ∀ {𝕜 : Type*} {ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι],
  (∀ (M : Matrix ι ι 𝕜) (t : ℝ), HasSum (term M t) (flow M t)) ∧
  ∀ (T R : ℝ), 0 ≤ T → 0 ≤ R →
    ∃ b : ℕ → ℝ, Summable b ∧
      (∀ (k : ℕ) (p : ℝ × Matrix ι ι 𝕜), |p.1| ≤ T → ‖p.2‖ ≤ R →
        ‖term p.2 p.1 k‖ ≤ b k) ∧
      TendstoUniformlyOn
        (fun N (p : ℝ × Matrix ι ι 𝕜) => ∑ k ∈ Finset.range N, term p.2 p.1 k)
        (fun p => flow p.2 p.1) Filter.atTop {p | |p.1| ≤ T ∧ ‖p.2‖ ≤ R}

def continuousFlow : Prop :=
  ∀ {𝕜 : Type*} {ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι],
  Continuous (fun p : ℝ × Matrix ι ι 𝕜 => flow p.2 p.1)

def matrixIVP : Prop :=
  ∀ {𝕜 : Type*} {ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι],
  ∀ (M : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι),
    (∀ u : ℝ → EuclideanSpace 𝕜 ι, (Solves M u ∧ u 0 = v) ↔ u = solution M v) ∧
    ∀ t : ℝ, ‖solution M v t‖ ≤ Real.exp (|t| * ‖M‖) * ‖v‖

def continuousMatrixIVP : Prop :=
  ∀ {𝕜 : Type*} {ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι],
  Continuous (fun p : Matrix ι ι 𝕜 × EuclideanSpace 𝕜 ι × ℝ =>
    solution p.1 p.2.1 p.2.2)

/-- For order n+1, a j is the coefficient of derivative order j.
The first n rows shift the derivative vector, and the last row is -a. -/
def companion {n : ℕ} (a : Fin (n + 1) → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  fun i j => if i.val < n then (if j.val = i.val + 1 then 1 else 0) else -a j

noncomputable def jet (n : ℕ) (f : ℝ → 𝕜) (t : ℝ) : EuclideanSpace 𝕜 (Fin (n + 1)) :=
  WithLp.toLp 2 (fun j => iteratedDeriv j.val f t)

/-- The classical monic differential equation of order n+1. -/
def SolvesMonic {n : ℕ} (a : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) : Prop :=
  (∀ (j : ℕ), j < n → Differentiable ℝ (iteratedDeriv j f)) ∧
  ∀ t, HasDerivAt (iteratedDeriv n f) (-∑ j, a j * iteratedDeriv j.val f t) t

noncomputable def scalarSolution {n : ℕ} (a : Fin (n + 1) → 𝕜)
    (v : EuclideanSpace 𝕜 (Fin (n + 1))) (t : ℝ) : 𝕜 :=
  (solution (companion a) v t).ofLp 0

def companionSystem : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜],
  ∀ (n : ℕ) (a : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜),
    SolvesMonic a f ↔ Solves (companion a) (jet n f)

def scalarIVP : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜],
  ∀ (n : ℕ) (a : Fin (n + 1) → 𝕜) (v : EuclideanSpace 𝕜 (Fin (n + 1))),
    (∀ f : ℝ → 𝕜, (SolvesMonic a f ∧ jet n f 0 = v) ↔ f = scalarSolution a v) ∧
    jet n (scalarSolution a v) = solution (companion a) v

/-- Joint continuity of the derivative vector includes coefficient vectors
whose characteristic polynomial has repeated roots. -/
def continuousScalarIVP : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜],
  ∀ n : ℕ, Continuous (fun p : (Fin (n + 1) → 𝕜) × EuclideanSpace 𝕜 (Fin (n + 1)) × ℝ =>
    jet n (scalarSolution p.1 p.2.1) p.2.2)

end Specs.OrdinaryV89.ApOde
