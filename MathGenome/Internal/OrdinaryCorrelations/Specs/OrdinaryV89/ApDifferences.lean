import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

open Function Finset Polynomial

namespace OrdinaryV89.ApDifferencesSpec

universe u

/-- The falling factorial polynomial divided by the factorial. -/
noncomputable def binomialPolynomial (K : Type*) [Field K] (j : ℕ) : K[X] :=
  C ((j.factorial : K)⁻¹) * descPochhammer K j

/-- The coordinate differences taken successively in the order of the coordinates. -/
def mixedDifference {K : Type*} [AddCommGroup K] :
    {r : ℕ} → (Fin r → ℕ) → ((Fin r → ℤ) → K) → (Fin r → ℤ) → K
  | 0, _, f, x => f x
  | r + 1, a, f, x =>
    mixedDifference (fun i : Fin r => a i.succ)
      (fun y => (fwdDiff (1 : ℤ))^[a 0] (fun t => f (Fin.cons t y)) (x 0))
      (fun i => x i.succ)

def binomialDifference : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (j : ℕ) (x : K),
    fwdDiff (1 : K) (binomialPolynomial K (j + 1)).eval x =
      (binomialPolynomial K j).eval x

def polynomialNewton : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (P : K[X]) (d : ℕ),
    P.natDegree ≤ d → ∀ x : K,
      P.eval x = ∑ j ∈ range (d + 1),
        (binomialPolynomial K j).eval x * (fwdDiff (1 : K))^[j] P.eval 0

def integerNewton : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (f : ℤ → K) (d : ℕ),
    (fwdDiff (1 : ℤ))^[d + 1] f = 0 → ∀ n : ℤ,
      f n = ∑ j ∈ range (d + 1),
        (binomialPolynomial K j).eval (n : K) * (fwdDiff (1 : ℤ))^[j] f 0

def integerUniqueness : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (f g : ℤ → G) (d : ℕ),
    (fwdDiff (1 : ℤ))^[d + 1] f = 0 →
    (fwdDiff (1 : ℤ))^[d + 1] g = 0 →
    (∀ m : ℕ, m ≤ d → f (m : ℤ) = g (m : ℤ)) → f = g

def coordinateNewton : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (r : ℕ)
    (f : (Fin r → ℤ) → K) (d : Fin r → ℕ),
    (∀ i, (fwdDiff (Pi.single i (1 : ℤ)))^[d i + 1] f = 0) →
    ∀ x : Fin r → ℤ,
      f x = ∑ a : (∀ i, Fin (d i + 1)),
        (∏ i, (binomialPolynomial K (a i).val).eval (x i : K)) *
          mixedDifference (fun i => (a i).val) f 0

end OrdinaryV89.ApDifferencesSpec
