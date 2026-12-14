import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Real.Sqrt

namespace LocalUniformity.NormFiberSpec

open Polynomial

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

/-- The extension-field points where both numerator and denominator are nonzero. -/
def regularPoints (A B : (ZMod p)[X]) : Finset (GaloisField p n) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact Finset.univ.filter fun x => aeval x A * aeval x B ≠ 0

/-- The fiber of the field norm of a rational function on its regular points. -/
def fiber (A B : (ZMod p)[X]) (b : ZMod p) : Finset (GaloisField p n) := by
  classical
  exact (regularPoints A B).filter fun x =>
    Algebra.norm (ZMod p) (aeval x A / aeval x B) = b

def regularPointsType : Type :=
  ∀ (p n : ℕ) [Fact p.Prime], (ZMod p)[X] → (ZMod p)[X] → Finset (GaloisField p n)

def fiberType : Type :=
  ∀ (p n : ℕ) [Fact p.Prime], (ZMod p)[X] → (ZMod p)[X] → ZMod p → Finset (GaloisField p n)

def regularPointsValue : regularPointsType := @regularPoints
def fiberValue : fiberType := @fiber

def fiberEstimateStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ), 0 < n → ∀ (A B : (ZMod p)[X]),
      A.natDegree + B.natDegree = D → IsCoprime A B →
      (∃ β : ZMod p, (A.rootMultiplicity β = 1 ∧ B.eval β ≠ 0) ∨
                     (B.rootMultiplicity β = 1 ∧ A.eval β ≠ 0)) →
      ∀ (b : ZMod p), b ≠ 0 →
        |((fiber (n := n) A B b).card : ℝ) - (p ^ n : ℕ) / ((p : ℝ) - 1)| ≤
          C * Real.sqrt (p ^ n : ℕ)

def frobeniusPeriodStatement : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ∀ (x : GaloisField p n) (k : ℕ),
    x ^ (p ^ k) = x ↔ (minpoly (ZMod p) x).natDegree ∣ k

def irreducibleRootCountStatement : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ∀ P : (ZMod p)[X], Irreducible P →
    (P.rootSet (GaloisField p n)).ncard = if P.natDegree ∣ n then P.natDegree else 0

def normPowerStatement : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ∀ x : GaloisField p n,
    algebraMap (ZMod p) (GaloisField p n) (Algebra.norm (ZMod p) x) =
      x ^ ((p ^ n - 1) / (p - 1))

open scoped BigOperators in
def normFrobeniusProductStatement : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ∀ x : GaloisField p n,
    algebraMap (ZMod p) (GaloisField p n) (Algebra.norm (ZMod p) x) =
      ∏ i ∈ Finset.range n, x ^ (p ^ i)

def normSubRootStatement : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ∀ (P : (ZMod p)[X]), P.Monic → Irreducible P →
    ∀ (x : GaloisField p n), aeval x P = 0 → ∀ a : ZMod p,
      Algebra.norm (ZMod p) (algebraMap (ZMod p) (GaloisField p n) a - x) =
        P.eval a ^ (n / P.natDegree)

end

end LocalUniformity.NormFiberSpec
