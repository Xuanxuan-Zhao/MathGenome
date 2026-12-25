import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SignMatrix
import Mathlib.Algebra.BigOperators.Fin

namespace Specs.JointGeometry.GEO13_RootCounts

open Polynomial
open Specs.JointGeometry.GEO13_SignTests
open JointGeometry.SignMatrix.Specs (SignVector ExponentVector recover)

universe u

/-- Codes for the signs `-1, 0, 1`, using the shared sign matrix convention. -/
def signCode : SignType → Fin 3
  | .neg => 0
  | .zero => 1
  | .pos => 2

def jointSign {R : Type u} [Field R] [LinearOrder R] {s : ℕ}
    (p : Fin s → R[X]) (a : R) : SignVector s :=
  fun j => signCode (SignType.sign ((p j).eval a))

/-- Count distinct roots with the prescribed joint sign. -/
noncomputable def rootSignCount {R : Type u} [Field R] [LinearOrder R] {s : ℕ}
    (S : R[X]) (p : Fin s → R[X]) (σ : SignVector s) : ℕ := by
  classical
  exact (S.roots.toFinset.filter fun a => jointSign p a = σ).card

/-- For exponent zero the corresponding factor is one, including at zero values. -/
noncomputable def rootWeight {R : Type u} [Field R] {s : ℕ}
    (p : Fin s → R[X]) (e : ExponentVector s) : R[X] :=
  ∏ j, p j ^ (e j : ℕ)

/-- The integer queries are signatures of the forms weighted by the exponent products. -/
noncomputable def rootTraceQueries {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : ℕ} (S : R[X]) (p : Fin s → R[X])
    (hS : S.Monic) (e : ExponentVector s) : ℤ :=
  letI : FiniteDimensional R (AdjoinRoot S) := hS.finite_adjoinRoot
  signature (weightedTraceForm S (rootWeight p e))
    (by
      constructor
      intro a b
      change Algebra.trace R (AdjoinRoot S) (AdjoinRoot.mk S (rootWeight p e) * (a * b)) =
        Algebra.trace R (AdjoinRoot S) (AdjoinRoot.mk S (rootWeight p e) * (b * a))
      rw [mul_comm a b])

/-- Inverting the power sums of the root signs recovers all counts exactly. -/
def traceRecoveryStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {s : ℕ} (S : R[X]) (p : Fin s → R[X]) (hS : S.Monic),
    Squarefree S → 0 < S.natDegree → ∀ σ : SignVector s,
      recover (rootTraceQueries S p hS) σ = (rootSignCount S p σ : ℚ)

/-- The leading coefficient of the monic polynomial is fixed. Each other
polynomial has a coefficient block through its prescribed degree bound. -/
def coefficientCount {s : ℕ} (n : ℕ) (bounds : Fin s → ℕ) : ℕ :=
  n + ∑ j, (bounds j + 1)

def coefficientIndex {s : ℕ} (n : ℕ) (bounds : Fin s → ℕ) :
    Fin n ⊕ (Σ j : Fin s, Fin (bounds j + 1)) ≃ Fin (coefficientCount n bounds) :=
  ((Equiv.refl _).sumCongr finSigmaFinEquiv).trans finSumFinEquiv

def rootCountCoefficients {R : Type u} [Field R] {s : ℕ}
    (n : ℕ) (bounds : Fin s → ℕ) (S : R[X]) (p : Fin s → R[X]) :
    Fin (coefficientCount n bounds) → R :=
  (Sum.elim (fun i : Fin n => S.coeff i)
    (fun jk : Σ j : Fin s, Fin (bounds j + 1) => (p jk.1).coeff jk.2)) ∘
      (coefficientIndex n bounds).symm

/-- One finite coefficient sign tree gives every root count, over every real
closed field, at the fixed positive degree and prescribed list of bounds. -/
def rootCountTreeStatement : Prop :=
  ∀ {s : ℕ} (n : ℕ) (bounds : Fin s → ℕ), 0 < n →
    ∃ tree : SignTestTree (coefficientCount n bounds) (SignVector s → ℕ),
      ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (S : R[X]) (p : Fin s → R[X]), S.Monic → Squarefree S → S.natDegree = n →
        (∀ j, (p j).natDegree ≤ bounds j) →
        tree.eval (rootCountCoefficients n bounds S p) = rootSignCount S p

end Specs.JointGeometry.GEO13_RootCounts
