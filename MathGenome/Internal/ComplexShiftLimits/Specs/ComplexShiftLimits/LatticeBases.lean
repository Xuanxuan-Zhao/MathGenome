import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Lattice
import Mathlib.LinearAlgebra.FreeModule.PID

namespace ComplexShiftLimits.LatticeBasesSpec

open LatticeSpec
open Module

/-- Each integer sublattice has a finite ordered basis, including the empty one. -/
def finiteLatticeBasisStatement : Prop :=
  ∀ {s : ℕ} (L : Submodule ℤ (ExponentVector s)),
    ∃ m : ℕ, Nonempty (Basis (Fin m) ℤ L)

/-- Diagonal form of the inclusion relative to an arbitrary input basis.
The subgroup coordinates change by an integer linear automorphism and the
ambient coordinates are taken in the ordered basis `c`. -/
def latticeDiagonalReductionStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    ∃ (hms : m ≤ s) (c : Basis (Fin s) ℤ (ExponentVector s))
      (A : ExponentVector m ≃ₗ[ℤ] ExponentVector m) (d : Fin m → ℤ),
      (∀ i, 0 < d i) ∧
      ∀ u, latticeRowMap b u = ∑ i, (d i * A u i) • c (Fin.castLE hms i)

/-- In any positive diagonal form of a pure inclusion, each pivot is one. -/
def pureLatticeDiagonalStatement : Prop :=
  ∀ {s m n : ℕ} {K L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ K) (c : Basis (Fin n) ℤ L)
    (e : Fin m ↪ Fin n) (d : Fin m → ℤ),
    IsPureIn K L → (∀ i, 0 < d i) →
    (∀ i, (b i : ExponentVector s) = d i • (c (e i) : ExponentVector s)) →
    ∀ i, d i = 1

/-- Any prescribed ordered basis of a pure sublattice extends as an initial
segment of an ordered basis of the containing lattice. -/
def extendPureLatticeBasisStatement : Prop :=
  ∀ {s m : ℕ} {K L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ K),
    IsPureIn K L →
    ∃ (n : ℕ) (hmn : m ≤ n) (c : Basis (Fin n) ℤ L),
      ∀ i, (c (Fin.castLE hmn i) : ExponentVector s) = b i

/-- Each stage of a finite increasing pure chain is spanned by an initial
segment of a single ordered basis of the ambient lattice. -/
def adaptedLatticeBasisStatement : Prop :=
  ∀ {s k : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (K : Fin k → Submodule ℤ (ExponentVector s)),
    Monotone K → (∀ j, IsPureIn (K j) L) →
    ∃ (n : ℕ) (c : Basis (Fin n) ℤ L), ∀ j, ∃ (m : ℕ) (hmn : m ≤ n),
      K j = Submodule.span ℤ
        (Set.range fun i : Fin m => (c (Fin.castLE hmn i) : ExponentVector s))

end ComplexShiftLimits.LatticeBasesSpec
