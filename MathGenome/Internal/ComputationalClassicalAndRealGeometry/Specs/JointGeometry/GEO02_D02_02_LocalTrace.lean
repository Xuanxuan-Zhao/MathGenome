import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Trace.Defs

universe u v

namespace JointGeometry.Specs.LocalTrace

/-- The CRT projections are the quotient maps at all maximal ideals.
The statement includes the zero algebra, for which the product is empty. -/
def crtDecompositionType : Prop :=
  ∀ (k : Type u) (T : Type v) [Field k] [CommRing T] [Algebra k T] [Module.Finite k T],
    Finite (MaximalSpectrum T) ∧
      ∃ N : ℕ, 0 < N ∧ nilradical T ^ N = ⊥ ∧
        (∀ m : MaximalSpectrum T,
          IsLocalRing (T ⧸ m.asIdeal ^ N) ∧ Module.Finite k (T ⧸ m.asIdeal ^ N)) ∧
        ∃ e : T ≃ₐ[k] ((m : MaximalSpectrum T) → T ⧸ m.asIdeal ^ N),
          ∀ (x : T) (m : MaximalSpectrum T), e x m = Ideal.Quotient.mk (m.asIdeal ^ N) x

/-- The trace on a local CRT factor is its dimension times its residue,
where the canonical residue quotient is identified with the base field. -/
def residueTraceType : Prop :=
  ∀ (k : Type u) (T : Type v) [Field k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] [Module.Finite k T]
    (m : MaximalSpectrum T) (N : ℕ) (hN : 0 < N),
    ∃ e : (T ⧸ m.asIdeal) ≃ₐ[k] k,
      ∀ x : T ⧸ m.asIdeal ^ N,
        let r := e (Ideal.Quotient.factorₐ k (Ideal.pow_le_self hN.ne') x)
        IsNilpotent (x - algebraMap k (T ⧸ m.asIdeal ^ N) r) ∧
          Algebra.trace k (T ⧸ m.asIdeal ^ N) x =
            (Module.finrank k (T ⧸ m.asIdeal ^ N) : k) * r

/-- Over an algebraically closed field of characteristic zero, the kernel
in the first variable of the multiplication trace pairing is the nilradical. -/
def traceFormKernelType : Prop :=
  ∀ (k : Type u) (T : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing T] [Algebra k T] [Module.Finite k T],
    LinearMap.ker (Algebra.traceForm k T) = (nilradical T).restrictScalars k

end JointGeometry.Specs.LocalTrace
