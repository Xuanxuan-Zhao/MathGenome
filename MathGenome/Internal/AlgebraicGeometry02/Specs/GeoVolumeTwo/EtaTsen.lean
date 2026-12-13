import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe u v w

def Specs.GeoVolumeTwo.etaTsen : Prop :=
  ∀ (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] [IsAlgClosed k],
    Algebra.trdeg k F = 1 →
    ∀ (ι : Type w) [Fintype ι] (d : ℕ), 0 < d → d < Fintype.card ι →
      ∀ P : MvPolynomial ι F, P.IsHomogeneous d →
        ∃ x : ι → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0
