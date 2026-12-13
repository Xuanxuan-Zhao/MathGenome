import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGaloisUnits
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

open GaloisFormalization.GH.Model
universe u v w z

def Specs.GeoVolumeTwo.etaTorsionBound : Prop :=
  ∀ (k : Type u) (F : Type v) (E : Type w) [Field k] [Field F] [Field E]
    [Algebra k F] [IsAlgClosed k] [Algebra F E] [IsSepClosure F E],
    Algebra.trdeg k F = 1 →
    ∀ (M : Type z) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction Gal(E/F) M] [ContinuousSMul Gal(E/F) M],
      (∀ m : M, ∃ n : ℕ, 0 < n ∧ n • m = 0) →
      ∀ q : ℕ, 1 < q → Subsingleton (ContinuousH Gal(E/F) M q)
