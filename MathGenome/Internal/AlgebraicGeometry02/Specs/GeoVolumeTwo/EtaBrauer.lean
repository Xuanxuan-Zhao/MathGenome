import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe u v w

def Specs.GeoVolumeTwo.etaBrauer : Prop :=
  ∀ (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] [IsAlgClosed k],
    Algebra.trdeg k F = 1 → Subsingleton (BrauerGroup.{v,w} F)
