import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA02
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory GeoVolumeTwo.ETA02 GeoVolumeTwo.Etale GeoVolumeTwo.EtaGalSheaf
universe u v

/-- Positive small étale cohomology of the multiplicative group in transcendence degree one. -/
def Specs.GeoVolumeTwo.etaA01 : Prop :=
  ∀ (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] [IsAlgClosed k],
    Algebra.trdeg k F = 1 →
    ∀ (d : rootsDescent.{v}) [EnoughInjectives (C F)] (q : ℕ), 0 < q →
      Subsingleton (((ΓK F).rightDerived q).obj (Gm d (base F)))
