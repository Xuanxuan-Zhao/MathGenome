import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CanonicalImprovement

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (IsRegularScheme)
open Specs.GeoVolumeTwo.CanonicalImprovement (singular)
universe u

namespace Specs.GeoVolumeTwo.SUR08

def resolution : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s],
    isNormal X → schemeDimension X = 2 →
      (singular X).Finite ∧ (∀ x ∈ singular X, IsClosed ({x} : Set X)) ∧
      ∃ (U : X.Opens), (U : Set X) = (singular X)ᶜ ∧
        ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (n : ℕ),
          PointSequence X (singular X) true Y f n ∧ IsModification f ∧
          IsRegularScheme Y ∧ IsIso (f ∣_ U) ∧ (singular X = ∅ → n = 0)

end Specs.GeoVolumeTwo.SUR08
