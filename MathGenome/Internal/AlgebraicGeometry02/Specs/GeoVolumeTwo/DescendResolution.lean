import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PointSteps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Regrings
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceModels
import Mathlib.RingTheory.AdicCompletion.LocalRing

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (IsRegularScheme)

universe u
namespace Specs.GeoVolumeTwo.DescendResolution

/-- Descent at a closed point, allowing any essentially finite type local
domain of dimension at most two over the field. -/
def descend : Prop :=
  ∀ (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Algebra k A] [Algebra.EssFiniteType k A], ringKrullDim A ≤ 2 →
    let B := AdicCompletion (maximalIdeal A) A
    ∀ [IsDomain B] [IsIntegrallyClosed B]
      (T : Scheme.{u}) (t : T ⟶ Spec (.of B)) (n : ℕ),
      PointSequence (Spec (.of B)) {closedPoint B} true T t n →
      IsRegularScheme T →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of A)) (j : T ⟶ Y),
        PointSequence (Spec (.of A)) {closedPoint A} true Y f n ∧
        IsPullback j t f (Spec.map (CommRingCat.ofHom (algebraMap A B))) ∧
        IsRegularScheme Y

end Specs.GeoVolumeTwo.DescendResolution
