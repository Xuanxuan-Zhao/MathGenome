import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs
open Specs.GeoVolumeTwo.FiniteNorm (scalars)

universe u
namespace Specs.GeoVolumeTwo.ProjectiveFieldDescent

/-- Projectivity descends from either a finite extension or an algebraic closure. -/
def descent : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K],
    (FiniteDimensional k K ∨ IsAlgClosure k K) →
    ∀ {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p],
      letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (scalars k K))
      ∀ L : LineBundle (pullback p (scalars k K)), IsAmple L →
        _root_.GeoVolumeTwo.ClassicallyProjective p

end Specs.GeoVolumeTwo.ProjectiveFieldDescent
