import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory

namespace Specs.GeoVolumeTwo.ClosedPullbackKernel

/-- Extension of a closed immersion's defining ideal at a point of any base change. -/
def kernel : Prop :=
  ∀ {W V X Y : Scheme.{0}} {j : W ⟶ V} {p : W ⟶ X} {f : V ⟶ Y} {i : X ⟶ Y}
    [IsClosedImmersion i] (sq : IsPullback j p f i) (w : W),
    RingHom.ker (j.stalkMap w).hom =
      Ideal.map ((Y.presheaf.stalkCongr (.of_eq
        (show i (p w) = f (j w) from congrArg (fun a : W ⟶ Y => a w) sq.w.symm))).hom ≫
          f.stalkMap (j w)).hom (RingHom.ker (i.stalkMap (p w)).hom)

end Specs.GeoVolumeTwo.ClosedPullbackKernel
