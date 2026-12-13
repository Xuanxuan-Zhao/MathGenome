import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalDual

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
open GeoVolumeTwo.ExceptionalDual
open SchemeFoundations.LineBundleSpecs (GloballyGenerated tensor unit)
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.ExceptionalGeneration

/-- Degree on the scheme-theoretic exceptional curve is the difference
of the two curve Euler characteristics. -/
def result : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ¬ IsRegularLocalRing A → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) →
    let χ := fun F : (E A).left.Modules =>
      (cohomologyDimension (E A).hom F 0 : ℤ) - cohomologyDimension (E A).hom F 1
    let d := χ (L A) - χ (unit (E A).left)
    d = (Module.finrank (ResidueField A) (CotangentSpace A) : ℤ) - 1 ∧
    2 ≤ d ∧
    ∀ D : (E A).left.Modules, IsCoherent D → CurveDuality (E A).hom D →
      GloballyGenerated (SchemeFoundations.LineBundleSpecs.tensor D (L A))

end Specs.GeoVolumeTwo.ExceptionalGeneration
