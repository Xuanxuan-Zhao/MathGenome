import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.StableChains.Specs (modTwoHomology)
open JointGeometry.CellularSpectrum.Specs (inducedHomology)
open JointGeometry.EMSpaces.Specs (F₂)

universe u

namespace JointGeometry.StableCoefficients.RepresentedDuality.Specs.Expected

/-- Represented ordinary cohomology is the unrestricted field dual of
stabilized reduced homology. The comparison is natural for strict maps,
in particular for the inclusion of each actual skeleton. -/
def naturalDuality : Prop :=
  ∃ p : Preadditive stableCategory.{u}, letI := p
    ∃ e : ∀ (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (q : ℤ),
        StableExact.Specs.Cohomology E (EM.Specs.spectrum D) q ≃+
          (modTwoHomology E.obj q →ₗ[F₂] F₂),
      ∀ (D : EM.Specs.Family.{u}) {E F : ConvenientSpectrum.{u}}
        (f : E ⟶ F) (q : ℤ) (a : StableExact.Specs.Cohomology F (EM.Specs.spectrum D) q),
        e D E q (StableExact.Specs.restriction f (EM.Specs.spectrum D) q a) =
          (e D F q a).comp (inducedHomology F₂ f.hom q).hom

end JointGeometry.StableCoefficients.RepresentedDuality.Specs.Expected
