import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct_CochainProduct

open CategoryTheory

universe u

namespace JointGeometry.PathSerre.LayerProductSpecs.Expected

open JointGeometry.Spectra.Specs (BasedCW)
open ExternalProductSpecs (ExteriorPairing InducesLayerProduct)
open FilteredInverseSpecs (AmbientChains RectangularInverse)
open CochainProductSpecs (ExteriorCochainFormula)

/-- The layer normalization holds for the very pairing obtained from the given inverse. -/
def inducesLayerProduct : Prop :=
  ∀ (B : BasedCW.{u}) (r : AmbientChains B ⟶ AmbientChains B)
    (P : ExteriorPairing B), RectangularInverse r →
    ExteriorCochainFormula r P → InducesLayerProduct P

end JointGeometry.PathSerre.LayerProductSpecs.Expected
