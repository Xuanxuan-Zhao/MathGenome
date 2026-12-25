import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionGeometry

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs

universe u

namespace JointGeometry.StableModels.SuspensionRectification.Specs.Expected

/-- A strict natural comparison span for the canonical suspension and forward shift,
whose right leg agrees levelwise up to based homotopy with the parity-adjusted
structure map after the left leg. -/
def rectifiedComparison : Prop :=
  ∃ (P : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u})
    (p : P ⟶ suspensionFunctor) (q : P ⟶ forwardShiftFunctor),
    (∀ E, stableEquivalence (p.app E).hom) ∧
    ∀ (E : ConvenientSpectrum.{u}) (n : ℕ),
      ((q.app E).hom.level n).hom.HomotopicRel
        ((suspensionShiftLevel E n).comp ((p.app E).hom.level n)).hom
        {((P.obj E).obj.stage n).point}

end JointGeometry.StableModels.SuspensionRectification.Specs.Expected
