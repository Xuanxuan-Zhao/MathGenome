import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact

open CategoryTheory
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels.Specs (SpectrumHomotopy)

universe u

namespace JointGeometry.StableExact.Specs.Expected

/-- Strict representatives and homotopy detection on the actual reflected mapping cone. -/
def cofiberOmegaMaps : Prop :=
  ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (Q : ConvenientSpectrum.{u}),
    HasCWStructure E.obj → HasCWStructure F.obj → IsOmegaSpectrum Q.obj →
    Function.Surjective
      (fun a : convenientMappingCofiber f ⟶ Q => stableLocalization.map a) ∧
    ∀ a b : convenientMappingCofiber f ⟶ Q,
      stableLocalization.map a = stableLocalization.map b ↔
        Nonempty (SpectrumHomotopy a.hom b.hom)

/-- The same comparison for levelwise reduced suspension with its interchanged
structure coordinates. -/
def suspensionOmegaMaps : Prop :=
  ∀ (E Q : ConvenientSpectrum.{u}), HasCWStructure E.obj → IsOmegaSpectrum Q.obj →
    Function.Surjective
      (fun a : convenientSuspension E ⟶ Q => stableLocalization.map a) ∧
    ∀ a b : convenientSuspension E ⟶ Q,
      stableLocalization.map a = stableLocalization.map b ↔
        Nonempty (SpectrumHomotopy a.hom b.hom)

end JointGeometry.StableExact.Specs.Expected
