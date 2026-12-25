import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope

universe u

namespace JointGeometry.CWReplacement.OmegaAdjoints.Expected

open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs

def telescopeSpectrum_isOmega : Prop :=
  ∀ E : ConvenientSpectrum.{u},
    IsOmegaSpectrum (LoopTelescopeModel.telescopeSpectrum E.obj)

end JointGeometry.CWReplacement.OmegaAdjoints.Expected
