import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement

universe u

namespace JointGeometry.CWReplacement.ConvenientStages.Expected

open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs

def telescopeStages_isCGWH : Prop :=
  ∀ (E : ConvenientSpectrum.{u}) (n : ℕ), IsCGWH (omegaStage E.obj n)

end JointGeometry.CWReplacement.ConvenientStages.Expected
