import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum

/-! The ordinary homology calculation for arbitrary wedges of shifted sphere spectra. -/

universe u v

namespace JointGeometry.CellularSpectrum.SphereWedges.Specs

def sphereWedgeHomology : Prop :=
  JointGeometry.CellularSpectrum.Specs.Expected.sphereWedgeHomology.{u,v}

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.StableChains.Specs

/-- A single shifted sphere has zero ordinary homology away from its cell degree. -/
def sphereHomologyVanishing : Prop :=
  ∀ (R : Type v) [CommRing R] (k q : ℤ), q ≠ k →
    IsZero (homology R (shift k JointGeometry.StableExact.Specs.sphereSpectrum.{u}) q)

end JointGeometry.CellularSpectrum.SphereWedges.Specs
