import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact

/-! The mod-two cohomology test for maps of connective spectra. -/

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs (restriction)

universe u

namespace JointGeometry.CofiberTest.Specs.Expected

/-- A map of connective spectra with exponent-two homotopy groups is a stable
equivalence if it induces isomorphisms on represented mod-two cohomology in
every degree. -/
def cofiberTest : Prop :=
  ∀ (D : EM.Specs.Family.{u}) {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
    (∀ j : ℤ, j < 0 → Subsingleton (stablePi E.obj j)) →
    (∀ j : ℤ, j < 0 → Subsingleton (stablePi F.obj j)) →
    (∀ (j : ℤ) (x : stablePi E.obj j), (2 : ℕ) • x = 0) →
    (∀ (j : ℤ) (x : stablePi F.obj j), (2 : ℕ) • x = 0) →
    (∀ q : ℤ, Function.Bijective (restriction f (EM.Specs.spectrum D) q)) →
    convenientStableEquivalence f

end JointGeometry.CofiberTest.Specs.Expected
