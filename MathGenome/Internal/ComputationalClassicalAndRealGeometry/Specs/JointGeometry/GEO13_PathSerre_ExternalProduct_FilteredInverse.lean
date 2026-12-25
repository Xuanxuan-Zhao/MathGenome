import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct_RectangularStages
import Mathlib.Algebra.Homology.Homotopy

noncomputable section

open CategoryTheory Set

universe u

namespace JointGeometry.PathSerre.FilteredInverseSpecs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open ExternalProductSpecs (total)
open RectangularStageSpecs (fullStageChains rectangularChains)
open P202Specs.SingularChains (Chains complex)

abbrev AmbientChains (B : BasedCW.{u}) := complex F₂ F₂ (total B)

/-- An inverse to the inclusion of the rectangular filtration in the full filtration.
The two composites have the same ambient chain map, with homotopies filtered
for their respective filtrations. -/
def RectangularInverse {B : BasedCW.{u}} (r : AmbientChains B ⟶ AmbientChains B) : Prop :=
  (∀ p n (x : Chains F₂ (total B) n), x ∈ fullStageChains B p n →
    (r.f n).hom x ∈ rectangularChains B p n) ∧
  (∃ h : Homotopy r (𝟙 (AmbientChains B)),
    ∀ p n (x : Chains F₂ (total B) n), x ∈ fullStageChains B p n →
      (h.hom n (n+1)).hom x ∈ fullStageChains B p (n+1)) ∧
  (∃ h : Homotopy r (𝟙 (AmbientChains B)),
    ∀ p n (x : Chains F₂ (total B) n), x ∈ rectangularChains B p n →
      (h.hom n (n+1)).hom x ∈ rectangularChains B p (n+1))

namespace Expected

def RectangularInverse_type := type_of% @FilteredInverseSpecs.RectangularInverse.{u}

def exists_rectangularInverse : Prop :=
  ∀ B : BasedCW.{u}, ∃ r : AmbientChains B ⟶ AmbientChains B, RectangularInverse (B := B) r

end Expected
end JointGeometry.PathSerre.FilteredInverseSpecs
