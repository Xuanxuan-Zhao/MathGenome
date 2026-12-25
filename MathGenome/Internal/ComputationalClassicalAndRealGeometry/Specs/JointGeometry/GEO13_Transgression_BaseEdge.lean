import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Transgression

noncomputable section

open CategoryTheory Opposite AdvancedHomologicalAlgebra
open scoped TensorProduct

universe u

namespace JointGeometry.Transgression.BaseEdge.Specs

open Spectra.Specs (BasedCW)
open EMSpaces.Specs (F₂ HasHomotopyGroups)
open Homology.Specs (HC cochains)
open PathLayers.Specs (endpoint fiber)
open PathSerre.Specs (Cochains pathCochains IsSkeletal cochainRestriction
  FirstQuadrant LayerComparison SecondPage SecondPageNormalized)
open FilteredPages.Specs (FilteredPairing PagePairing)
open Transgression.Specs (cohomologyUnit RepresentsOnPage)

namespace Expected

/-- A closed base cochain in skeletal filtration p pulls back to the
normalized base-edge class on the second page. -/
def baseEdge : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n+1) B →
    (∀ q : ℕ, FiniteDimensional F₂ (HC F₂ (fiber B) q)) →
    ∀ (F : Filtration (pathCochains B)) (D : F03Specs.PageData F)
      (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
      (P : FilteredPairing F F F) (M : PagePairing P D D D) (E : SecondPage D P M),
      IsSkeletal (endpoint B) F → FirstQuadrant D → SecondPageNormalized D C L P M E →
      ∀ (p : ℕ), 2 ≤ p → ∀ (b : (Cochains B.space).cycles (p : ℤ)),
        (cochainRestriction (𝟙 B.space) p).f p ((Cochains B.space).iCycles p b) = 0 →
        RepresentsOnPage D 2 p p
          (((cochains F₂).map (endpoint B).op).f p ((Cochains B.space).iCycles p b))
          (E.iso p 0 (((Cochains B.space).homologyπ p b) ⊗ₜ[F₂] cohomologyUnit (fiber B)))

end Expected
end JointGeometry.Transgression.BaseEdge.Specs
