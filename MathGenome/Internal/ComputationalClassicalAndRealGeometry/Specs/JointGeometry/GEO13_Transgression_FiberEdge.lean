import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Transgression

noncomputable section

open CategoryTheory Opposite HomologicalComplex AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier reindex)
open scoped TensorProduct

universe u

namespace JointGeometry.Transgression.FiberEdge.Specs

open JointGeometry.Transgression.Specs
open Spectra.Specs (BasedCW)
open EMSpaces.Specs (F₂ HasHomotopyGroups)
open Homology.Specs
open PathLayers.Specs (endpoint fiber)
open PathSerre.Specs (Cochains pathCochains IsSkeletal LayerComparison
  SecondPage SecondPageNormalized FirstQuadrant)
open FilteredPages.Specs (FilteredPairing PagePairing object)

/-- The class of a filtered cochain restricting to a fiber cocycle agrees
with the base unit tensored with the class of that cocycle on page two. -/
def fiberEdge : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    ∀ (F : Filtration (pathCochains B)) (D : F03Specs.PageData F)
      (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
      (P : FilteredPairing F F F) (M : PagePairing P D D D) (E : SecondPage D P M),
      IsSkeletal (endpoint B) F → FirstQuadrant D → SecondPageNormalized D C L P M E →
      ∀ (d : ℕ), 1 ≤ d → ∀ (a : (pathCochains B).X (d : ℤ)),
        (pathCochains B).d d ((d : ℤ) + 1) a ∈ carrier (F.piece ((d : ℤ) + 1) ((d : ℤ) + 1)) →
        ∀ (x : HC F₂ (fiber B) d) (z : (Cochains (pathPair B).sub).cycles (d : ℤ)),
          ((cochains F₂).map (pathPair B).inclusion.op).f d a =
            (Cochains (pathPair B).sub).iCycles d z →
          (cohomologyFunctor F₂ d).map (loopToSubspace B).op
            ((Cochains (pathPair B).sub).homologyπ d z) = x →
          RepresentsOnPage D 2 0 d a
            (reindex (object D 2) rfl (by rw [Nat.zero_add])
              (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] x)))

end JointGeometry.Transgression.FiberEdge.Specs
