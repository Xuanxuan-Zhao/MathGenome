import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
namespace IndexGeometry.TOP05
universe u
namespace Theories

abbrev Presentation : TheoriesSpec.PresentationType.{u} := @TheoriesSpec.PresentationValue.{u}
abbrev homotopy : TheoriesSpec.homotopyType.{u} := @TheoriesSpec.homotopy.{u}
abbrev reducedCohomology : TheoriesSpec.reducedCohomologyType.{u} := @TheoriesSpec.reducedCohomology.{u}
abbrev reducedHomology : TheoriesSpec.reducedHomologyType.{u} := @TheoriesSpec.reducedHomology.{u}
abbrev StableRing : TheoriesSpec.StableRingType.{u} := @TheoriesSpec.StableRing.{u}
abbrev StrictRing : TheoriesSpec.StrictRingType.{u} := @TheoriesSpec.StrictRing.{u}
abbrev StableComm : TheoriesSpec.StableCommType.{u} := @TheoriesSpec.StableComm.{u}
abbrev StrictComm : TheoriesSpec.StrictCommType.{u} := @TheoriesSpec.StrictComm.{u}
abbrev plusMap : TheoriesSpec.plusMapType.{u} := @TheoriesSpec.plusMap.{u}
abbrev cohomology : TheoriesSpec.cohomologyType.{u} := @TheoriesSpec.cohomology.{u}
abbrev homology : TheoriesSpec.homologyType.{u} := @TheoriesSpec.homology.{u}
abbrev relativeCohomology : TheoriesSpec.relativeCohomologyType.{u} := @TheoriesSpec.relativeCohomology.{u}
abbrev relativeHomology : TheoriesSpec.relativeHomologyType.{u} := @TheoriesSpec.relativeHomology.{u}
abbrev ReducedCohomologyTheory : TheoriesSpec.ReducedCohomologyTheoryType.{u} := @TheoriesSpec.ReducedCohomologyTheoryValue.{u}
abbrev cohomologyBoundary : TheoriesSpec.cohomologyBoundaryType.{u} := @Cohomology.boundary.{u}
abbrev ReducedHomologyTheory : TheoriesSpec.ReducedHomologyTheoryType.{u} := @TheoriesSpec.ReducedHomologyTheoryValue.{u}
abbrev homologyBoundary : TheoriesSpec.homologyBoundaryType.{u} := @Homology.boundary.{u}
abbrev homologyInclusions : TheoriesSpec.homologyInclusionsType.{u} := @Homology.inclusions.{u}
abbrev HomologyComparison : TheoriesSpec.HomologyComparisonType.{u} := @TheoriesSpec.HomologyComparisonValue.{u}

open OrthogonalComparison ConvolutionSpec LevelSpec DerivedSmash

/-- Computing the localized groups on an orthogonal representative. -/
def homotopyOnRepresentative (j : ℤ) :
    orthQ.{u} ⋙ homotopy j ≅ OrthogonalSpec.restriction ⋙ Sequential.stableGroupFunctor j :=
  Localization.fac _ (show orthWeak.IsInvertedBy
    (OrthogonalSpec.restriction ⋙ Sequential.stableGroupFunctor j) from
      fun _ _ _ h => h j) orthQ

/- Retain the coherence isometries when descending Day convolution, so the
strict and stable ring definitions refer to the same smash product. -/
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem hasPresentation : TheoriesSpec.hasPresentation.{u} := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,hc,hl⟩ := StableModel.both.{u}.2
  obtain ⟨T,S,D,s,hs,ha,hm,assoc,braid,unitors,closed⟩ := Convolution.coherent.{u}
  letI : MonoidalClosed Sp.{u} := ⟨fun B => by
    let R := (closed B).choose
    let a := (closed B).choose_spec.choose
    exact ⟨R,a.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩⟩
  have maps : ∀ {A B C F : Sp.{u}} (i : A ⟶ B) (j : C ⟶ F),
      PushoutProductSpec.induced (D A C) (D B F) i j (i ⊗ₘ j) :=
    fun {_ _ _ _} i j => hm _ _ _ _ i j
  have box : BoxLaw Sp.{u} := boxOfDay hw hc D maps
  letI cm : (cofibrantObjects Sp.{u}).IsMonoidal := {
    prop_tensor X Y hX hY := leftObj _ (leftTensor box X hX) Y hY
    prop_unit := by
      change IsCofibrant (𝟙_ Sp.{u})
      rw [isCofibrant_iff,cofibration_iff,hc]
      apply PushoutProduct.sphereCofibrant _ s hs ha _ initialIsInitial }
  obtain ⟨H,B,L,_⟩ := descend orthQ box
  obtain ⟨_,_,e,_,_,_,_,he,_⟩ := theorem1_8.{u}
  exact ⟨@TheoriesSpec.Presentation.mk M hw hc T S D s hs ha maps assoc braid unitors cm H B L e he⟩

end Theories

namespace Homology
open Cohomology (CW Susp IsObject ConeModel collapse)
open JointGeometry.Spectra.Specs
open scoped DirectSum Classical

def Theory.wedgeEquiv (T : Theory.{u}) (j : ℤ) {J : Type u} (X : J → CW.{u})
    (w : IsObject (Spaces.bouquet (fun i => (X i).val))) :
    (⨁ i, T.H j (X i)) ≃+ T.H j ⟨_, w⟩ :=
  AddEquiv.ofBijective (inclusions T.toGradedFunctor j X w) (T.wedge j X w)

theorem Comparison.boundary_comm {E F : Theory.{u}} (η : Comparison E F)
    (j : ℤ) {A X C : CW.{u}} {f : BasedMap A.val X.val}
    (D : ConeModel f C) (s : IsObject (suspension A.val)) (a : E.H (j+1) C) :
    η.app j A (boundary E.toGradedFunctor j D s a) =
      boundary F.toGradedFunctor j D s (η.app (j+1) C a) := by
  apply (F.shift j A s).injective
  rw [← η.suspension_comm]
  simp only [boundary, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  exact η.natural (j+1) (X := C) (Y := Susp A s) ((collapse f).comp D.toCone) a

end Homology
end IndexGeometry.TOP05
