import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Cohomology

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u v
namespace FourVolumes.AN05.Godement
namespace Realization
abbrev families := @FourVolumes.AN05.Godement.families.{u}
abbrev discontinuous := @FourVolumes.AN05.Godement.discontinuous.{u}
abbrev onFamilies := @FourVolumes.AN05.Godement.onFamilies.{u}
abbrev C := @FourVolumes.AN05.Godement.C.{u}
abbrev germs := @FourVolumes.AN05.Godement.germs.{u}
abbrev quotient := @FourVolumes.AN05.Godement.quotient.{u}
abbrev stage := @FourVolumes.AN05.Godement.stage.{u}
abbrev term := @FourVolumes.AN05.Godement.term.{u}
abbrev projection := @FourVolumes.AN05.Godement.projection.{u}
abbrev differential := @FourVolumes.AN05.Godement.differential.{u}
abbrev resolutionObj := @FourVolumes.AN05.Godement.resolutionObj.{u}
abbrev resolution := @FourVolumes.AN05.Godement.resolution.{u}
abbrev complex := @FourVolumes.AN05.Godement.complex.{u}
abbrev globalSections := @FourVolumes.AN05.Godement.globalSections.{u}
abbrev cochains := @FourVolumes.AN05.Godement.cochains.{u}
abbrev H := @FourVolumes.AN05.Godement.H.{u}
abbrev inducedAction := @FourVolumes.AN05.Godement.inducedAction.{u,v}
abbrev moduleH := @FourVolumes.AN05.Godement.moduleH.{u,v}
abbrev linearMapH := @FourVolumes.AN05.Godement.linearMapH.{u,v}
end Realization

variable {X : TopCat.{u}} (A : AbSheaf X)

theorem flabby_C : flabby ((C X).obj A) := by
  classical
  intro U V h s
  let t : ∀ x : U, ↥(TopCat.Presheaf.stalk A.obj x.val) :=
    fun x => if hx : x.val ∈ V then s ⟨x.val, hx⟩ else 0
  refine ⟨t, ?_⟩
  funext x
  change (if hx : x.val ∈ V then s ⟨x.val, hx⟩ else 0) = s x
  exact dite_eq_left x.property

theorem germs_injective (U : Opens X) :
    Function.Injective (((germs X).app A).hom.app (op U)) := by
  intro s t h
  apply TopCat.Presheaf.section_ext A U s t
  intro x hx
  exact congrFun h ⟨x, hx⟩

theorem complex_d (n : ℕ) :
    ((complex X).obj A).d n (n+1) = (differential (germs X) n).app A :=
  CochainComplex.of_d (fun i => (term (germs X) i).obj A)
    (fun i => (differential (germs X) i).app A) n

end FourVolumes.AN05.Godement
