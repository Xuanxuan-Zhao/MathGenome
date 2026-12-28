import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ModulePresentations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_07

open CategoryTheory Limits Cardinal
attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace JointFoundations.FND08.D02_07
universe u

theorem setsPresentable : Specs.JointFoundations.FND08.D02_07.setsPresentable.{u} := by
  intro κ _ X
  exact (Types.isCardinalPresentable_iff κ).trans (hasCardinalLT_iff_cardinal_mk_lt X κ)

theorem setsLocally : Specs.JointFoundations.FND08.D02_07.setsLocally.{u} := by
  intro κ _
  infer_instance

theorem modulesLocally : Specs.JointFoundations.FND08.D02_07.modulesLocally.{u} :=
  ModulePresentations.locally

private lemma finiteOfRetract {A : Type u} [Ring A] {M B : ModuleCat.{u} A}
    (s : M ⟶ B) (p : B ⟶ M) (h : s ≫ p = 𝟙 M)
    [Module.FinitePresentation A B] : Module.FinitePresentation A M := by
  have hp (x : M) : p.hom (s.hom x) = x := ConcreteCategory.congr_hom h x
  refine Module.finitePresentation_of_surjective p.hom (fun x => ⟨s.hom x, hp x⟩) ?_
  have hk : LinearMap.ker p.hom =
      LinearMap.range (LinearMap.id - s.hom.comp p.hom) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨y, rfl⟩
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        map_sub, hp, sub_self]
  rw [hk]
  exact Submodule.fg_range _

theorem modulesPresentable : Specs.JointFoundations.FND08.D02_07.modulesPresentable.{u} := by
  intro A _ M
  rw [← Module.finitePresentation_iff_exists_presentation]
  refine ⟨fun h => ?_, ModulePresentations.presentable A M⟩
  let P := Module.Presentation.tautological A M
  obtain ⟨hf, c, sol, hs, -, -⟩ := ModulePresentations.finiteDiagram A M P
  let : IsCardinalFiltered _ aleph0.{u} := (isCardinalFiltered_aleph0_iff _).2 hf
  obtain ⟨i, s, e⟩ := ((cardinalPresentable_iff_stages M aleph0).mp h
    c.diag c.cocone c.isColimit).1 (𝟙 M)
  let Q := Module.Presentation.ofIsPresentation (hs i)
  have : Finite Q.G := inferInstanceAs (Finite ↥i.val.1)
  have : Finite Q.R := inferInstanceAs (Finite ↥i.val.2)
  have : Module.FinitePresentation A (c.diag.obj i) := Q.finitePresentation
  exact finiteOfRetract s (c.ι.app i) e

end JointFoundations.FND08.D02_07
