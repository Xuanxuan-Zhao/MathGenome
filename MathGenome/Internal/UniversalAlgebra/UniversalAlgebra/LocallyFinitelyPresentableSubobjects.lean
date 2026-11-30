import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LocallyFinitelyPresentableSubobjects

universe w v u

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits
attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Subobjects of an object in a locally finitely presentable category form
a small type in the universe of the filtered presentations. -/
theorem smallSubobjectOfLocallyFinitelyPresentable
    (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    (X : C) : Small.{w} (Subobject X) := by
  classical
  obtain ⟨P, hsmall, hP⟩ :=
    HasCardinalFilteredGenerator.exists_small_generator C Cardinal.aleph0.{w}
  let arrows (S : Subobject X) : Set (Σ G : Subtype P, G.val ⟶ X) :=
    {p | ∃ g : p.1.val ⟶ (S : C), g ≫ S.arrow = p.2}
  have le_of_subset (S T : Subobject X) (h : arrows S ⊆ arrows T) : S ≤ T := by
    obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape (S : C)
    have lifts (j : J) : ∃ g : p.diag.obj j ⟶ (T : C),
        g ≫ T.arrow = p.ι.app j ≫ S.arrow :=
      h (a := ⟨⟨p.diag.obj j, p.prop_diag_obj j⟩, p.ι.app j ≫ S.arrow⟩)
        ⟨p.ι.app j, rfl⟩
    choose g hg using lifts
    let c : Cocone p.diag := Cocone.mk (T : C)
      { app := g
        naturality i j f := by
          change p.diag.map f ≫ g j = g i ≫ 𝟙 (T : C)
          rw [Category.comp_id]
          apply (cancel_mono T.arrow).1
          rw [Category.assoc, hg j, p.toColimitPresentation.w_assoc, hg i] }
    refine Subobject.le_of_comm (p.isColimit.desc c) (p.isColimit.hom_ext ?_)
    intro j
    rw [p.isColimit.fac_assoc]
    exact hg j
  apply small_of_injective (f := arrows)
  intro S T h
  exact le_antisymm (le_of_subset S T h.le) (le_of_subset T S h.ge)

end UniversalAlgebra
