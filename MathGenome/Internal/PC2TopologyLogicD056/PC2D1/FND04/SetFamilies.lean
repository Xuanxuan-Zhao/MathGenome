import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetFamilies

universe u
namespace PC2D1.FND04.SetFamilies
noncomputable section
namespace API
abbrev emptyContext := @PC2D1.FND04.SetFamilies.emptyContext
abbrev Family := @PC2D1.FND04.SetFamilies.Family
abbrev Term := @PC2D1.FND04.SetFamilies.Term
abbrev graph := @PC2D1.FND04.SetFamilies.graph
abbrev termGraph := @PC2D1.FND04.SetFamilies.termGraph
abbrev mapGraph := @PC2D1.FND04.SetFamilies.mapGraph
abbrev reindex := @PC2D1.FND04.SetFamilies.reindex
abbrev reindexTerm := @PC2D1.FND04.SetFamilies.reindexTerm
abbrev extend := @PC2D1.FND04.SetFamilies.extend
abbrev tag := @PC2D1.FND04.SetFamilies.tag
abbrev components := @PC2D1.FND04.SetFamilies.components
abbrev lift := @PC2D1.FND04.SetFamilies.lift
abbrev IsEmptyContext := @PC2D1.FND04.SetFamilies.IsEmptyContext
abbrev IsFamily := @PC2D1.FND04.SetFamilies.IsFamily
abbrev IsMap := @PC2D1.FND04.SetFamilies.IsMap
abbrev IsTerm := @PC2D1.FND04.SetFamilies.IsTerm
abbrev IsExtension := @PC2D1.FND04.SetFamilies.IsExtension
abbrev IsReindex := @PC2D1.FND04.SetFamilies.IsReindex
abbrev IsLift := @PC2D1.FND04.SetFamilies.IsLift
end API

variable {G H : ZFSet.{u}}

@[simp] theorem tag_components (A : Family G) (z : extend A) :
    tag A (components A z).1 (components A z).2 = z :=
  Classical.choose_spec (exists_tag A z)

@[simp] theorem components_tag (A : Family G) (g : G) (a : A g) :
    components A (tag A g a) = ⟨g, a⟩ := by
  have e := tag_components A (tag A g a)
  generalize components A (tag A g a) = p at e ⊢
  obtain ⟨g', a'⟩ := p
  have he : ZFSet.pair g'.val a'.val = ZFSet.pair g.val a.val :=
    congrArg Subtype.val e
  obtain ⟨hg, ha⟩ := ZFSet.pair_inj.mp he
  have eg : g' = g := Subtype.ext hg
  subst g'
  have ea : a' = a := Subtype.ext ha
  subst a'
  rfl

@[simp] theorem lift_tag (A : Family G) (r : H → G) (h : H) (a : A (r h)) :
    lift A r (tag (reindex A r) h a) = tag A (r h) a := by
  unfold lift
  rw [components_tag (reindex A r) h a]

end
end PC2D1.FND04.SetFamilies
