import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C05_01

open CategoryTheory CategoryTheory.Functor CategoryTheory.Localization.Construction
namespace JointFoundations.FND08.C05_01

universe u v w
variable {C : Type u} [SmallCategory C] (W : MorphismProperty C)

theorem construction :
    Function.Bijective W.Q.obj ∧ W.IsInvertedBy W.Q ∧
    Small.{u} (Σ X Y : W.Localization, X ⟶ Y) :=
  ⟨(objEquiv W).bijective, W.Q_inverts, inferInstance⟩

theorem strictExtension {D : Type v} [Category.{w} D] (F : C ⥤ D) :
    W.IsInvertedBy F ↔ ∃! G : W.Localization ⥤ D, W.Q ⋙ G = F := by
  constructor
  · intro h
    refine ⟨lift F h, fac F h, fun G hG => ?_⟩
    exact uniq G _ (hG.trans (fac F h).symm)
  · rintro ⟨G, rfl, _⟩
    exact W.Q_inverts.of_comp W W.Q G

theorem precomposition (D : Type v) [Category.{w} D] :
    (WhiskeringLeftEquivalence.functor W D).IsEquivalence ∧
    ∀ F G : W.Localization ⥤ D,
      Function.Bijective (fun α : F ⟶ G => Functor.whiskerLeft W.Q α) := by
  constructor
  · change (whiskeringLeftEquivalence W D).functor.IsEquivalence
    infer_instance
  · exact (Localization.fullyFaithfulWhiskeringLeft W.Q W D).map_bijective

theorem comparison {D : Type v} [Category.{w} D] (L : C ⥤ D)
    (hL : W.IsInvertedBy L)
    (extend : ∀ F : C ⥤ W.Localization, W.IsInvertedBy F →
      ∃ G : D ⥤ W.Localization, Nonempty (L ⋙ G ≅ F))
    [((whiskeringLeft C D D).obj L).Full]
    [((whiskeringLeft C D D).obj L).Faithful] :
    ∃ e : W.Localization ≌ D, Nonempty (W.Q ⋙ e.functor ≅ L) ∧
      Nonempty (L ⋙ e.inverse ≅ W.Q) := by
  obtain ⟨G, ⟨g⟩⟩ := extend W.Q W.Q_inverts
  let F := lift L hL
  let f : W.Q ⋙ F ≅ L := eqToIso (fac L hL)
  -- Recover both composite isomorphisms from their restrictions.
  let η : 𝟭 W.Localization ≅ F ⋙ G :=
    (Localization.fullyFaithfulWhiskeringLeft W.Q W W.Localization).preimageIso
      (W.Q.rightUnitor ≪≫ g.symm ≪≫ isoWhiskerRight f.symm G ≪≫ associator W.Q F G)
  let ε : G ⋙ F ≅ 𝟭 D :=
    ((whiskeringLeft C D D).obj L).preimageIso
      ((associator L G F).symm ≪≫ isoWhiskerRight g F ≪≫ f ≪≫ L.rightUnitor.symm)
  exact ⟨CategoryTheory.Equivalence.mk F G η ε, ⟨f⟩, ⟨g⟩⟩

end JointFoundations.FND08.C05_01
