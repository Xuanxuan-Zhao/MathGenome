import Mathlib.CategoryTheory.Presentable.Dense

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

noncomputable section

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {C : Type u} [Category.{v} C]
variable {J : Type w} [SmallCategory J] {F : J ⥤ C}

/-- The cocone over the vertices of a diagram of cones, given by a fixed leg. -/
private def coneLegCocone {K : Type u'} [Category.{v'} K]
    (D : K ⥤ Cone F) (j : J) : Cocone (D ⋙ Cone.forget F) where
  pt := F.obj j
  ι.app i := (D.obj i).π.app j
  ι.naturality _ _ f := by
    change (D.map f).hom ≫ (D.obj _).π.app j = (D.obj _).π.app j ≫ 𝟙 _
    rw [Category.comp_id]
    exact (D.map f).w j

/-- A colimit of the vertices of cones inherits a cone structure. -/
private def coneOfVertexColimit {K : Type u'} [Category.{v'} K]
    (D : K ⥤ Cone F) [HasColimit (D ⋙ Cone.forget F)] : Cone F where
  pt := colimit (D ⋙ Cone.forget F)
  π.app j := colimit.desc _ (coneLegCocone D j)
  π.naturality j j' f := by
    change 𝟙 _ ≫ colimit.desc _ (coneLegCocone D j') =
      colimit.desc _ (coneLegCocone D j) ≫ F.map f
    rw [Category.id_comp]
    apply colimit.hom_ext (F := D ⋙ Cone.forget F)
    intro i
    rw [colimit.ι_desc]
    exact ((D.obj i).w f).symm.trans
      (colimit.ι_desc_assoc (coneLegCocone D j) i (F.map f)).symm

private def coneToVertexColimit {K : Type u'} [Category.{v'} K]
    (D : K ⥤ Cone F) [HasColimit (D ⋙ Cone.forget F)] (i : K) :
    D.obj i ⟶ coneOfVertexColimit D where
  hom := colimit.ι (D ⋙ Cone.forget F) i
  w j := by
    change colimit.ι (D ⋙ Cone.forget F) i ≫ colimit.desc _ (coneLegCocone D j) = _
    exact colimit.ι_desc (coneLegCocone D j) i

variable [IsLocallyFinitelyPresentable.{w} C]

private abbrev presentableCones (F : J ⥤ C) : ObjectProperty (Cone F) :=
  (isCardinalPresentable C Cardinal.aleph0.{w}).inverseImage (Cone.forget F)

private lemma essentiallySmall_presentableCones (F : J ⥤ C) :
    EssentiallySmall.{w} (presentableCones F).FullSubcategory := by
  have : (Cone.forget F).Faithful := ⟨fun h ↦ ConeMorphism.ext _ _ h⟩
  have : LocallySmall.{w} (Cone F) := locallySmall_of_faithful (Cone.forget F)
  obtain ⟨Q, _, _, hQ⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le.{w} (isCardinalPresentable C Cardinal.aleph0.{w})
  let R := Q.inverseImage (Cone.forget F)
  have : ObjectProperty.Small.{w} R := by
    let e : Subtype R ≃ Σ X : Subtype Q, (Functor.const J).obj X.val ⟶ F :=
      { toFun := fun c ↦ ⟨⟨c.val.pt, c.property⟩, c.val.π⟩
        invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩, x.1.property⟩
        left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
    exact small_of_injective e.injective
  have : ObjectProperty.EssentiallySmall.{w} (presentableCones F) := by
    refine ⟨⟨R, inferInstance, fun c hc ↦ ?_⟩⟩
    obtain ⟨X, hX, ⟨e⟩⟩ := hQ c.pt hc
    exact ⟨c.extend e.inv, hX, ⟨c.extendIso e⟩⟩
  infer_instance

private lemma isFiltered_presentableCones (F : J ⥤ C) :
    IsFiltered (presentableCones F).FullSubcategory := by
  apply IsFiltered.of_cocone_nonempty.{w}
  intro K _ _ G
  let D : K ⥤ Cone F := G ⋙ (presentableCones F).ι
  have (i : K) : IsCardinalPresentable ((D ⋙ Cone.forget F).obj i) Cardinal.aleph0.{w} :=
    (G.obj i).property
  let c : Cone F := coneOfVertexColimit D
  have hc : IsCardinalPresentable c.pt Cardinal.aleph0.{w} :=
    isCardinalPresentable_of_isColimit _ (colimit.isColimit (D ⋙ Cone.forget F)) Cardinal.aleph0.{w}
      ((hasCardinalLT_aleph0_iff (Arrow K)).2 inferInstance)
  refine ⟨{ pt := ⟨c, hc⟩
            ι.app i := ObjectProperty.homMk (coneToVertexColimit D i)
            ι.naturality := ?_ }⟩
  intro i i' f
  apply ObjectProperty.hom_ext
  apply ConeMorphism.ext
  change (D ⋙ Cone.forget F).map f ≫ colimit.ι (D ⋙ Cone.forget F) i' =
    colimit.ι (D ⋙ Cone.forget F) i ≫ 𝟙 _
  rw [Category.comp_id]
  exact colimit.w (D ⋙ Cone.forget F) f

/-- Testing the cone universal property on finitely presentable vertices suffices. -/
private lemma existsUnique_lift_of_presentable {t : Cone F}
    (h : ∀ s : Cone F, IsCardinalPresentable s.pt Cardinal.aleph0.{w} →
      ∃! f : s.pt ⟶ t.pt, ∀ j, f ≫ t.π.app j = s.π.app j)
    (s : Cone F) :
    ∃! f : s.pt ⟶ t.pt, ∀ j, f ≫ t.π.app j = s.π.app j := by
  have hgen := isCardinalFilteredGenerator_isCardinalPresentable C Cardinal.aleph0.{w}
  obtain ⟨K, _, _, ⟨p⟩⟩ := hgen.exists_colimitsOfShape s.pt
  have hi (i : K) := h (s.extend (p.ι.app i)) (p.prop_diag_obj i)
  choose g hg using fun i ↦ (hi i).exists
  let c : Cocone p.diag :=
    { pt := t.pt
      ι.app i := g i
      ι.naturality i i' f := by
        change p.diag.map f ≫ g i' = g i ≫ 𝟙 _
        rw [Category.comp_id]
        apply (hi i).unique _ (hg i)
        intro j
        rw [Category.assoc, hg i' j]
        change p.diag.map f ≫ (p.ι.app i' ≫ s.π.app j) = p.ι.app i ≫ s.π.app j
        rw [← Category.assoc, p.toColimitPresentation.w f] }
  refine ⟨p.isColimit.desc c, ?_, ?_⟩
  · intro j
    apply p.isColimit.hom_ext
    intro i
    change p.ι.app i ≫ (p.isColimit.desc c ≫ t.π.app j) = _
    rw [← Category.assoc, p.isColimit.fac]
    exact hg i j
  · intro f hf
    apply p.isColimit.uniq c
    intro i
    change p.ι.app i ≫ f = g i
    apply (hi i).unique _ (hg i)
    intro j
    change (p.ι.app i ≫ f) ≫ t.π.app j = p.ι.app i ≫ s.π.app j
    rw [Category.assoc, hf]

private lemma hasLimit_of_isLocallyFinitelyPresentable (F : J ⥤ C) : HasLimit F := by
  let Q := presentableCones F
  have : EssentiallySmall.{w} Q.FullSubcategory := essentiallySmall_presentableCones F
  have : IsFiltered Q.FullSubcategory := isFiltered_presentableCones F
  have : IsCardinalFiltered Q.FullSubcategory Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff Q.FullSubcategory).2 inferInstance
  let D := Q.ι
  let V := D ⋙ Cone.forget F
  have : HasColimit V :=
    hasColimit_of_equivalence_comp (F := V) (equivSmallModel.{w} Q.FullSubcategory).symm
  let t := coneOfVertexColimit D
  refine HasLimit.mk ⟨t, IsLimit.ofExistsUnique (existsUnique_lift_of_presentable ?_)⟩
  intro s hs
  let S : Q.FullSubcategory := ⟨s, hs⟩
  refine ⟨(coneToVertexColimit D S).hom, (coneToVertexColimit D S).w, ?_⟩
  intro f hf
  obtain ⟨i, g, hg⟩ :=
    IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} (colimit.isColimit V) f
  change g ≫ colimit.ι V i = f at hg
  let a : S ⟶ i := ObjectProperty.homMk
    { hom := g
      w j := by
        change g ≫ (D.obj i).π.app j = s.π.app j
        have hw := (coneToVertexColimit D i).w j
        change colimit.ι V i ≫ t.π.app j = (D.obj i).π.app j at hw
        calc
          g ≫ (D.obj i).π.app j = g ≫ colimit.ι V i ≫ t.π.app j :=
            congrArg (fun k : V.obj i ⟶ F.obj j ↦ g ≫ k) hw.symm
          _ = (g ≫ colimit.ι V i) ≫ t.π.app j := (Category.assoc _ _ _).symm
          _ = f ≫ t.π.app j := congrArg (fun k : s.pt ⟶ t.pt ↦ k ≫ t.π.app j) hg
          _ = s.π.app j := hf j }
  exact hg.symm.trans (colimit.w V a)

/-- A locally finitely presentable category has limits of all small diagrams. -/
theorem hasLimitsOfSize_of_isLocallyFinitelyPresentable
    (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C] :
    HasLimitsOfSize.{w, w} C where
  has_limits_of_shape _ :=
    { has_limit := hasLimit_of_isLocallyFinitelyPresentable }

end

end UniversalAlgebra
