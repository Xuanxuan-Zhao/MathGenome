import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD07Arrows
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD07Diagram

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.MOD07Descent
open Deformations
set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
  {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
  {e : SmallExtension A B} {C : CoverDiagram D I}
  {P Q R : LocalDiagram e C} {L M N : Lift e D}

private abbrev red (L : Lift e D) :=
  L.reduction.inv.left ≫ projection L.family.space (inclusion e)

private lemma marking (f : L.family.space ⟶ M.family.space) :
    (baseChange (inclusion e)).map f ≫ M.reduction.hom = L.reduction.hom ↔
    red L ≫ f.left = red M := by
  have h : ((baseChange (inclusion e)).map f).left ≫ projection M.family.space (inclusion e) =
      projection L.family.space (inclusion e) ≫ f.left := pullback.lift_fst _ _ _
  have hi : IsClosedImmersion (inclusion e) := IsClosedImmersion.spec_of_surjective _ e.onto
  have eq : (baseChange (inclusion e)).map f ≫ M.reduction.hom = L.reduction.hom ↔
      L.reduction.inv ≫ (baseChange (inclusion e)).map f = M.reduction.inv := by
    conv_lhs => rw [← cancel_epi L.reduction.inv]
    conv_rhs => rw [← cancel_mono M.reduction.hom]
    simp only [Category.assoc, Iso.inv_hom_id]
  rw [eq]
  unfold red
  rw [Category.assoc, ← h, ← Category.assoc, ← Over.comp_left]
  constructor
  · intro hw
    rw [hw]
  · intro hw
    ext1
    exact (cancel_mono (projection M.family.space (inclusion e))).mp hw

variable (u : Realization P L) (v : Realization Q M)

private lemma chartRed (f : L ⟶ M) (i : I) :
    P.r.app i ≫ u.u.app i ≫ f.val.hom.left = Q.r.app i ≫ v.u.app i := by
  have hf := (marking (L := L) (M := M) f.val.hom).mp f.property
  rw [← Category.assoc, u.marked, v.marked]
  change (C.j.app i ≫ red L) ≫ _ = C.j.app i ≫ red M
  rw [Category.assoc, hf]

private lemma restrictMap (f : L ⟶ M) :
    ∃ p : P.Y ⟶ Q.Y, ∀ i, p.app i ≫ v.u.app i = u.u.app i ≫ f.val.hom.left := by
  have ho : ∀ i, IsOpenImmersion (v.u.app i) := v.immersions
  have h (i : I) : Set.range (u.u.app i ≫ f.val.hom.left) ⊆ Set.range (v.u.app i) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := (P.homeomorph i).surjective x
    refine ⟨Q.r.app i z, ?_⟩
    exact congrArg (fun t : C.Z.obj i ⟶ M.family.space.left => t z) (chartRed u v f i).symm
  let p (i : I) := IsOpenImmersion.lift (v.u.app i) _ (h i)
  have fac (i) : p i ≫ v.u.app i = u.u.app i ≫ f.val.hom.left :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨p, ?_⟩, fac⟩
  intro i j a
  have hu : P.Y.map a ≫ u.u.app j = u.u.app i := (Cocone.mk _ u.u).w a
  have hv : Q.Y.map a ≫ v.u.app j = v.u.app i := (Cocone.mk _ v.u).w a
  apply (cancel_mono (v.u.app j)).mp
  rw [Category.assoc, Category.assoc, hv, fac, fac, ← Category.assoc, hu]

private lemma inverseChart (f : L.family.space ≅ M.family.space)
    (p : P.Y ⟶ Q.Y) (q : Q.Y ⟶ P.Y)
    (hp : ∀ i, p.app i ≫ v.u.app i = u.u.app i ≫ f.hom.left)
    (hq : ∀ i, q.app i ≫ u.u.app i = v.u.app i ≫ f.inv.left) :
    p ≫ q = 𝟙 _ := by
  ext i : 2
  have := u.immersions i
  apply (cancel_mono (u.u.app i)).mp
  change (p.app i ≫ q.app i) ≫ _ = 𝟙 _ ≫ _
  rw [Category.assoc, hq, ← Category.assoc, hp, Category.assoc,
    ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.id_comp]
  exact Category.comp_id _

private lemma restrictIsoExists (f : L ⟶ M) :
    ∃ p : LocalIso P Q, ∀ i, p.val.hom.app i ≫ v.u.app i = u.u.app i ≫ f.val.hom.left := by
  obtain ⟨p,hp⟩ := restrictMap u v f
  obtain ⟨q,hq⟩ := restrictMap v u (Groupoid.inv f)
  let a : P.Y ≅ Q.Y := ⟨p,q,inverseChart u v f.val p q hp hq,
    inverseChart v u f.val.symm q p hq hp⟩
  refine ⟨⟨a, ?_, ?_⟩, hp⟩
  · intro i
    change p.app i ≫ _ = _
    rw [← v.over, ← Category.assoc, hp, Category.assoc, Over.w, u.over]
  · intro i
    have := v.immersions i
    apply (cancel_mono (v.u.app i)).mp
    change (P.r.app i ≫ p.app i) ≫ _ = _
    rw [Category.assoc, hp, chartRed u v f]

private lemma glueMap (p : P.Y ⟶ Q.Y) :
    ∃ f : L.family.space.left ⟶ M.family.space.left, ∀ i,
      u.u.app i ≫ f = p.app i ≫ v.u.app i := by
  obtain ⟨t⟩ := realizationColimit P L u
  exact ⟨t.desc (Cocone.mk _ (p ≫ v.u)), fun i => t.fac _ i⟩

private lemma inverseGlue (p : P.Y ≅ Q.Y)
    (f : L.family.space.left ⟶ M.family.space.left)
    (g : M.family.space.left ⟶ L.family.space.left)
    (hf : ∀ i, u.u.app i ≫ f = p.hom.app i ≫ v.u.app i)
    (hg : ∀ i, v.u.app i ≫ g = p.inv.app i ≫ u.u.app i) :
    f ≫ g = 𝟙 _ := by
  obtain ⟨t⟩ := realizationColimit P L u
  apply t.hom_ext
  intro i
  change u.u.app i ≫ f ≫ g = u.u.app i ≫ 𝟙 _
  rw [← Category.assoc, hf, Category.assoc, hg, ← Category.assoc,
    Iso.hom_inv_id_app, Category.id_comp, Category.comp_id]

private lemma glueIsoExists (p : LocalIso P Q) :
    ∃ f : L ⟶ M, ∀ i, u.u.app i ≫ f.val.hom.left = p.val.hom.app i ≫ v.u.app i := by
  obtain ⟨f,hf⟩ := glueMap u v p.val.hom
  obtain ⟨g,hg⟩ := glueMap v u p.val.inv
  let a : L.family.space.left ≅ M.family.space.left :=
    ⟨f,g,inverseGlue u v p.val f g hf hg,inverseGlue v u p.val.symm g f hg hf⟩
  have ha : f ≫ M.family.space.hom = L.family.space.hom := by
    obtain ⟨t⟩ := realizationColimit P L u
    apply t.hom_ext
    intro i
    change u.u.app i ≫ f ≫ _ = u.u.app i ≫ _
    rw [← Category.assoc, hf, Category.assoc, v.over, p.property.1, u.over]
  refine ⟨⟨Over.isoMk a ha, ?_⟩, hf⟩
  apply (marking (L := L) (M := M) _).mpr
  obtain ⟨t⟩ := coverColimit C
  apply t.hom_ext
  intro i
  change C.j.app i ≫ red L ≫ f = C.j.app i ≫ red M
  unfold red
  rw [← Category.assoc, ← u.marked, ← v.marked, Category.assoc, hf,
    ← Category.assoc, p.property.2]

private lemma uniqueLocal {p q : P.Y ≅ Q.Y}
    (h : ∀ i, p.hom.app i ≫ v.u.app i = q.hom.app i ≫ v.u.app i) : p = q := by
  apply Iso.ext
  apply NatTrans.ext
  funext i
  have := v.immersions i
  exact (cancel_mono (v.u.app i)).mp (h i)

private lemma uniqueGlobal {f g : L ⟶ M}
    (h : ∀ i, u.u.app i ≫ f.val.hom.left = u.u.app i ≫ g.val.hom.left) : f = g := by
  apply Subtype.ext
  apply Iso.ext
  ext1
  obtain ⟨t⟩ := realizationColimit P L u
  exact t.hom_ext h

private lemma equivExists (u : Realization P L) (v : Realization Q M) :
    ∃ E : (L ⟶ M) ≃ LocalIso P Q, ∀ f i,
      u.u.app i ≫ f.val.hom.left = (E f).val.hom.app i ≫ v.u.app i := by
  choose F hF using restrictIsoExists u v
  choose G hG using glueIsoExists u v
  refine ⟨⟨F,G,?_,?_⟩, fun f i => (hF f i).symm⟩
  · intro f
    exact uniqueGlobal u (fun i => (hG (F f) i).trans (hF f i))
  · intro p
    apply Subtype.ext
    exact uniqueLocal v (fun i => (hF (G p) i).trans (hG p i))

theorem arrows : Specs.GeoVolumeTwo.MOD07Arrows.arrows.{u} := by
  intro I _ k _ A B X _ _ D e C
  choose E h using fun (P Q : LocalDiagram e C) (L M : Lift e D)
    (u : Realization P L) (v : Realization Q M) => equivExists u v
  refine ⟨E,h,?_⟩
  intro P Q R L M N u v w f g
  apply uniqueLocal w
  intro i
  rw [← h, Iso.trans_hom, NatTrans.comp_app, Category.assoc, ← h,
    ← Category.assoc, ← h]
  exact (Category.assoc _ _ _).symm

end GeoVolumeTwo.MOD07Descent
