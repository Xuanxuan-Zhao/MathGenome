import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaAffineGlue

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Continuity
universe u v w
noncomputable section
namespace GeoVolumeTwo.EtaAffineGlue

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev basis (U : Scheme.{u}) := (Scheme.AffineEtale.Spec U).op
abbrev assemble (U : Scheme.{u}) :=
  presheafToSheaf (Scheme.AffineEtale.topology U) AddCommGrpCat.{u} ⋙
    Functor.inv ((Scheme.AffineEtale.Spec U).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Scheme.AffineEtale.topology U) U.smallEtaleTopology)

def compare (U : Scheme.{u}) :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (basis U) ⋙ assemble U ≅
      presheafToSheaf U.smallEtaleTopology AddCommGrpCat.{u} :=
  Adjunction.leftAdjointUniq (Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence
    (Scheme.AffineEtale.topology U) U.smallEtaleTopology (Scheme.AffineEtale.Spec U)
      AddCommGrpCat.{u}) (sheafificationAdjunction _ _)

/-- A pointwise colimit on affine étale objects gives a colimit after sheafification. -/
theorem result : Specs.GeoVolumeTwo.EtaAffineGlue.result.{u} := by
  intro U I _ V L f l h
  -- The diagram laws are only needed after restricting to the basis.
  let D : Iᵒᵖ ⥤ U.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u} := {
    obj := fun i => basis U ⋙ V i.unop
    map := fun r => Functor.whiskerLeft (basis U) (f r.unop)
    map_id := fun i => NatTrans.ext (funext fun X => (h X.unop).1 i.unop)
    map_comp := fun r s => NatTrans.ext (funext fun X => (h X.unop).2.1 r.unop s.unop) }
  let t : Cocone D := {
    pt := basis U ⋙ L
    ι := { app := fun i => Functor.whiskerLeft (basis U) (l i.unop)
           naturality := fun i j r => by
             erw [Functor.const_obj_map, Category.comp_id]
             exact NatTrans.ext (funext fun X => (h X.unop).2.2.1 r.unop) } }
  have ht : Nonempty (IsColimit t) := by
    refine ⟨evaluationJointlyReflectsColimits t (fun X => ?_)⟩
    let c := ((evaluation _ AddCommGrpCat.{u}).obj X).mapCocone t
    have desc (z : Cocone (D ⋙ (evaluation _ _).obj X)) :
        ∃! a : c.pt ⟶ z.pt, ∀ i, c.ι.app i ≫ a = z.ι.app i :=
      by
        obtain ⟨a,ha,hu⟩ := (h X.unop).2.2.2 z.pt (fun i => z.ι.app (op i)) (fun r => z.w r.op)
        exact ⟨a,fun i => ha i.unop,fun b hb => hu b (fun i => hb (op i))⟩
    exact ⟨fun z => (desc z).choose, fun z => (desc z).choose_spec.1,
      fun z _ hz => (desc z).choose_spec.2 _ hz⟩
  exact ⟨D ⋙ assemble U, (assemble U).mapCocone t, fun i => (compare U).app (V i),
    (compare U).app L, ⟨isColimitOfPreserves (assemble U) ht.some⟩,
    fun r => ((compare U).hom.naturality (f r)).symm,
    fun i => ((compare U).hom.naturality (l i)).symm⟩

lemma paste {C : Type w} [Category.{v} C] {A B X Y L M : C}
    {a : A ⟶ B} {b : X ⟶ Y} {f : L ⟶ M}
    {e : A ≅ X} {z : B ≅ Y} {i : X ≅ L} {j : Y ≅ M}
    (h : e.hom ≫ b = a ≫ z.hom) (k : b ≫ j.hom = i.hom ≫ f) :
    (e ≪≫ i).hom ≫ f = a ≫ (z ≪≫ j).hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← k, ← Category.assoc, h, Category.assoc]

end GeoVolumeTwo.EtaAffineGlue
