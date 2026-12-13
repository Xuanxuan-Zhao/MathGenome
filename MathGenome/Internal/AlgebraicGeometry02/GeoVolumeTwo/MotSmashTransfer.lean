import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import Batteries.Tactic.OpenPrivate

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison
open MotMappingPointwise MotMappingPointwise.Border SSet SSet.HomotopyCategory
open private sectionsOfAdj from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
open private Products.preservesComp from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Transfer
variable {A B : SSet.{u+1}}
variable {L : A ⟶ B} {R : B ⟶ A}

/-- Both the adjunction unit over R and the identity of R live in the
full subcategory of universal arrows, which projects trivially over A. -/
lemma counit [A.Quasicategory] [B.Quasicategory] (h : Adj L R) (ff : Mot.Yoneda.fullyFaithful R) :
    NaturallyEquivalent (R ≫ L) (𝟙 B) := by
  obtain ⟨s,_,sp,st,_,_,loc,_⟩ := sectionsOfAdj h
  obtain ⟨i,ip,it,il⟩ := Frame.make 0 R R (𝟙 B) (still R) (stillEnd R 0)
    (by rw [Category.id_comp]; exact stillEnd R 1)
  let P (x : Vertex (Frame 0 R)) := ∀ y, Border.Local Frame.proj x y
  have hi (x : Vertex B) : P (i.app _ x) := by
    intro y
    apply Frame.localOfUniversal
    apply MotYonedaFree.identityUniversal R ff (i.app _ x)
    · have t : Frame.tip.app _ (i.app _ x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app it _) x
      rw [t]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app ip _) x
    · have t : Frame.proj.app _ (i.app _ x) = R.app _ x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app ip _) x
      rw [t,← stillVertex]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app il _) x
  have := Frame.inner 0 R
  let H := MotYonedaFree.fullPart _ P
  have tr := MotYonedaFree.localTrivial Frame.proj P (s.app _)
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app sp _) x) loc
    (fun _ y hx _ => hx y)
  let a := MotYonedaFree.intoPart (P := P) (R ≫ s) (fun x => loc (R.app _ x))
  let b := MotYonedaFree.intoPart (P := P) i hi
  have eq := MotYonedaFree.equivalentOver _ tr a b (by
    change (R ≫ s) ≫ Frame.proj = i ≫ Frame.proj
    rw [Category.assoc,sp,Category.comp_id,ip])
  have e := MotYonedaFree.whisker eq (𝟙 B) (H.ι ≫ Frame.tip)
  change NaturallyEquivalent (𝟙 B ≫ (R ≫ s) ≫ Frame.tip) (𝟙 B ≫ i ≫ Frame.tip) at e
  rwa [Category.id_comp,Category.id_comp,Category.assoc,st,it] at e

lemma transport [A.Quasicategory] [B.Quasicategory] {F G : A ⟶ B} (h : NaturallyEquivalent F G)
    (hf : Relations.Preserves.{u+1,u} F) : Relations.Preserves.{u+1,u} G := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨i⟩ := h
  obtain ⟨e,he⟩ := Pointwise.representative i.hom
  have hg : Good e.edge := by
    apply (good_iff e).mpr
    rw [he]
    infer_instance
  let d := Pointwise.flip A B 1 e.edge
  have m := diagZeroMono B
  have l : d ≫ src B = F := by
    apply (cancel_mono (diagonal Δ[0] B)).mp
    have z := flip_ends d 1
    unfold d at z
    rw [Equiv.symm_apply_apply,e.src_eq] at z
    exact (Category.assoc _ _ _).trans (z.symm.trans (MotYonedaFree.Transport.flipNamed F))
  have r : d ≫ tgt B = G := by
    apply (cancel_mono (diagonal Δ[0] B)).mp
    have z := flip_ends d 0
    unfold d at z
    rw [Equiv.symm_apply_apply,e.tgt_eq] at z
    exact (Category.assoc _ _ _).trans (z.symm.trans (MotYonedaFree.Transport.flipNamed G))
  refine Products.preservesOfEquivalence d l r (fun x => ?_) hf
  have w := eval_flip d x
  rw [show (Pointwise.flip A B 1).symm d = e.edge from Equiv.symm_apply_apply _ _] at w
  rw [readSimplex,← w]
  exact good_map _ hg

/-- Compute the lifted colimit in A. Its image and the image of the
original cocone under RL are both colimits of the same diagram. -/
lemma cancel [B.Quasicategory] (ha : HasSmallColimits.{u+1,u} A)
    (e : NaturallyEquivalent (R ≫ L) (𝟙 B))
    (hl : Relations.Preserves.{u+1,u} L) {G : B ⟶ B}
    (hg : Relations.Preserves.{u+1,u} (L ≫ G)) :
    Relations.Preserves.{u+1,u} G := by
  have hid : Relations.Preserves.{u+1,u} (𝟙 B) := by
    intro J _ f c h
    refine ⟨c,⟨rfl,?_⟩,h⟩
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    rfl
  have hrl : Relations.Preserves.{u+1,u} (R ≫ L) := transport ⟨e.some.symm⟩ hid
  have w := MotYonedaFree.whisker e (𝟙 B) G
  rw [Category.id_comp,Category.id_comp,Category.id_comp] at w
  apply transport w
  intro J hj f c hc
  obtain ⟨a,ua⟩ := ha J hj (f ≫ R)
  have b := (imageCocone_iff _ _ _).mp (hl J hj _ a ua)
  have d := (imageCocone_iff _ _ _).mp (hrl J hj f c hc)
  have k := (imageCocone_iff _ _ _).mp (hg J hj _ a ua)
  have comp {X : SSet.{u+1}} (L : X ⟶ B) (p : J ⟶ X) (v : Vertex (cocones p)) :
      (mapCocone p (L ≫ G)).app _ v =
        (mapCocone (p ≫ L) G).app _ ((mapCocone p L).app _ v) := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (act ((ihom J).map (L ≫ G))).app _ v.val.2 = _
    rw [Functor.map_comp,act,Functor.map_comp]
    rfl
  rw [comp] at k
  apply (imageCocone_iff _ _ _).mpr
  rw [comp]
  have : (cocones (f ≫ R ≫ L)).Quasicategory := pathsQuasi _ _
  have : (cocones ((f ≫ R ≫ L) ≫ G)).Quasicategory := pathsQuasi _ _
  exact MotCompact.Reflect.allInitial (mapCocone (f ≫ R ≫ L) G) _ _ b d k

open MotYonedaFree.Transport

lemma curryValue (s : B ⊗ B ⟶ B) (x : Vertex B) :
    (curry s).app _ x = Named (lift (𝟙 B) (SSet.const x) ≫ s) := by
  rw [← namedUnname ((curry s).app _ x)]
  apply congrArg Named
  unfold unname
  rw [← SSet.const_comp,uncurry_natural_left,uncurry_curry,← Category.assoc]
  rfl

lemma changeRight (s : B ⊗ B ⟶ B) {x y : Vertex B}
    (i : Nonempty (mk x ≅ mk y)) :
    NaturallyEquivalent (lift (𝟙 B) (SSet.const x) ≫ s)
      (lift (𝟙 B) (SSet.const y) ≫ s) := by
  unfold NaturallyEquivalent
  rw [← curryValue,← curryValue]
  exact MotYonedaFree.transportIso (curry s) i

lemma changeLeft (s : B ⊗ B ⟶ B) {x y : Vertex B}
    (i : Nonempty (mk x ≅ mk y)) :
    NaturallyEquivalent (lift (SSet.const x) (𝟙 B) ≫ s)
      (lift (SSet.const y) (𝟙 B) ≫ s) := by
  have h := changeRight (lift (snd B B) (fst B B) ≫ s) i
  simpa only [comp_lift_assoc,lift_snd,lift_fst] using h

end Transfer

open Transfer in
theorem smashTransfer : Expected.smashTransfer.{u} := by
  intro A B qa qb ha _ L R adj ff hl r s hr e x
  have w := Transfer.counit adj ff
  have i := MotYonedaFree.transportIso (Diagram.evaluate B x) w
  rw [MotYonedaFree.Contraction.evalNamed,MotYonedaFree.Contraction.evalNamed] at i
  let a := R.app _ x
  change Nonempty (mk (L.app _ a) ≅ mk x) at i
  constructor
  · apply transport (changeLeft s i)
    apply Transfer.cancel ha w hl
    have k := MotYonedaFree.whisker e (lift (SSet.const a) (𝟙 A)) (𝟙 B)
    rw [Category.comp_id,Category.comp_id,lift_map_assoc,SSet.const_comp,Category.id_comp] at k
    rw [comp_lift_assoc,comp_const,Category.comp_id]
    apply transport k
    rw [← Category.assoc]
    exact Products.preservesComp (hr a).1 hl
  · apply transport (changeRight s i)
    apply Transfer.cancel ha w hl
    have k := MotYonedaFree.whisker e (lift (𝟙 A) (SSet.const a)) (𝟙 B)
    rw [Category.comp_id,Category.comp_id,lift_map_assoc,SSet.const_comp,Category.id_comp] at k
    rw [comp_lift_assoc,comp_const,Category.comp_id]
    apply transport k
    rw [← Category.assoc]
    exact Products.preservesComp (hr a).2 hl

end GeoVolumeTwo.Mot.Based
