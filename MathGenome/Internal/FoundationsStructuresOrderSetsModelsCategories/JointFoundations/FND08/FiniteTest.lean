import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.HornStages
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanTestLaws
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiniteTest
import Batteries.Tactic.OpenPrivate

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
open Specs.JointFoundations.FND08.HornStages
noncomputable section
namespace JointFoundations.FND08
universe u
open KanProof TestProof
open private trivialRestrict test_of_trivial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.HornStages
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

private lemma descendVertex {X Y U V : SSet.{u}} (q : X ⟶ Y) (r : U ⟶ V)
    (a : X ⟶ U) (b : Y ⟶ V) (w : q ≫ b = a ≫ r)
    (ha : SimplicialHomotopyEquivalence a) (hb : SimplicialHomotopyEquivalence b)
    (hq : IsKanFibration q) (y : Y _⦋0⦌) (x : U _⦋0⦌) (e : r.app _ x = b.app _ y) :
    ∃ z, q.app _ z = y := by
  obtain ⟨v,hv⟩ := (bij ha).2 (π₀.mk x)
  obtain ⟨z,rfl⟩ := v.mk_surjective
  apply (transport q hq (q.app _ z) y ?_).mp ⟨z,rfl⟩
  apply (bij hb).1
  rw [mapπ₀_mk,mapπ₀_mk,← e,← NatTrans.comp_app_apply,w,NatTrans.comp_app_apply]
  exact congrArg (mapπ₀ r) hv

private lemma vertex_ext {P A V W : SSet.{u}} {l : P ⟶ A} {r : P ⟶ V}
    {f : A ⟶ W} {q : V ⟶ W} (h : IsPullback l r f q) (x y : P _⦋0⦌)
    (a : l.app _ x = l.app _ y) (b : r.app _ x = r.app _ y) : x = y := by
  apply yonedaEquiv.symm.injective
  apply h.hom_ext
  · rw [yonedaEquiv_symm_comp,yonedaEquiv_symm_comp,a]
  · rw [yonedaEquiv_symm_comp,yonedaEquiv_symm_comp,b]


private lemma descendSquare {P A V W P' A' V' W' T T' : SSet.{u}}
    [KanComplex A] [KanComplex V] [KanComplex W]
    [KanComplex A'] [KanComplex V'] [KanComplex W']
    {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    {l' : P' ⟶ A'} {r' : P' ⟶ V'} {f' : A' ⟶ W'} {q' : V' ⟶ W'}
    (h : IsPullback l r f q) (h' : IsPullback l' r' f' q')
    (hq : IsKanFibration q) (hq' : IsKanFibration q')
    (a : A ⟶ A') (v : V ⟶ V') (w : W ⟶ W') (d : T ⟶ T')
    (ef : f ≫ w = a ≫ f') (eq : q ≫ w = v ≫ q')
    (ha : SimplicialHomotopyEquivalence a) (hv : SimplicialHomotopyEquivalence v)
    (hw : SimplicialHomotopyEquivalence w) (hd : SimplicialHomotopyEquivalence d)
    (m : T ⟶ P) (m' : T' ⟶ P') (hm : IsKanFibration m)
    (u : T ⟶ A) (z : T ⟶ V) (u' : T' ⟶ A') (z' : T' ⟶ V')
    (hu : m ≫ l = u) (hz : m ≫ r = z) (hu' : m' ≫ l' = u') (hz' : m' ≫ r' = z')
    (eu : u ≫ a = d ≫ u') (ez : z ≫ v = d ≫ z')
    (s : A _⦋0⦌) (t : V _⦋0⦌) (x : T' _⦋0⦌) (e : f.app _ s = q.app _ t)
    (es : u'.app _ x = a.app _ s) (et : z'.app _ x = v.app _ t) :
    ∃ y, u.app _ y = s ∧ z.app _ y = t := by
  have he : (l ≫ a) ≫ f' = (r ≫ v) ≫ q' := by
    rw [Category.assoc,Category.assoc,← ef,← eq,← Category.assoc,h.w,Category.assoc]
  let b := h'.lift _ _ he
  have bl : b ≫ l' = l ≫ a := h'.lift_fst _ _ _
  have br : b ≫ r' = r ≫ v := h'.lift_snd _ _ _
  have hb := kanPullbackEquivalence h h' hq hq' a v w b ef eq bl br ha hv hw
  have eb : m ≫ b = d ≫ m' := by
    apply h'.hom_ext
    · rw [Category.assoc,bl,← Category.assoc,hu,eu,Category.assoc,hu']
    · rw [Category.assoc,br,← Category.assoc,hz,ez,Category.assoc,hz']
  obtain ⟨y,yl,yr⟩ := vertexLift h s t e
  have ex : m'.app _ x = b.app _ y := by
    apply vertex_ext h'
    · rw [← NatTrans.comp_app_apply,hu',← NatTrans.comp_app_apply,bl,NatTrans.comp_app_apply,yl,es]
    · rw [← NatTrans.comp_app_apply,hz',← NatTrans.comp_app_apply,br,NatTrans.comp_app_apply,yr,et]
  obtain ⟨k,rfl⟩ := descendVertex m m' d b eb hd hb hm y x ex
  subst u z
  exact ⟨k,yl,yr⟩

theorem changeOfPair : Specs.JointFoundations.FND08.changeOfPair.{u} := by
  intro C D C' D' X B _ _ j _ j' _ a b p s t w ha hb hp e hg
  obtain ⟨g,hg,kg⟩ := hg
  let m := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let n := Functor.PullbackObjObj.ofHasPullback internalHom j' p
  obtain ⟨x,hx,kx⟩ := descendSquare
    (A := (ihom C).obj X) (V := (ihom D).obj B) (W := (ihom C).obj B)
    (A' := (ihom C').obj X) (V' := (ihom D').obj B) (W' := (ihom C').obj B)
    (T := (ihom D).obj X) (T' := (ihom D').obj X)
    m.isPullback n.isPullback (kanRestriction j B) (kanRestriction j' B)
    ((pre a).app X) ((pre b).app B) ((pre a).app B) ((pre b).app X)
    ((pre a).naturality p) (square w B)
    ((test _).1 ha X inferInstance) ((test _).1 hb B inferInstance)
    ((test _).1 ha B inferInstance) ((test _).1 hb X inferInstance)
    m.π n.π (kanRelativeExponential j p hp m)
    ((pre j).app X) ((ihom D).map p) ((pre j').app X) ((ihom D').map p)
    m.π_fst m.π_snd n.π_fst n.π_snd (square w X) ((pre b).naturality p)
    (encode s) (encode t) (encode g)
    (by erw [← encode_comp,← encode_pre,e]; rfl)
    (by rw [← encode_pre,← encode_pre,hg])
    (by rw [← encode_comp,← encode_pre,kg])
  refine ⟨decode x,?_,?_⟩
  · have eq : encode (j ≫ decode x) = encode s := by rw [encode_pre,encode_decode,hx]
    simpa only [decode_encode] using congrArg decode eq
  · have eq : encode (decode x ≫ p) = encode t := by rw [encode_comp,encode_decode,kx]
    simpa only [decode_encode] using congrArg decode eq

private lemma retained {A B : SSet.{u}} (f : A ⟶ B) {U V : (Z f).Subcomplex}
    (h : Relation.ReflTransGen (Retain f) U V) :
    ∃ e : U ≤ V, anodyneExtensions (Subcomplex.homOfLE e) := by
  induction h with
  | refl => exact ⟨le_rfl, anodyneExtensions.of_isIso (𝟙 _)⟩
  | tail _ step ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨n,x,k,a,b,_,po⟩ := step
    have hk : anodyneExtensions (Subcomplex.homOfLE k) :=
      anodyneExtensions.of_isPushout po (anodyneExtensions.horn_ι x.i.2)
    exact ⟨e.trans k, anodyneExtensions.comp_mem _ _ he hk⟩

private lemma finitePushout {X Y T : SSet.{u}} [X.Finite] [Y.Finite] [T.Finite]
    (a : T ⟶ X) (b : T ⟶ Y) : (pushout a b).Finite := by
  apply finite_of_isColimit (pushoutIsPushout a b)
  rintro (_ | _ | _) <;> dsimp <;> infer_instance

theorem finiteTest : Specs.JointFoundations.FND08.finiteTest.{u} := by
  intro A B f hB p fac hp testFinite
  obtain ⟨monoInc,_,hZ,_,hi,support⟩ := hornStages f hB
  have mi : Mono (i f) := monoInc 0
  have tr : IsTrivialKanFibration p := by
    intro n
    constructor
    intro l r sq
    obtain ⟨C,D,hC,hD,hle,chain⟩ := support (Subcomplex.range l) inferInstance
    obtain ⟨k,hk⟩ := retained f chain
    let a := Subcomplex.toRange (C.ι ≫ i f) ≫ Subcomplex.homOfLE k
    have ha : a ≫ D.ι = C.ι ≫ i f := rfl
    have wa : KanTest a := by
      have han : anodyneExtensions a := anodyneExtensions.comp_mem _ _
        (anodyneExtensions.of_isIso (Subcomplex.toRange (C.ι ≫ i f))) hk
      exact fun L hL => test_of_trivial _ (trivialRestrict a han L)
    let d := Subcomplex.lift l hle
    let j := BoundaryInclusion.{u} n
    let v := pushout.inl d j
    let w := pushout.inr d j
    have mv : Mono v := (MorphismProperty.monomorphisms SSet).of_isPushout
      (IsPushout.of_hasPushout d j) (inferInstanceAs (Mono j))
    have ft := finitePushout d j
    have comm : d ≫ D.ι ≫ p = j ≫ r := by
      rw [← Category.assoc,Subcomplex.lift_ι]
      exact sq.w
    let t := pushout.desc _ _ comm
    have vt : v ≫ t = D.ι ≫ p := pushout.inl_desc _ _ _
    have wt : w ≫ t = r := pushout.inr_desc _ _ _
    obtain ⟨g,hg,kg⟩ := testFinite (a ≫ v) C.ι t (by
      rw [Category.assoc,vt,← Category.assoc,ha,Category.assoc,fac])
    obtain ⟨y,hy,ky⟩ := changeOfPair v (a ≫ v) a (𝟙 _) p D.ι t
      (Category.comp_id _).symm wa (kanTestOfHomotopyEquivalence _ (TestProof.iso (Iso.refl _)))
      hp vt.symm ⟨g,hg.trans ha.symm,kg.trans (Category.id_comp _).symm⟩
    refine ⟨⟨⟨w ≫ y,?_,?_⟩⟩⟩
    · change j ≫ w ≫ y = l
      rw [← Category.assoc,show j ≫ w = d ≫ v from (pushout.condition).symm,
        Category.assoc,hy,Subcomplex.lift_ι]
    · rw [Category.assoc,ky,wt]
  have he := test_of_trivial p tr
  exact ⟨tr,he,fac ▸ (kanTestTwoOfThree (i f) p).1 hi (kanTestOfHomotopyEquivalence p he)⟩

end JointFoundations.FND08
