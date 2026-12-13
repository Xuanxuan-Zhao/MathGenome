import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionPresheaves
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYoneda
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.InversionPresheaves
open Mot Mot.Relations Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise SSet
variable {A B P D : SSet.{u+1}}
/- An equivalence preserves colimits. Apply the comparison test after
the inverse, where the composite is naturally equivalent to the identity. -/
namespace Transport
open MotRelations MotRelations.Param MotRelations.Transport
open MotRelationsCells.Transport (onMaps onMaps_forget equiv_of_good)
open MotRelationsCells.Param (flip_zero weak_iff)

def UnitIso (f : A ⟶ A) : Prop :=
  ∃ u : UnitData A, u.R = f ∧ ∀ x, Good (component u.H x)

lemma ofNat [A.Quasicategory] {f : A ⟶ A} (h : NaturallyEquivalent f (𝟙 A)) :
    UnitIso f := by
  obtain ⟨i⟩ := h
  obtain ⟨e,k⟩ := representative i.inv
  have he := (good_iff e).mpr (by rw [k]; exact ⟨i.hom,i.inv_hom_id,i.hom_inv_id⟩)
  let H := Pointwise.flip A A 1 e.edge
  have endEq (n : Fin 2) (g : A ⟶ A)
      (d : (Mapping A A).δ n e.edge = Named g) : H ≫ evalAt A 1 n.rev = g := by
    have := diagZeroMono A
    apply (cancel_mono (diagonal Δ[0] A)).mp
    rw [Category.assoc,← flip_ends,show (Pointwise.flip A A 1).symm H = e.edge from
      Equiv.symm_apply_apply _ _,d,flip_zero]
  refine ⟨⟨f,H,endEq 1 _ e.src_eq,endEq 0 _ e.tgt_eq⟩,rfl,?_⟩
  intro x
  have w := eval_flip H x
  rw [show (Pointwise.flip A A 1).symm H = e.edge from Equiv.symm_apply_apply _ _] at w
  have l := good_map (MappingCore.evaluate A x) he
  rw [w] at l
  exact l

lemma diagrams [A.Quasicategory] {f : A ⟶ A} (h : UnitIso f) (J : SSet.{u+1}) :
    UnitIso ((ihom J).map f) := by
  obtain ⟨u,rfl,k⟩ := h
  refine ⟨u.diagram J,rfl,fun a => ?_⟩
  apply detect
  intro j
  rw [u.diagram_point]
  exact k _

lemma sphere [A.Quasicategory] {f : A ⟶ A} (h : UnitIso f) (x y : Vertex A) :
    MotKan.SphereIso (onMaps f x y) := by
  obtain ⟨u,rfl,k⟩ := h
  rw [← u.t]
  exact via_unit u.H u.s x y (equiv_of_good _ (k x)) (equiv_of_good _ (k y))

lemma ff [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} {g : B ⟶ A}
    (a : UnitIso (f ≫ g)) (b : UnitIso (g ≫ f)) {T : SSet.{u+1}}
    {x y : Vertex A} {z w : Vertex B} (s : f.app _ x = z) (t : f.app _ y = w) :
    Function.Bijective (push (T := T) f s t) := by
  subst z w
  have l := sphere a x y
  have r := sphere b (f.app _ x) (f.app _ y)
  rw [onMaps_comp] at l r
  have := mappingKan x y
  have := mappingKan (f.app _ x) (f.app _ y)
  apply (weak_iff (onMaps f x y) (fun _ => push f rfl rfl)
    (fun _ v => (push_cls _ _ _ v (by rw [Category.assoc,onMaps_forget,
      Category.assoc])).symm)).mp
  exact (MotKan.weakIso _).mpr (cancel_middle _ _ _ l r)

lemma preserves [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (h : CategoricalEquivalence f) : Preserves.{u+1,u} f := by
  obtain ⟨g,ha,hb⟩ := h
  have a := ofNat ha
  have b := ofNat hb
  intro J _ d c hc
  let e := (mapCocone d f).app _ c
  let w := (mapCocone _ g).app _ e
  have im : Diagram.imageCocone g (d ≫ f) e w := ⟨rfl,rfl⟩
  have hw : IsColimit _ w := by
    obtain ⟨u,h,k⟩ := a
    have j := image_of_image f g (c := c) ⟨rfl,rfl⟩ im
    let v : UnitData A := ⟨f ≫ g,u.H,u.s,u.t.trans h⟩
    exact change_by_equivalence v k j hc
  have da := diagrams a J
  have db := diagrams b J
  rw [Functor.map_comp] at da db
  refine ⟨e,⟨rfl,rfl⟩,(colimit_iff _ e).mpr ?_⟩
  intro z T
  exact (bij_square _ _ _ _ (push_comparison (T := T) g im z) (ff b a _ _)
    (ff db da _ _)).mpr ((colimit_iff _ w).mp hw _ T)
end Transport

open MotYonedaFree
open MotRelationsRank MotRelationsRankUnion MotRelationsRankUnion.Section MotRelationsRankUnion.Sheets
open MotRelationsCells.Classes (toHom toHom_inj toHom_surj)
open SSet.HomotopyCategory

/-- Full inclusions reflect isomorphisms in the homotopy category of diagrams. -/
lemma reflectNat [A.Quasicategory] [B.Quasicategory] (i : A ⟶ B)
    (hi : MotRelationsTransfer.Full i) {f g : P ⟶ A}
    (e : NaturallyEquivalent (f ≫ i) (g ≫ i)) : NaturallyEquivalent f g := by
  have := MotRelationsTransfer.inclusion_mono hi
  let j := (ihom P).map i
  have : Mono j := MotRelations.Param.mono_diagrams
  have h : MotRelations.Classes.FullFamilies j :=
    MotRelations.Param.full_diagrams (fun v => MotRelationsTransfer.lift_family hi v)
  have : (Mapping P A).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (Mapping P B).Quasicategory := MotMappingCore.exponentials.2 _ _
  let F := mapHomotopyCategory j
  have bij (x y : Vertex (Mapping P A)) : Function.Bijective (fun a : mk x ⟶ mk y => F.map a) := by
    have := MotRelations.Classes.maps_iso h x y
    have := mappingKan x y
    have := mappingKan (j.app _ x) (j.app _ y)
    have k := (MotKan.anodyneIso (MotRelationsCells.Transport.onMaps j x y)
      (anodyneExtensions.of_isIso _)).1
    constructor
    · intro a b
      obtain ⟨a,rfl⟩ := toHom_surj a
      obtain ⟨b,rfl⟩ := toHom_surj b
      intro l
      exact congrArg toHom (k.1 (toHom_inj ((MotRelations.Classes.toHom_map j a).trans
        (l.trans (MotRelations.Classes.toHom_map j b).symm))))
    · intro a
      obtain ⟨b,rfl⟩ := toHom_surj (x := j.app _ x) (y := j.app _ y) a
      obtain ⟨a,rfl⟩ := k.2 b
      exact ⟨toHom a,(MotRelations.Classes.toHom_map j a).symm⟩
  unfold NaturallyEquivalent at e
  rw [← namedPost,← namedPost g] at e
  obtain ⟨l⟩ := e
  obtain ⟨a,ha⟩ := (bij (Named f) (Named g)).2 l.hom
  obtain ⟨b,hb⟩ := (bij (Named g) (Named f)).2 l.inv
  change F.map a = l.hom at ha
  change F.map b = l.inv at hb
  refine ⟨⟨a,b,(bij _ _).1 ?_,(bij _ _).1 ?_⟩⟩ <;>
    dsimp only <;> rw [F.map_comp,ha,hb,F.map_id]
  · exact l.hom_inv_id
  · exact l.inv_hom_id

/-- The full subcomplex used by the ordinary free cocompletion theorem. -/
abbrev L (A B : SSet.{u+1}) :=
  fullPart (Mapping A B) ReductionCompletion.preserves.{u,u+1}

def restrict (q : A ⟶ B) (hq : Preserves.{u+1,u} q) (P : SSet.{u+1}) :
    (L B P : SSet) ⟶ (L A P : SSet) :=
  intoPart ((L B P).ι ≫ (MonoidalClosed.pre q).app P) (by
    intro x
    have hx := onPart x
    change Preserves.{u+1,u} (MotYonedaFree.Transport.unname x.val) at hx
    change ReductionCompletion.preserves.{u,u+1} (((MonoidalClosed.pre q).app P).app _ x.val)
    rw [← MotYonedaFree.Transport.namedUnname x.val,namedPre]
    change Preserves.{u+1,u} (MotYonedaFree.Transport.unname (Named _))
    rw [MotYonedaFree.Transport.unnameNamed]
    exact MotRelations.preserves_comp _ _ hq hx)

lemma restrictUnit [P.Quasicategory] (q : A ⟶ B) (r : B ⟶ A)
    (hq : Preserves.{u+1,u} q) (hr : Preserves.{u+1,u} r)
    (h : NaturallyEquivalent (r ≫ q) (𝟙 B)) :
    NaturallyEquivalent (restrict q hq P ≫ restrict r hr P) (𝟙 _) := by
  have : (Mapping B P).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (L B P : SSet).Quasicategory := fullQuasi _
  apply reflectNat (L B P).ι
  · intro T f hf
    have k (x : Vertex T) : ReductionCompletion.preserves.{u,u+1} (f.app _ x) := by
      obtain ⟨z,hz⟩ := hf x
      rw [← hz]
      exact onPart z
    exact ⟨intoPart f k,rfl,fun g hg => (cancel_mono (L B P).ι).mp hg⟩
  · have e := whisker (preEquiv h P) (L B P).ι (𝟙 _)
    rw [Category.comp_id,Category.comp_id,pre_map,pre_id,NatTrans.comp_app,
      NatTrans.id_app,Category.comp_id] at e
    rw [Category.id_comp]
    exact e

lemma freeTransport [A.Quasicategory] [B.Quasicategory] {p : D ⟶ A}
    (hp : Yoneda.free.{u,u+1} p) {q : A ⟶ B} (hq : CategoricalEquivalence q) :
    Yoneda.free.{u,u+1} (p ≫ q) := by
  intro E _ col
  have a := Transport.preserves hq
  obtain ⟨r,l,k⟩ := hq
  have b := Transport.preserves (f := r) ⟨q,k,l⟩
  have e : CategoricalEquivalence (restrict q a E) :=
    ⟨restrict r b E,restrictUnit q r a b k,restrictUnit r q b a l⟩
  rw [pre_map,NatTrans.comp_app]
  have w := catComp e (hp E col)
  exact w

lemma changeFree {f g : A ⟶ B} (h : NaturallyEquivalent f g)
    (hg : Yoneda.free.{u,u+1} g) : Yoneda.free.{u,u+1} f := by
  intro E _ col
  let i := (L B E).ι
  have e := whisker (preEquiv h E) i (𝟙 _)
  rw [Category.comp_id,Category.comp_id] at e
  obtain ⟨r,l,k⟩ := hg E col
  have s := whisker e (𝟙 _) r
  have t := whisker e r (𝟙 _)
  simp only [Category.id_comp,Category.comp_id] at s t
  exact ⟨r,⟨s.some ≪≫ l.some⟩,⟨t.some ≪≫ k.some⟩⟩

def lowerIso (A : SSet.{u+1}) : raise.{u+1,u}.obj A ≅ A where
  hom := { app _ := ↾ULift.down }
  inv := { app _ := ↾ULift.up }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Remove the simultaneous universe lift on both sides of the Yoneda map. -/
lemma lowerFree [A.Quasicategory] (p : B ⟶ A)
    (h : Yoneda.free.{u,u+1} (raise.{u+1,u}.map p)) : Yoneda.free.{u,u+1} p := by
  have := (Change.up.{u+1,u} A).quasi
  have t := freeTransport h (Change.isoCategorical (lowerIso A))
  have w := freeComp (Change.isoCategorical (lowerIso B).symm) t
  exact w

lemma freeBase [B.Quasicategory] (s : Small.{u} B.N) (p : B ⟶ Yoneda.presheaves B)
    (a : Yoneda.represents p) (b : Yoneda.fullyFaithful p) (c : Yoneda.dense.{u,u+1} p) :
    Yoneda.free.{u,u+1} p := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Yoneda.presheaves B).Quasicategory := MotMappingCore.exponentials.2 _ _
  exact lowerFree p (MotYonedaFree.restriction.{u,u} B s p a b c)

/- Code finite diagrams in B, then assemble the chosen colimits over
finite subcomplexes. The comparison over the union needs only small
colimits in A, so it applies before accessibility has been established. -/
set_option maxHeartbeats 400000 in
lemma generate [A.Quasicategory] (col : HasSmallColimits.{u+1,u} A)
    (j : B ⟶ A) (sB : Small.{u} B.N)
    (small : ∀ x : Vertex B, ∀ y, SmallMapping.{u+1,u} (j.app _ x) y)
    (compact : ∀ x : Vertex B, Compact.{u+1,u} (j.app _ x))
    (gen : ∀ y : Vertex A, ∃ J : SSet.{u+1}, Small.{u} J.N ∧
      ∃ f : J ⟶ B, ∃ c, IsColimit (f ≫ j) c ∧ apex _ c = y) :
    Presentable.{u+1,u} A := by
  let κ := Cardinal.aleph0.{u}
  have reg : κ.IsRegular := Cardinal.isRegular_aleph0
  have loc (x y : Vertex A) : SmallMapping.{u+1,u} x y := by
    obtain ⟨J,s,f,c,hc,rfl⟩ := gen x
    exact colimit_source _ c hc y (small_sections s _ y (fun k => small (f.app _ k) y))
  obtain ⟨G,hG,get⟩ := Coding.small_family reg (Restriction.levels sB) j col
  let V := {x ∈ G | CompactAt κ x}
  have sv : Small.{u} V := small_of_injective
    (Set.inclusion_injective (show V ⊆ G from fun _ h => h.1))
  refine ⟨⟨κ,inferInstance,reg,fun K s _ => col K s,V,sv,
    fun x _ y _ => loc x y,fun _ h => h.2,?_⟩,col⟩
  intro y
  obtain ⟨J,s,f,c,hc,rfl⟩ := gen y
  choose d hd mem using fun t : Parts κ J =>
    get _ (stage_below reg t) ((stage t).ι ≫ f)
  have : Small.{u} (Parts κ J) := by unfold Parts; infer_instance
  obtain ⟨q,hq⟩ := coherent (f ≫ j) c d hc hd
  obtain ⟨g,α,b,hg,l,R,start⟩ := initialStrip (c := c) d q hq
  have sn : Small.{u} (nerve (Parts κ J)).N := small_nerve s
  refine ⟨_,sn,parts_filtered reg,g,?_,b,?_,l.tip.symm⟩
  · intro k
    rw [hg k]
    let t := k.obj 0
    exact ⟨mem t,MotFiltered.compactClosure κ reg A col _ (stage_below reg t)
      (((stage t).ι ≫ f) ≫ j) (fun a => compact _) (d t) (hd t)⟩
  · obtain ⟨b',hb'⟩ := col _ sn g
    exact MotRelationsRankUnion.compare _ c hc b b' hb' (fun z => Linked α z b')
      (Linked.descend reg l) (fun _ l' =>
        extendTrack (f := f ≫ j) d
          (show MotRelationsRankUnion.Expected.fillSquare.{u+1} from
            @MotRelationsRankUnion.System.fillSquare.{u+1}) l l' R hd start)

/-- Yoneda evaluation bounds components and all pointed homotopy groups. -/
lemma smallRep (p : B ⟶ Yoneda.presheaves B) (hp : Yoneda.represents p)
    (x : Vertex B) (y : Vertex (Yoneda.presheaves B)) :
    SmallMapping.{u+1,u} (p.app _ x) y := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Yoneda.presheaves B).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨pt,_,_,_,_,_,k⟩ := hp
  obtain ⟨e,_,r,_,_,h,_,_,_⟩ := k x y
  let X := Diagram.objectSpace ((Diagram.evaluate Spaces.{u} (opObjEquiv.symm x)).app _ y)
  have : X.KanComplex := (show X.KanComplex from
    (((Diagram.evaluate Spaces.{u} (opObjEquiv.symm x)).app _ y).ob 0).property)
  have := MotMappingEnriched.liftKan X
  have := mappingKan (p.app _ x) y
  apply bounded_source (e ≫ r) h
  apply Fillers.bounded_of_classes
  intro n a
  let Y := SSet.uliftFunctor.{u+1,u}.obj X
  have : Small.{u} (Y _⦋n⦌) := small_of_injective (f := fun z : Y _⦋n⦌ => z.down)
    (fun a b h => ULift.ext h)
  have : Small.{u} (Δ[n] ⟶ Y) := small_of_injective SSet.yonedaEquiv.injective
  have : Small.{u} (Fillers.Ext ∂Δ[n].ι a) := small_of_injective (f := fun z : Fillers.Ext ∂Δ[n].ι a => (z.val : Δ[n] ⟶ Y)) Subtype.val_injective
  exact small_of_surjective (Quot.mk_surjective (r := @Fillers.Rel _ _ _ ∂Δ[n].ι a))

abbrev Same (x y : Vertex A) := Nonempty (mk x ≅ mk y)

lemma atVertexIso {f g : A ⟶ B} (h : NaturallyEquivalent f g) (x : Vertex A) :
    Same (f.app _ x) (g.app _ x) := by
  have e := transportIso (Diagram.evaluate B x) (x := Named f) (y := Named g) h
  rwa [MotRelationsCells.Families.evaluate_named,MotRelationsCells.Families.evaluate_named] at e

open MotRelationsCells.Classes (encode encode_end read_encode)

/-- Realize the specified apex exactly by lifting an equivalence of apices. -/
lemma moveApex [A.Quasicategory] {f : B ⟶ A} (c : Vertex (cocones f)) (hc : IsColimit f c)
    (y : Vertex A) (h : Same (apex f c) y) :
    ∃ d, IsColimit f d ∧ apex f d = y := by
  obtain ⟨i⟩ := h
  obtain ⟨e,he⟩ := representative i.hom
  change Edge (apex f c) y at e
  have good := (good_iff e).mpr (by erw [he]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  let X := paths (SSet.const (Named f)) (diagonal B A)
  change Vertex X at c
  let p := base (SSet.const (Named f)) (diagonal B A)
  have : X.Quasicategory := pathsQuasi _ _
  have : (Mapping B A).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨z,s,t⟩ := MotYoneda.DensityTransport.targetLeft (diagonal B A) (Named f)
    (SSet.const (X := pt) c) (encode e.edge)
    (by rw [const_comp,(encode_end e).1]; rfl)
  let d : Vertex X := (z ≫ tgt X).app (Opposite.op ⦋0⦌) (PUnit.unit : Vertex pt)
  have dt : z ≫ tgt _ = SSet.const d := (MotRelationsCells.Classes.decode_const _).symm
  refine ⟨d,moveInitial (C := X) z s dt ?_ hc,?_⟩
  · apply pathsGood
    change Good (p.app _ (readSimplex z))
    rw [← readAct,show z ≫ act p = _ from t]
    change Good (MotRelationsCells.Classes.readSimplex (encode e.edge))
    rwa [read_encode]
  · have k : SSet.const (X := pt) (p.app _ d) = SSet.const y := by
      rw [← const_comp,← dt,tgt,← ev,t]
      exact (encode_end e).2
    have l := ConcreteCategory.congr_hom (NatTrans.congr_app k (Opposite.op ⦋0⦌)) (PUnit.unit : Vertex pt)
    rw [constVertex,constVertex] at l
    exact l

open MotYonedaFree.Restriction

lemma universalOfIso [A.Quasicategory] [B.Quasicategory] (r : A ⟶ B)
    (hr : CategoricalEquivalence r) (x : Vertex A) (y : Vertex B) (h : Same y (r.app _ x)) :
    ∃ η, UniversalElement r y η x := by
  obtain ⟨i⟩ := h
  obtain ⟨a,ha⟩ := representative i.hom
  change Edge y (r.app _ x) at a
  have good := (good_iff a).mpr (by erw [ha]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  refine ⟨Named (SSet.yonedaEquiv.symm a.edge),?_⟩
  intro z
  have k := (MotRelationsCells.Transport.good_iff_orthogonal a.edge).mp good (r.app _ z)
  unfold CellTests.Orthogonal at k
  rw [a.src_eq,a.tgt_eq] at k
  obtain ⟨p,⟨t,l,m,n⟩,hp⟩ := k
  obtain ⟨b,w,hb⟩ := MotYonedaFree.Transport.fullyFaithfulOfCategorical hr x z
  have := mappingKan x z
  have := mappingKan (r.app _ x) (r.app _ z)
  have := mappingKan y (r.app _ z)
  refine ⟨b ≫ p,b ≫ t,MotYoneda.Points.weakComp hb hp,?_,?_,?_⟩
  · rw [Category.assoc,l,comp_const]
  · rw [Category.assoc,m]; exact w
  · rw [Category.assoc,n,Category.assoc]

/-- Transfer both mapping tests through the universal element of an inverse
equivalence. The total-space comparison supplies the filtered colimit test. -/
lemma transportRep [A.Quasicategory] [B.Quasicategory] (r : A ⟶ B)
    (hr : CategoricalEquivalence r) (x : Vertex A) (y : Vertex B) (h : Same y (r.app _ x))
    (sm : ∀ z, SmallMapping.{u+1,u} y z) (cp : Compact.{u+1,u} y) :
    (∀ z, SmallMapping.{u+1,u} x z) ∧ Compact.{u+1,u} x := by
  obtain ⟨η,k⟩ := universalOfIso r hr x y h
  constructor
  · intro z
    obtain ⟨e,_,he,_⟩ := k z
    have := mappingKan x z
    have := mappingKan y (r.app _ z)
    exact bounded_source e he (sm _)
  · intro J sj fj f c hc
    obtain ⟨s,t⟩ := universalEnds _ _ _ k
    obtain ⟨D⟩ := evaluationData _ _ _ _ f s t
    have w := Descent.totalComparison _ _ _ _ D.total D.over (evaluationFibers _ _ _ k D)
    obtain ⟨e,z,he,l,a,m⟩ := k c.val.1
    obtain ⟨d,hd,hd'⟩ := Transport.preserves hr J sj f c hc
    exact transfer _ _ _ D w e z he l a m d hd (cp J sj fj _ d hd')

lemma repData [A.Quasicategory] (s : Small.{u} B.N)
    (p : B ⟶ Yoneda.presheaves B) (hp : Yoneda.represents p)
    (q : Yoneda.presheaves B ⟶ A) (hq : CategoricalEquivalence q) (x : Vertex B) :
    (∀ z, SmallMapping.{u+1,u} ((p ≫ q).app _ x) z) ∧ Compact.{u+1,u} ((p ≫ q).app _ x) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Yoneda.presheaves B).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := (Change.up.{u+1,u} (Yoneda.presheaves B)).quasi
  let i := lowerIso (Yoneda.presheaves B)
  let y := i.inv.app _ (p.app _ x)
  have sm (z : Vertex (raise.{u+1,u}.obj (Yoneda.presheaves B))) :
      SmallMapping.{u+1,u} y z := by
    have := mappingKan y z
    have := mappingKan (i.hom.app _ y) (i.hom.app _ z)
    exact bounded_source _ (MotYonedaFree.Transport.faithful (Change.isoCategorical i) y z)
      (smallRep p hp x _)
  have cp : Compact.{u+1,u} y := by
    intro J sj _ f c hc
    let a := (lowerIso (fullImage p : SSet)).inv.app _ ((factorImage p).app _ x)
    exact preservesRepresentable.{u,u} Descent.totalComparison pointPreservation s p hp sj f c hc a
  obtain ⟨r,l,k⟩ := hq
  have er : CategoricalEquivalence r := ⟨q,k,l⟩
  have e := atVertexIso l (p.app _ x)
  exact transportRep (r ≫ i.inv) (catComp er (Change.isoCategorical i.symm)) _ y
    (transportIso i.inv (x := p.app _ x) (y := (q ≫ r).app _ (p.app _ x))
      ⟨e.some.symm⟩) sm cp

theorem presheaves : Expected.presheaves.{u} := by
  intro B H _ _ s col p a b c q hq h hh
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Yoneda.presheaves B).Quasicategory := MotMappingCore.exponentials.2 _ _
  refine ⟨?_,changeFree hh (freeTransport (freeBase s p a b c) hq)⟩
  have data := repData s p a q hq
  refine generate col (p ≫ q) s (fun x => (data x).1) (fun x => (data x).2) ?_
  intro y
  have pr := Transport.preserves hq
  obtain ⟨r,_,k⟩ := hq
  obtain ⟨J,sj,_,t,_,d,hd,_,hc⟩ := c (r.app _ y)
  obtain ⟨e,he,ce⟩ := pr J sj _ d hc
  refine ⟨J,sj,t ≫ first _ _,moveApex e ce y ?_⟩
  have w : apex _ e = (r ≫ q).app _ y := he.1.trans (congrArg (q.app _) hd)
  rw [w]
  exact atVertexIso k y

end GeoVolumeTwo.Mot.InversionPresheaves
