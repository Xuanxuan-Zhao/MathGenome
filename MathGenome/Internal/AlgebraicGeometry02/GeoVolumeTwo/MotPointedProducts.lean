import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactReflection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border MotKan SSet
open MotCompact MotCompact.Sections MotCompact.Reflect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A C D T J : SSet.{u+1}}

private lemma weakAt {p : A ⟶ C} {x y : Vertex A} (h : Border.Local p x y) :
    ∃ e : mappingSpace x y ⟶ mappingSpace (p.app _ x) (p.app _ y),
      e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p ∧ Mot.WeakEquivalence e := by
  let e : mappingSpace x y ⟶ mappingSpace (p.app _ x) (p.app _ y) :=
    mapPaths (𝟙 _) p (by rw [comp_const,SSet.const_comp]) (by rw [comp_const,SSet.const_comp])
  have he : e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p := rfl
  refine ⟨e,he,(Tests.weak _).mp (Tests.trivial _ ((MotKan.boundary _).mp ?_))⟩
  intro n
  constructor
  intro f g sq
  obtain ⟨d,s,t,l,r⟩ := h (∂Δ[n]) (f ≫ forgetEndpoints _ _) (g ≫ forgetEndpoints _ _)
    (mem f).1 (mem f).2 (mem g).1 (mem g).2
    (by rw [Category.assoc,← he,← Category.assoc,sq.w,Category.assoc])
  refine ⟨⟨restrictTo d s t,mapExt l,mapExt ?_⟩⟩
  rw [Category.assoc,he,← Category.assoc]
  exact r

variable [A.Quasicategory] [C.Quasicategory]

/-- Only the pairs from diagram vertices to the test object matter. -/
private lemma diagramAt (p : A ⟶ C) (f : J ⟶ A) (x : Vertex A)
    (h : ∀ j : Vertex J, Border.Local p (f.app _ j) x) :
    ∃ e : Maps x f ⟶ Maps (p.app _ x) (f ≫ p),
      e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act ((ihom J).map p) ∧
      Mot.WeakEquivalence e := by
  let q : Out x f ⟶ Out (p.app _ x) (f ≫ p) :=
    mapPaths (𝟙 J) p (by rw [Category.id_comp]) (by rw [comp_const,SSet.const_comp])
  have ho : q ≫ over _ _ = over x f := rfl
  have ha : q ≫ Sections.arrow _ _ = Sections.arrow x f ≫ act p := rfl
  obtain ⟨e,he⟩ := roll _ _ (unroll x f (𝟙 _) ≫ q)
    (by rw [Category.assoc,ho,unrollOver])
  have leg := congrArg (· ≫ Sections.arrow _ _) he
  rw [unrollArrow,Category.assoc,ha,← Category.assoc,unrollArrow,Category.id_comp,
    ← swapRight] at leg
  refine ⟨e,swapInj leg,sectionWeak _ _ _ _ q ho (fiberTestOfWeak _ _ _ _ q ?_) e ?_⟩
  · intro j
    obtain ⟨m,k,w⟩ := weakAt (h j)
    refine ⟨m,over_ext ?_ ?_,w⟩
    · change _ ≫ over _ _ = _ ≫ over _ _
      rw [Category.assoc,ho,inclOver,Category.assoc,inclOver,comp_const]
    · change _ ≫ Sections.arrow _ _ = _ ≫ Sections.arrow _ _
      rw [Category.assoc,ha,← Category.assoc,inclArrow,Category.assoc,inclArrow]; exact k.symm
  · intro T a
    rw [unrollPre,he,← Category.assoc,← unrollPre,Category.comp_id]

private lemma bestAt (p : A ⟶ C) (f : J ⟶ A) (c : Vertex (cocones f)) (y : Vertex A)
    (h : Border.Local p (apex f c) y) (hj : ∀ j : Vertex J, Border.Local p (f.app _ j) y) :
    Best f (apex f c) y c.val.2 ↔ Best (f ≫ p) (p.app _ (apex f c)) (p.app _ y)
      ((act ((ihom J).map p)).app _ c.val.2) := by
  obtain ⟨m,hm,wm⟩ := weakAt h
  obtain ⟨q,hq,wq⟩ := diagramAt p f y hj
  constructor
  · rintro ⟨e,b,we,l,r,k⟩
    obtain ⟨d,t,s,u,v⟩ := solve (f ≫ p) ((mapCocone f p).app _ c) (p.app _ y)
    refine ⟨d,t,?_,s,u,v⟩
    rw [← Tests.weak,← Tests.cancelLeft m d ((Tests.weak _).mpr wm),Tests.weak]
    apply weakRelated (b := e ≫ q) _ ((Tests.weak _).mp ((Tests.cancelRight _ _
      ((Tests.weak _).mpr wq)).mpr ((Tests.weak _).mpr we)))
    apply same (m ≫ t) (b ≫ (ihom Δ[2]).map ((ihom J).map p))
    · rw [Category.assoc,v,Category.assoc]
    · rw [facePost,k,Category.assoc,Category.assoc,hq]
    · erw [Category.assoc m,u,← Category.assoc m,hm,facePost,r,Category.assoc,Category.assoc,
        act,act,act,act,← Functor.map_comp,← Functor.map_comp,diagNat]
    · rw [Category.assoc,s,comp_const,facePost,l,SSet.const_comp]; rfl
  · rintro ⟨d,t,wd,s,u,v⟩
    obtain ⟨e,b,l,r,k⟩ := solve f c y
    refine ⟨e,b,?_,l,r,k⟩
    rw [← Tests.weak,← Tests.cancelRight e q ((Tests.weak _).mpr wq),Tests.weak]
    apply weakRelated (b := m ≫ d) _ ((Tests.weak _).mp ((Tests.cancelLeft _ _
      ((Tests.weak _).mpr wm)).mpr ((Tests.weak _).mpr wd)))
    apply same (b ≫ (ihom Δ[2]).map ((ihom J).map p)) (m ≫ t)
    · rw [facePost,k,Category.assoc,Category.assoc,hq]
    · rw [Category.assoc,v,Category.assoc]
    · rw [facePost,r,Category.assoc m,u,← Category.assoc m,hm,Category.assoc,Category.assoc,
        act,act,act,act,← Functor.map_comp,← Functor.map_comp,diagNat]
    · rw [facePost,l,SSet.const_comp,Category.assoc,s,comp_const]

open Mot.MappingUniversal.Square

omit [C.Quasicategory] in
/-- At a target identity arrow the tip projection is locally trivial.
Fill the triangle on the given side first, then cancel the identity. -/
private lemma tipLocal {R : C ⟶ A} (a b : Vertex (Frame 0 R))
    (hb : Frame.line.app _ b = frozen Δ[1] (R.app _ (Frame.tip.app _ b))) :
    Border.Local Frame.tip a b := by
  intro T U e d s t l r w
  let W := e ≫ act Frame.line
  have ws : W ≫ src (Arr A) = SSet.const (Frame.line.app _ a) := by
    unfold W; rw [src,ev,s,SSet.const_comp]
  have wt : W ≫ tgt (Arr A) = SSet.const (Frame.line.app _ b) := by
    unfold W; rw [tgt,ev,t,SSet.const_comp]
  have wr : W ≫ act (tgt A) = U.ι ≫ d ≫ act R := by
    rw [← Category.assoc,← w]; exact (Frame.arrowSides e).2
  let m := SSet.const (X := T) (Frame.line.app _ a)
  let n := SSet.const (X := T) (Frame.line.app _ b)
  have ends (z : Vertex (Frame 0 R)) :
      SSet.const (X := T) (Frame.line.app _ z) ≫ src A = SSet.const (Frame.proj.app _ z) ∧
      SSet.const (X := T) (Frame.line.app _ z) ≫ tgt A = SSet.const (Frame.tip.app _ z) ≫ R := by
    have h := Frame.sides (SSet.const (X := T) z)
    simp only [SSet.const_comp] at h ⊢
    exact h
  have good : Good ((Pointwise.flip T A 1).symm n) := by
    have eq : n = still (𝟙 T) ≫ act (SSet.const (R.app _ (Frame.tip.app _ b))) := by
      unfold n
      rw [hb]
      apply uncurry_injective
      rw [frozenEq,act,uncurry_natural_right,SSet.comp_const]
    rw [eq]
    exact fixedGood _ _
  obtain ⟨u,u₂,u₀,iu⟩ := liftSpine U.ι m (d ≫ act R) (tri W 0)
    (by rw [src,ev,l]; exact (ends a).2)
    (by rw [bottom,ws,SSet.comp_const]) ((right W).trans wr)
  obtain ⟨v,v₀,v₁,iv⟩ := liftRight U.ι n (u ≫ edgeRestriction A 1) (tri W 1)
    (by rw [(faceEnds u).2.1,u₀,tgt,ev,r]; exact (ends b).2) good
    (by rw [top,wt,SSet.comp_const]) (by rw [← Category.assoc,iu,seam])
  obtain ⟨z,j,k⟩ := Square.glue u v v₁.symm
  have iz : U.ι ≫ z = W := by
    apply Square.ext <;> rw [triPre]
    · rw [j,iu]
    · rw [k,iv]
  obtain ⟨g,gp,gt,gl⟩ := Frame.arrowMake 0 R (z ≫ act (src A)) d z rfl
    (by change z ≫ act (tgt A) = _; rw [← right,j,u₀])
  have endG (i : Fin 2) (x : Vertex (Frame 0 R))
      (hd : d ≫ evalAt C 1 i = SSet.const (Frame.tip.app _ x))
      (hz : z ≫ evalAt (Arr A) 1 i = SSet.const (Frame.line.app _ x)) :
      g ≫ evalAt _ 1 i = SSet.const x := by
    apply Frame.ext
    · rw [← ev,gp,ev,hz,(ends x).1,SSet.const_comp]
    · rw [← ev,gt,hd,SSet.const_comp]
    · rw [← ev,gl,hz,SSet.const_comp]
  refine ⟨g,endG 0 a l (by rw [← bottom,j,u₂]),endG 1 b r (by rw [← top,k,v₀]),?_,gt⟩
  apply Frame.arrowExt
  · rw [Category.assoc,gp,← Category.assoc,iz]; exact (Frame.arrowSides e).1
  · rw [Category.assoc,gt,w]
  · rw [Category.assoc,gl,iz]

private lemma projectBest {D : SSet.{u+1}} [D.Quasicategory]
    (s : D ⟶ A) (p : A ⟶ C) (F : D ⟶ C) (eq : s ≫ p = F)
    (f : J ⟶ D) (c : Vertex (cocones f)) (y : Vertex A)
    (h : ∀ x : Vertex D, Border.Local p (s.app _ x) y) :
    Best (f ≫ s) (s.app _ (apex f c)) y ((act ((ihom J).map s)).app _ c.val.2) ↔
    Best (f ≫ F) (F.app _ (apex f c)) (p.app _ y) ((act ((ihom J).map F)).app _ c.val.2) := by
  subst F
  rw [Functor.map_comp,act,act,Functor.map_comp,← Category.assoc]
  exact bestAt p (f ≫ s) ((mapCocone f s).app _ c) y (h _) (fun j => h (f.app _ j))

private lemma sectionsOfAdj {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (adj : Adj L R) :
    ∃ (s : X ⟶ Frame 0 R) (i : Y ⟶ Frame 0 R),
      s ≫ Frame.proj = 𝟙 X ∧ s ≫ Frame.tip = L ∧ i ≫ Frame.proj = R ∧ i ≫ Frame.tip = 𝟙 Y ∧
      (∀ x : Vertex X, ∀ y, Border.Local Frame.proj (s.app _ x) y) ∧
      ∀ y : Vertex Y, ∀ x, Border.Local Frame.tip x (i.app _ y) := by
  obtain ⟨η,l,r,hu⟩ := adj
  obtain ⟨s,sp,st,sl⟩ := Frame.make 0 R (𝟙 X) L η l r
  obtain ⟨i,ip,it,il⟩ := Frame.make 0 R R (𝟙 Y) (still R) (stillEnd R 0)
    (by rw [Category.id_comp]; exact stillEnd R 1)
  have loc (x : Vertex X) (y : Vertex (Frame 0 R)) :
      Border.Local Frame.proj (s.app _ x) y := by
    apply Frame.localOfUniversal
    obtain ⟨d,dx,de,hd⟩ := hu x
    have eq : Frame.proj.app _ (s.app _ x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sp _) x
    have pinInitial (z : Vertex (Frame 0 R)) (w : Vertex X)
        (e : Frame.proj.app _ z = w) (v : Vertex (paths (SSet.const w) R))
        (a : Frame.tip.app _ z = v.val.1) (b : Frame.line.app _ z = v.val.2)
        (hv : Initial v) : MotMappingPointwise.Universal 0 (Frame.pin z) := by
      subst w
      rw [show Frame.pin z = v from Subtype.ext (Prod.ext a b)]
      exact hv
    exact pinInitial _ _ eq d ((ConcreteCategory.congr_hom (NatTrans.congr_app st _) x).trans dx.symm)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app sl _) x).trans de.symm) hd
  refine ⟨s,i,sp,st,ip,it,loc,fun y x => tipLocal _ _ ?_⟩
  have idy : Frame.tip.app _ (i.app _ y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app it _) y
  rw [idy,← stillVertex]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app il _) y

theorem adjointPreserves_conditional : Expected.adjointPreserves.{u} := by
  intro X Y hX hY L R adj J hJ f c hc
  obtain ⟨s,i,sp,st,_,it,loc,tip⟩ := sectionsOfAdj adj
  apply (imageCocone_iff _ _ _).mpr
  apply (bestIff _ _).mpr
  intro y
  have idy : Frame.tip.app _ (i.app _ y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app it _) y
  have b := (projectBest s Frame.proj _ sp f c (i.app _ y) (fun x => loc x _)).mpr
  have a := (projectBest s Frame.tip _ st f c (i.app _ y) (fun x => tip y _)).mp
  rw [idy] at a
  apply a
  apply b
  rw [Category.comp_id,CategoryTheory.Functor.map_id,act,CategoryTheory.Functor.map_id]
  exact (bestIff _ _).mp hc _

open Mot.MappingCore

/-- A functor into a presheaf category preserves small colimits if and only
if every composite with evaluation does. No smallness of K is needed. -/
theorem preserves_iff_evaluation {E K : SSet.{u+1}} (F : E ⟶ Mapping K Spaces.{u}) :
    Relations.Preserves.{u+1,u} F ↔
    ∀ k : Vertex K, Relations.Preserves.{u+1,u} (F ≫ evaluate _ k) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  have test (J : SSet.{u+1}) (hJ : Small.{u} J.N) (f : J ⟶ E) (c : Vertex (cocones f)) :
      IsColimit _ ((mapCocone f F).app _ c) ↔
        ∀ k : Vertex K, IsColimit _ ((mapCocone f (F ≫ evaluate _ k)).app _ c) := by
    obtain ⟨z,hz,he⟩ := (Family.joint (f ≫ F) (l J hJ) (r J hJ)).2
    rw [colimitDetection _ z hz he]
    simp only [imageCocone_iff]
    apply forall_congr'
    intro k
    apply iff_of_eq
    apply congrArg (IsColimit ((f ≫ F) ≫ evaluate Spaces k))
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (act ((ihom J).map (evaluate _ k))).app _
        ((act ((ihom J).map F)).app _ c.val.2) =
        (act ((ihom J).map (F ≫ evaluate _ k))).app _ c.val.2
      rw [Functor.map_comp,act,act,act,Functor.map_comp]
      rfl
  simp only [Relations.Preserves,imageCocone_iff]
  exact ⟨fun h k J hj f c hc => (test J hj f c).mp (h J hj f c hc) k,
    fun h J hj f c hc => (test J hj f c).mpr fun k => h k J hj f c hc⟩


omit [A.Quasicategory] [C.Quasicategory] in
private lemma liftComposite (p : A ⟶ C) [InnerFibration p] (a b : T ⟶ Arr A)
    (g : T ⟶ Arr C) (w : a ≫ tgt A = b ≫ src A)
    (l : a ≫ act p = g) (r : b ≫ act p = still (g ≫ tgt C)) :
    ∃ v : T ⟶ Tri A, v ≫ edgeRestriction A 2 = a ∧ v ≫ edgeRestriction A 0 = b ∧
      (v ≫ edgeRestriction A 1) ≫ act p = g := by
  have h₀ : deg 1 g ≫ edgeRestriction C 0 = still (g ≫ tgt C) := by
    rw [MotMappingExistence.degOther 1 g 0 (.inr ⟨rfl,rfl⟩)]
    rfl
  obtain ⟨t,u,v,s⟩ := lift21 ((ihom T).map p) ((Pointwise.flip T C 2).symm (deg 1 g))
    ((Pointwise.flip T A 1).symm b) ((Pointwise.flip T A 1).symm a)
    ((endpoint_iff a b 0 1).mpr w).symm
    (by rw [← flip_map,face_flip,r,h₀])
    (by rw [← flip_map,face_flip,l,degId 1 g 2 (.inr rfl)])
  refine ⟨Pointwise.flip T A 2 t,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,v]
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,u]
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [flip_map,← face_flip,Equiv.symm_apply_apply,δ_naturality_apply,s,face_flip,
      degId 1 g 1 (.inl rfl)]

omit [A.Quasicategory] [C.Quasicategory] in
private lemma compareLocal {D : SSet.{u+1}} {p : A ⟶ C} {q : A ⟶ D} {a b : Vertex A}
    (h : Border.Local p a b) (k : Border.Local q a b)
    (x y : Vertex C) (l : p.app _ a = x) (r : p.app _ b = y)
    (z t : Vertex D) (m : q.app _ a = z) (n : q.app _ b = t)
    (d : mappingSpace x y ⟶ Arr A) (s : d ≫ src A = SSet.const a)
    (e : d ≫ tgt A = SSet.const b) (w : d ≫ act p = forgetEndpoints x y) :
    ∃ f : mappingSpace x y ⟶ mappingSpace z t, Mot.WeakEquivalence f ∧
      d ≫ act q = f ≫ forgetEndpoints z t := by
  subst x y z t
  let g := restrictTo d s e
  obtain ⟨u,hu,wu⟩ := weakAt h
  obtain ⟨v,hv,wv⟩ := weakAt k
  have eq : g ≫ u = 𝟙 _ := by
    apply mapExt
    rw [Category.assoc,hu,← Category.assoc,Category.id_comp]
    exact w
  have wg : Tests.TestsKan g := by
    rw [← Tests.cancelRight g u ((Tests.weak _).mpr wu),eq]
    exact Tests.ofInverse _ (𝟙 _) (by rw [Category.id_comp]; exact .refl _) (by rw [Category.id_comp]; exact .refl _)
  refine ⟨g ≫ v,(Tests.weak _).mp ((Tests.cancelLeft _ _ wg).mpr ((Tests.weak _).mpr wv)),?_⟩
  rw [Category.assoc,hv]; rfl

omit [A.Quasicategory] [C.Quasicategory] in
private lemma counitTriangle {E : SSet.{u+1}} {L : A ⟶ C} {R : C ⟶ A}
    {p : E ⟶ A} [InnerFibration p] {q : E ⟶ C} (s : A ⟶ E) (i : C ⟶ E)
    (sp : s ≫ p = 𝟙 A) (st : s ≫ q = L) (ip : i ≫ p = R) (it : i ≫ q = 𝟙 C)
    (hp : ∀ x : Vertex A, ∀ y, Border.Local p (s.app _ x) y)
    (ht : ∀ y : Vertex C, ∀ x, Border.Local q x (i.app _ y))
    (d : C ⟶ Arr E) (ds : d ≫ src E = R ≫ s) (dt : d ≫ tgt E = i)
    (dp : d ≫ act p = still R) (x : Vertex A) (y : Vertex C) :
    ∃ (m : mappingSpace x (R.app _ y) ⟶ mappingSpace (L.app _ x) y)
      (v : mappingSpace x (R.app _ y) ⟶ Tri C),
      Mot.WeakEquivalence m ∧
      v ≫ edgeRestriction C 0 = SSet.const ((d ≫ act q).app _ y) ∧
      v ≫ edgeRestriction C 2 = forgetEndpoints _ _ ≫ act L ∧
      v ≫ edgeRestriction C 1 = m ≫ forgetEndpoints _ _ := by
  let g := forgetEndpoints x (R.app _ y)
  have gs : g ≫ src A = SSet.const x := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x (R.app _ y)))).1
  have gt : g ≫ tgt A = SSet.const (R.app _ y) := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x (R.app _ y)))).2
  obtain ⟨v,l,r,w⟩ := liftComposite p (g ≫ act s) (SSet.const (d.app _ y)) g
    (by rw [tgt,ev,show g ≫ evalAt A 1 1 = _ from gt,← SSet.const_comp y d,Category.assoc _ d,ds,← Category.assoc,SSet.const_comp y R])
    (by rw [actComp,sp,act,CategoryTheory.Functor.map_id,Category.comp_id])
    (by rw [← SSet.const_comp,Category.assoc,dp,stillPre,gt,SSet.const_comp])
  obtain ⟨m,wm,hm⟩ := compareLocal (hp x (i.app _ y)) (ht y _)
    x (R.app _ y) (ConcreteCategory.congr_hom (NatTrans.congr_app sp _) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app ip _) y)
    (L.app _ x) y (ConcreteCategory.congr_hom (NatTrans.congr_app st _) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app it _) y) (v ≫ edgeRestriction _ 1)
    (by rw [(faceEnds v).1,l,src,ev,show g ≫ evalAt A 1 0 = _ from gs,SSet.const_comp])
    (by rw [(faceEnds v).2.1,r,← SSet.const_comp,Category.assoc,dt,SSet.const_comp]) w
  exact ⟨m,v ≫ (ihom Δ[2]).map q,wm,by rw [facePost,r,SSet.const_comp]; rfl,
    by rw [facePost,l,actComp,st],by rw [facePost]; exact hm⟩

private def ComparisonAt (L : A ⟶ C) (x z : Vertex A) (y : Vertex C) (e : Vertex (Arr C)) : Prop :=
  ∃ (m : mappingSpace x z ⟶ mappingSpace (L.app _ x) y)
    (v : mappingSpace x z ⟶ Tri C), Mot.WeakEquivalence m ∧
    v ≫ edgeRestriction C 0 = SSet.const e ∧
    v ≫ edgeRestriction C 2 = forgetEndpoints _ _ ≫ act L ∧
    v ≫ edgeRestriction C 1 = m ≫ forgetEndpoints _ _

private lemma terminalByMaps (L : A ⟶ C) (y : Vertex C)
    (c : Vertex (paths L (SSet.const y)))
    (w : ∀ x : Vertex A, ComparisonAt L x (foot c) y (bar c)) : Terminal c := by
  apply MotMappingExistence.terminalOfComparison y L c
  intro x
  change ComparisonAt L x (foot c) ((SSet.const (X := A) y).app _ x) (bar c)
  rw [MappingUniversal.constVertex]
  exact w x

private lemma counitTerminal {L : A ⟶ C} {R : C ⟶ A} (ε : C ⟶ Arr C)
    (es : ε ≫ src C = R ≫ L) (et : ε ≫ tgt C = 𝟙 C) (y : Vertex C)
    (w : ∀ x : Vertex A, ComparisonAt L x (R.app _ y) y (ε.app _ y)) :
    ∃ c : Vertex (paths L (SSet.const y)),
      c.val.1 = R.app _ y ∧ c.val.2 = ε.app _ y ∧ Terminal c := by
  obtain ⟨z,hp,ht,hl⟩ := Frame.make 1 L (𝟙 C) R ε et es
  have aux (a : Vertex (Frame 1 L)) (b : Vertex C)
      (h : Frame.proj.app _ a = b) :
      ∃ c : Vertex (paths L (SSet.const b)),
        c.val.1 = Frame.tip.app _ a ∧ c.val.2 = Frame.line.app _ a := by
    subst b
    exact ⟨Frame.pin a,rfl,rfl⟩
  obtain ⟨c,hc,hd⟩ := aux (z.app _ y) y (ConcreteCategory.congr_hom (NatTrans.congr_app hp _) y)
  have e : foot c = R.app _ y := hc.trans (ConcreteCategory.congr_hom (NatTrans.congr_app ht _) y)
  have f : bar c = ε.app _ y := hd.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) y)
  refine ⟨c,e,f,terminalByMaps L y c ?_⟩
  rw [e,f]
  exact w

/-- Obtain the universal counit for the specified right adjoint. -/
theorem Adj.counit {L : A ⟶ C} {R : C ⟶ A} (h : Adj L R) :
    ∃ ε : C ⟶ Arr C, ε ≫ src C = R ≫ L ∧ ε ≫ tgt C = 𝟙 C ∧
      ∀ y : Vertex C, ∃ c : Vertex (paths L (SSet.const y)),
        c.val.1 = R.app _ y ∧ c.val.2 = ε.app _ y ∧ Terminal c := by
  obtain ⟨s,i,sp,st,ip,it,hp,ht⟩ := sectionsOfAdj h
  have := Frame.inner 0 R
  obtain ⟨d,ds,dt,dp,_⟩ := relArrowSub Frame.proj (R ≫ s) i
    (by rw [ip,Category.assoc,sp,Category.comp_id])
    (fun x y => hp (R.app _ x) _)
    ⊥ (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  rw [Category.assoc,sp,Category.comp_id] at dp
  let ε := d ≫ act Frame.tip
  have es : ε ≫ src C = R ≫ L := by unfold ε; rw [src,ev,ds,Category.assoc,st]
  have et : ε ≫ tgt C = 𝟙 C := by unfold ε; rw [tgt,ev,dt,it]
  refine ⟨ε,es,et,fun y => ?_⟩
  apply counitTerminal (R := R) (L := L) ε es et y
  intro x
  exact counitTriangle (p := Frame.proj) (q := Frame.tip) (L := L) (R := R) s i sp st ip it hp ht d ds dt dp x y

namespace Products
variable {X Y K : SSet.{u+1}}

abbrev dup (X : SSet.{u+1}) := CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)
def pairDiagram (x y : Vertex X) : bd ⟶ X :=
  (ρ_ _).inv ≫ uncurry (pairEnds (SSet.const (X := pt) x) (SSet.const y))

def pairing (X : SSet.{u+1}) : X ⊗ X ⟶ Mapping bd X :=
  pairEnds (fst X X) (snd X X)

private def select (X : SSet.{u+1}) (j : Fin 2) : Mapping bd X ⟶ X :=
  MotKan.ins _ j ≫ (β_ _ _).hom ≫ uncurry (𝟙 (Mapping bd X))

private lemma select_apply (a : T ⟶ Mapping bd X) (j : Fin 2) :
    a ≫ select X j = MotKan.ins _ j ≫ (β_ _ _).hom ≫ uncurry a := by
  rw [← Category.comp_id a, uncurry_natural_left, Category.comp_id]
  rfl

instance pairingIso (X : SSet.{u+1}) : IsIso (pairing X) := by
  refine ⟨CartesianMonoidalCategory.lift (select X 0) (select X 1),?_,?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,lift_fst,lift_snd,select_apply,pairing,pairEnds,uncurry_curry] <;> rfl
  · rw [pairing,pairPre,lift_fst,lift_snd]
    apply uncurry_injective
    apply (cancel_epi (β_ _ _).hom).mp
    rw [pairEnds,uncurry_curry]
    exact MotKan.both_ext rfl rfl

def toCone (x y : Vertex X) :
    paths (dup X) (SSet.const (x,y)) ⟶ cones (pairDiagram x y) :=
  mapPaths (𝟙 X) (pairing X)
    (by
      rw [pairing,pairPre,dup,lift_fst,lift_snd,Category.id_comp]
      apply uncurry_injective
      rw [diagonal,pairEnds,uncurry_curry,uncurry_curry]
      apply (cancel_epi (β_ _ _).hom).mp
      exact MotKan.both_ext rfl rfl)
    (by
      rw [fixedDiagram,name,pairDiagram,← Category.assoc (ρ_ _).hom,Iso.hom_inv_id,
        Category.id_comp,Category.id_comp,curry_uncurry,pairPre,SSet.comp_const,SSet.comp_const,
        pairing,pairPre,SSet.const_comp,SSet.const_comp]; rfl)

private lemma postIso {f g : T ⟶ X} {h k : T ⟶ Y} (p : X ⟶ Y) [IsIso p]
    (l : 𝟙 T ≫ h = f ≫ p) (r : 𝟙 T ≫ k = g ≫ p) :
    IsIso (mapPaths (𝟙 T) p l r) := by
  rw [Category.id_comp] at l r
  subst h k
  refine ⟨mapPaths (𝟙 T) (inv p) (by simp) (by simp),?_,?_⟩
  · refine over_ext ?_ ?_
    · rfl
    change (leg f g ≫ act p) ≫ act (inv p) = leg f g
    rw [actComp,IsIso.hom_inv_id,act,CategoryTheory.Functor.map_id,Category.comp_id]
  · refine over_ext ?_ ?_
    · rfl
    change (leg (f ≫ p) (g ≫ p) ≫ act (inv p)) ≫ act p = leg (f ≫ p) (g ≫ p)
    rw [actComp,IsIso.inv_hom_id,act,CategoryTheory.Functor.map_id,Category.comp_id]

private lemma terminalImage (p : X ⟶ Y) [IsIso p] (x : Vertex X) (h : Terminal x) :
    Terminal (p.app _ x) := by
  have cancel (z : Vertex Y) : p.app _ ((inv p).app _ z) = z := by
    change (inv p ≫ p).app _ z = _
    rw [IsIso.inv_hom_id]; rfl
  intro y n a
  let q : mappingSpace ((inv p).app _ y) x ⟶ mappingSpace y (p.app _ x) :=
    mapPaths (𝟙 _) p (by rw [comp_const,SSet.const_comp,cancel]) (by rw [comp_const,SSet.const_comp])
  have : IsIso q := postIso _ _ _
  obtain ⟨b,w⟩ := h _ n (a ≫ inv q)
  exact ⟨b ≫ q,by rw [← Category.assoc,w,Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩

theorem pointwiseProduct (p : Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u} ⟶ Mapping K Spaces.{u})
    (h : Adj (dup _) p) :
    ∃ ε : _ ⟶ Arr (Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u}),
      ε ≫ src _ = p ≫ dup _ ∧ ε ≫ tgt _ = 𝟙 _ ∧
      ∀ x y : Vertex (Mapping K Spaces.{u}), ∃ c : Vertex (cones (pairDiagram x y)),
        c.val.1 = p.app _ (x,y) ∧ c.val.2 = (act (pairing _)).app _ (ε.app _ (x,y)) ∧
        IsLimit _ c ∧ ∀ k : Vertex K,
          IsLimit _ ((mapCone _ (evaluate Spaces k)).app _ c) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u}).Quasicategory := productQuasi
  obtain ⟨ε,s,t,w⟩ := h.counit
  refine ⟨ε,s,t,fun x y => ?_⟩
  obtain ⟨d,a,b,hd⟩ := w (x,y)
  have : IsIso (toCone x y) := postIso _ _ _
  have hc := terminalImage (toCone x y) d hd
  refine ⟨_,a,congrArg ((act (pairing _)).app _) b,hc,fun k => ?_⟩
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  have sm : Small.{u} bd.{u+1}.N := by infer_instance
  obtain ⟨z,hz,hk⟩ := (Family.joint (pairDiagram x y) (l _ sm) (r _ sm)).1
  exact (imageCone_iff _ _ _).mp ((limitDetection _ z hz hk _).mp hc k)


/-- A coherent family of binary limit cones, using the two endpoints
of the boundary as indexing objects. -/
def ProductFamily (a b p : T ⟶ X) : Prop :=
  ∃ e : T ⟶ Arr (Mapping bd X), e ≫ src _ = p ≫ diagonal bd X ∧
    e ≫ tgt _ = pairEnds a b ∧
    ∀ z : Vertex T, ∃ (f : bd ⟶ X) (c : Vertex (cones f)),
      c.val.1 = p.app _ z ∧ c.val.2 = e.app _ z ∧ IsLimit f c

omit [A.Quasicategory] in
private lemma dup_pair (X : SSet.{u+1}) :
    dup X ≫ pairing X = diagonal bd X := by
  rw [pairing,pairPre,dup,lift_fst,lift_snd]
  apply uncurry_injective
  rw [diagonal,pairEnds,uncurry_curry,uncurry_curry]
  apply (cancel_epi (β_ _ _).hom).mp
  exact MotKan.both_ext rfl rfl

private lemma familyImage (p : X ⊗ X ⟶ X) (ε : X ⊗ X ⟶ Arr (X ⊗ X))
    (s : ε ≫ src _ = p ≫ dup _) (t : ε ≫ tgt _ = 𝟙 _)
    (q : X ⟶ Y)
    (w : ∀ x y : Vertex X, ∃ c : Vertex (cones (pairDiagram x y)),
      c.val.1 = p.app _ (x,y) ∧ c.val.2 = (act (pairing _)).app _ (ε.app _ (x,y)) ∧
      IsLimit _ ((mapCone _ q).app _ c))
    (a b : T ⟶ X) :
    ProductFamily (a ≫ q) (b ≫ q) (CartesianMonoidalCategory.lift a b ≫ p ≫ q) := by
  let j := CartesianMonoidalCategory.lift a b
  refine ⟨((j ≫ ε) ≫ act (pairing X)) ≫ act ((ihom bd).map q),?_,?_,?_⟩
  · rw [src,ev,ev,Category.assoc j,s,Category.assoc j,Category.assoc p,dup_pair,
        Category.assoc j,Category.assoc p,← diagNat,Category.assoc,Category.assoc]
  · rw [tgt,ev,ev,Category.assoc j,t,Category.comp_id,pairing,pairPre,pairPost]
    rfl
  · intro z
    obtain ⟨c,hc,he,h⟩ := w (a.app _ z) (b.app _ z)
    exact ⟨_,_,congrArg (q.app _) hc,congrArg ((act ((ihom bd).map q)).app _) he,h⟩

theorem evaluatedProduct (p : Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u} ⟶ Mapping K Spaces.{u})
    (h : Adj (dup _) p) (k : Vertex K) (a b : T ⟶ Mapping K Spaces.{u}) :
    ProductFamily (a ≫ evaluate _ k) (b ≫ evaluate _ k)
      (CartesianMonoidalCategory.lift a b ≫ p ≫ evaluate _ k) := by
  obtain ⟨ε,s,t,w⟩ := pointwiseProduct p h
  apply familyImage p ε s t _ _ a b
  intro x y
  obtain ⟨c,l,r,_,lim⟩ := w x y
  exact ⟨c,l,r,lim k⟩

/-- Remaining distributivity statement for spaces, with coherent projections. -/
def SpaceDistributivity : Prop :=
  ∀ {E : SSet.{u+1}} [E.Quasicategory] (a p : E ⟶ Spaces.{u}) (x : Vertex Spaces.{u}),
    Relations.Preserves.{u+1,u} a →
    (ProductFamily (SSet.const x) a p ∨ ProductFamily a (SSet.const x) p) →
    Relations.Preserves.{u+1,u} p

theorem evaluationPreserves (k : Vertex K) :
    Relations.Preserves.{u+1,u} (evaluate Spaces.{u} k) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  intro J hj f c hc
  obtain ⟨z,hz,hk⟩ := (Family.joint f (l J hj) (r J hj)).2
  exact (colimitDetection f z hz hk c).mp hc k

theorem separateOfSpaces (dist : SpaceDistributivity.{u})
    (p : Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u} ⟶ Mapping K Spaces.{u})
    (h : Adj (dup _) p) : Separate p := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  intro x
  constructor
  · apply (preserves_iff_evaluation _).mpr
    intro k
    have e := evaluatedProduct p h k (SSet.const x) (𝟙 _)
    rw [SSet.const_comp,Category.id_comp] at e
    exact dist _ _ _ (evaluationPreserves k) (.inl e)
  · apply (preserves_iff_evaluation _).mpr
    intro k
    have e := evaluatedProduct p h k (𝟙 _) (SSet.const x)
    rw [SSet.const_comp,Category.id_comp] at e
    exact dist _ _ _ (evaluationPreserves k) (.inr e)

theorem productSeparate_of_distributivity (dist : SpaceDistributivity.{u}) :
    Expected.productSeparate.{u} := by
  intro k _ M p hp
  exact separateOfSpaces dist p hp


private lemma sourceLocal [X.Quasicategory] (a b : Vertex (Arr X))
    (ha : ∀ T, Good ((Pointwise.flip T X 1).symm (SSet.const a))) :
    Border.Local (src X) a b := by
  intro T U e d s t l r w
  obtain ⟨v,v₂,v₀,iv⟩ := liftSpine U.ι d (SSet.const b) (tri e 1)
    (by rw [r,SSet.const_comp]) ((left e).trans w) (by rw [top,t,SSet.comp_const])
  obtain ⟨u,u₂,u₁,iu⟩ := liftLeft U.ι (SSet.const a) (v ≫ edgeRestriction X 1) (tri e 0)
    (by rw [(faceEnds v).1,v₂,l,SSet.const_comp]) (ha T)
    (by rw [bottom,s,SSet.comp_const]) (by rw [← Category.assoc,iv,seam])
  obtain ⟨z,j,k⟩ := Square.glue u v u₁
  refine ⟨z,by rw [← bottom,j,u₂],by rw [← top,k,v₀],?_,by rw [← left,k,v₂]⟩
  apply Square.ext <;> rw [triPre]
  · rw [j,iu]
  · rw [k,iv]

private lemma targetLocal [X.Quasicategory] (a : Vertex (Arr X)) (y : Vertex X) :
    Border.Local (tgt X) a ((still (𝟙 X)).app _ y) := by
  rw [stillVertex]
  change Border.Local (tgt X) a (frozen Δ[1] y)
  intro T U e d s t l r w
  have good : Good ((Pointwise.flip T X 1).symm (SSet.const (frozen Δ[1] y))) := by
    have eq : SSet.const (X := T) (frozen Δ[1] y) = still (𝟙 T) ≫ act (SSet.const y) := by
      apply uncurry_injective
      rw [frozenEq,act,uncurry_natural_right,SSet.comp_const]
    rw [eq]
    exact fixedGood _ _
  obtain ⟨u,u₂,u₀,iu⟩ := liftSpine U.ι (SSet.const a) d (tri e 0)
    (by rw [l,SSet.const_comp]) (by rw [bottom,s,SSet.comp_const]) ((right e).trans w)
  obtain ⟨v,v₀,v₁,iv⟩ := liftRight U.ι (SSet.const (frozen Δ[1] y)) (u ≫ edgeRestriction X 1)
    (tri e 1) (by rw [(faceEnds u).2.1,u₀,r,SSet.const_comp]) good
    (by rw [top,t,SSet.comp_const]) (by rw [← Category.assoc,iu,seam])
  obtain ⟨z,j,k⟩ := Square.glue u v v₁.symm
  refine ⟨z,by rw [← bottom,j,u₂],by rw [← top,k,v₀],?_,by rw [← right,j,u₀]⟩
  apply Square.ext <;> rw [triPre]
  · rw [j,iu]
  · rw [k,iv]

private lemma transferPreservation [X.Quasicategory] [T.Quasicategory]
    {E : SSet.{u+1}} [E.Quasicategory] {F G : T ⟶ X}
    (e : T ⟶ E) (p q : E ⟶ X) (s : e ≫ p = F) (t : e ≫ q = G)
    (h : ∀ y : Vertex X, ∃ b : Vertex E, q.app _ b = y ∧
      ∀ x : Vertex T, Border.Local p (e.app _ x) b ∧ Border.Local q (e.app _ x) b)
    (hf : Relations.Preserves.{u+1,u} F) : Relations.Preserves.{u+1,u} G := by
  intro J hj f c hc
  have col := (imageCocone_iff _ _ _).mp (hf J hj f c hc)
  apply (imageCocone_iff _ _ _).mpr
  apply (bestIff _ _).mpr
  intro y
  obtain ⟨b,r,hb⟩ := h y
  have l := (projectBest e q G t f c b (fun x => (hb x).2)).mp
  rw [r] at l
  apply l
  exact (projectBest e p F s f c b (fun x => (hb x).1)).mpr ((bestIff _ _).mp col _)

theorem preservesOfEquivalence [X.Quasicategory] [T.Quasicategory] {F G : T ⟶ X}
    (e : T ⟶ Arr X) (s : e ≫ src X = F) (t : e ≫ tgt X = G)
    (h : ∀ x : Vertex T, Good (readSimplex (SSet.const (e.app _ x))))
    (hf : Relations.Preserves.{u+1,u} F) : Relations.Preserves.{u+1,u} G := by
  have : (Arr X).Quasicategory := MotMappingCore.exponentials.2 _ _
  refine transferPreservation e _ _ s t (fun y => ?_) hf
  refine ⟨(still (𝟙 X)).app _ y,?_,fun x => ⟨sourceLocal _ _ ?_,targetLocal _ _⟩⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (stillEnd (𝟙 X) 1) _) y
  · intro V
    have g := readGood _ (h x) V
    rw [SSet.comp_const] at g
    exact g

private lemma frameGood [X.Quasicategory] [Y.Quasicategory] {g : X ⟶ Y}
    (a b : Vertex (Frame 1 g))
    (ha : MotMappingPointwise.Universal 1 (Frame.pin a))
    (hb : MotMappingPointwise.Universal 1 (Frame.pin b))
    (e : pt ⟶ Arr (Frame 1 g))
    (s : e ≫ src _ = SSet.const a) (t : e ≫ tgt _ = SSet.const b)
    (w : e ≫ act Frame.proj = still (SSet.const (Frame.proj.app _ a))) :
    Good (readSimplex (e ≫ act Frame.tip)) := by
  let y := Frame.proj.app _ a
  let d := uncurry e
  have de : d ≫ Frame.proj = SSet.const y := by
    unfold d
    rw [← uncurry_natural_right,show e ≫ (ihom Δ[1]).map Frame.proj = _ from w,
      still,uncurry_curry,SSet.comp_const]
  obtain ⟨u,uo,ul⟩ := Span.make 1 (SSet.const y) g (d ≫ Frame.tip) (d ≫ Frame.line)
    (by rw [(Frame.sides d).1,de,SSet.comp_const]) (Frame.sides d).2
  have endpoint (i : Fin 2) (z : Vertex (Frame 1 g))
      (h : e ≫ evalAt _ 1 i = SSet.const z)
      (hz : MotMappingPointwise.Universal 1 (Frame.pin z)) :
      ∃ c : Vertex (paths g (SSet.const y)), Terminal c ∧
        curry u ≫ evalAt _ 1 i = SSet.const c := by
    have dz : atEnd i pt ≫ d = SSet.const z := (end_uncurry e i).trans h
    have eq : Frame.proj.app _ z = y := by
      have k := congrArg (atEnd i pt ≫ ·) de
      rw [← Category.assoc,dz,SSet.const_comp,SSet.comp_const] at k
      simpa only [MappingUniversal.constVertex] using ConcreteCategory.congr_hom
        (NatTrans.congr_app k (Opposite.op ⦋0⦌)) PUnit.unit
    have pinAux (v : Vertex Y) (hv : Frame.proj.app _ z = v) :
        ∃ c : Vertex (paths g (SSet.const v)), Terminal c ∧
          c.val.1 = Frame.tip.app _ z ∧ c.val.2 = Frame.line.app _ z := by
      subst v
      exact ⟨Frame.pin z,hz,rfl,rfl⟩
    obtain ⟨c,hc,co,cl⟩ := pinAux y eq
    refine ⟨c,hc,?_⟩
    rw [← end_uncurry,uncurry_curry]
    apply Span.ext
    · rw [Category.assoc,uo,← Category.assoc,dz,SSet.const_comp,SSet.const_comp,← co]; rfl
    · rw [Category.assoc,ul,← Category.assoc,dz,SSet.const_comp,SSet.const_comp,← cl]; rfl
  obtain ⟨c,hc,h₀⟩ := endpoint 0 a s ha
  obtain ⟨v,hv,h₁⟩ := endpoint 1 b t hb
  have : (paths g (SSet.const y)).Quasicategory := pathsQuasi _ _
  have k := good_map (base g (SSet.const y))
    (goodBetween 1 (x := v) (y := c) hv hc (curry u) h₁ h₀)
  rw [← readAct] at k
  have eq : curry u ≫ act (base g (SSet.const y)) = e ≫ act Frame.tip := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,act,uncurry_natural_right]
    exact uo
  rwa [eq] at k

private lemma comparison [X.Quasicategory] [Y.Quasicategory] {g : X ⟶ Y}
    (a b : T ⟶ Frame 1 g) (h : a ≫ Frame.proj = b ≫ Frame.proj)
    (ha : ∀ x : Vertex T, MotMappingPointwise.Universal 1 (Frame.pin (a.app _ x)))
    (hb : ∀ x : Vertex T, MotMappingPointwise.Universal 1 (Frame.pin (b.app _ x))) :
    ∃ e : T ⟶ Arr X, e ≫ src _ = a ≫ Frame.tip ∧ e ≫ tgt _ = b ≫ Frame.tip ∧
      ∀ x : Vertex T, Good (readSimplex (SSet.const (e.app _ x))) := by
  have := Frame.inner 1 g
  obtain ⟨d,s,t,w,_⟩ := relArrowSub Frame.proj a b h
    (fun x y => Frame.localOfUniversal _ _ (hb y)) ⊥ (Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨d ≫ act Frame.tip,by rw [src,ev,s],by rw [tgt,ev,t],fun x => ?_⟩
  rw [← SSet.const_comp,← Category.assoc]
  apply frameGood _ _ (ha x) (hb x)
  · rw [Category.assoc,s,SSet.const_comp]
  · rw [Category.assoc,t,SSet.const_comp]
  · rw [Category.assoc,w,stillPre,SSet.const_comp]; rfl

private lemma ProductFamily.sectionMap [X.Quasicategory] {a b p : T ⟶ X}
    (h : ProductFamily a b p) :
    ∃ s : T ⟶ Frame 1 (diagonal bd X), s ≫ Frame.proj = pairEnds a b ∧ s ≫ Frame.tip = p ∧
      ∀ z : Vertex T, MotMappingPointwise.Universal 1 (Frame.pin (s.app _ z)) := by
  obtain ⟨e,l,r,w⟩ := h
  obtain ⟨s,sp,st,sl⟩ := Frame.make 1 (diagonal bd X) (pairEnds a b) p e r l
  refine ⟨s,sp,st,fun z => ?_⟩
  obtain ⟨f,c,hc,he,lim⟩ := w z
  have ht : Frame.tip.app _ (s.app _ z) = c.val.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app st _) z).trans hc.symm
  have hl : Frame.line.app _ (s.app _ z) = c.val.2 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sl _) z).trans he.symm
  have eq : SSet.const (X := X) (Frame.proj.app _ (s.app _ z)) = fixedDiagram f := by
    have u := (Frame.sides (SSet.const (X := X) (s.app _ z))).1
    rw [SSet.const_comp,hl,SSet.const_comp (g := Frame.proj)] at u
    rw [← u]
    change SSet.const c.val.2 ≫ tgt _ = _
    have m := (barEnds c X).2
    change SSet.const c.val.2 ≫ tgt _ = SSet.const c.val.1 ≫ fixedDiagram f at m
    have q (v : Vertex X) : SSet.const v ≫ fixedDiagram f = fixedDiagram f := by
      rw [fixedDiagram,← Category.assoc,show SSet.const v ≫ toUnit X = toUnit X from SemiCartesianMonoidalCategory.toUnit_unique _ _]
    exact m.trans (q _)
  have aux (F G : X ⟶ Mapping bd X) (hFG : F = G)
      (x : Vertex (paths (diagonal bd X) F)) (y : Vertex (paths (diagonal bd X) G))
      (a : x.val.1 = y.val.1) (b : x.val.2 = y.val.2) (hy : Terminal y) : Terminal x := by
    subst G
    rwa [show x = y from Subtype.ext (Prod.ext a b)]
  exact aux _ _ eq (Frame.pin (s.app _ z)) c ht hl lim

theorem ProductFamily.transfer [T.Quasicategory] [X.Quasicategory] {a b p q : T ⟶ X}
    (hp : ProductFamily a b p) (hq : ProductFamily a b q)
    (h : Relations.Preserves.{u+1,u} p) : Relations.Preserves.{u+1,u} q := by
  have : (Mapping bd X).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨s,sp,st,hs⟩ := hp.sectionMap
  obtain ⟨i,ip,it,hi⟩ := hq.sectionMap
  obtain ⟨e,l,r,g⟩ := comparison s i (sp.trans ip.symm) hs hi
  exact preservesOfEquivalence e (l.trans st) (r.trans it) g h

private lemma ProductFamily.precomp {a b p : T ⟶ X} (h : ProductFamily a b p)
    (r : Y ⟶ T) : ProductFamily (r ≫ a) (r ≫ b) (r ≫ p) := by
  obtain ⟨e,s,t,w⟩ := h
  exact ⟨r ≫ e,by rw [Category.assoc,s,Category.assoc],by rw [Category.assoc,t,pairPre],
    fun y => w (r.app _ y)⟩

private lemma preservesComp {p : X ⟶ Y} {q : Y ⟶ T}
    (hp : Relations.Preserves.{u+1,u} p) (hq : Relations.Preserves.{u+1,u} q) :
    Relations.Preserves.{u+1,u} (p ≫ q) := by
  intro J hj f c hc
  obtain ⟨d,⟨l,r⟩,hd⟩ := hp J hj f c hc
  obtain ⟨b,⟨a,e⟩,hb⟩ := hq J hj _ d hd
  refine ⟨b,⟨a.trans (congrArg (q.app _) l),?_⟩,hb⟩
  rw [e,r,Functor.map_comp,Functor.map_comp]
  rfl

def CartesianClosedSpaces : Prop :=
  ∀ x : Vertex Spaces.{u}, ∃ L R : Spaces.{u} ⟶ Spaces.{u}, Adj L R ∧
    ProductFamily (SSet.const x) (𝟙 _) L ∧ ProductFamily (𝟙 _) (SSet.const x) L

theorem distributivityOfClosed (h : CartesianClosedSpaces.{u}) : SpaceDistributivity.{u} := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  intro E _ a p x ha hp
  obtain ⟨L,R,adj,l,r⟩ := h x
  have col := preservesComp ha (adjointPreserves_conditional adj)
  rcases hp with hp|hp
  · have k := l.precomp a
    rw [SSet.comp_const,Category.comp_id] at k
    exact k.transfer hp col
  · have k := r.precomp a
    rw [SSet.comp_const,Category.comp_id] at k
    exact k.transfer hp col

end Products
end GeoVolumeTwo.Mot.Based

namespace GeoVolumeTwo.Mot.Based
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border MotKan SSet
open MotCompact MotCompact.Sections MotCompact.Reflect
open Mot.MappingUniversal.Square Mot.MappingCore
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A C D T J : SSet.{u+1}}

namespace Triangle

lemma reassoc [C.Quasicategory] (a b d : T ⟶ Tri C)
    (s : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (k : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (l : b ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 1) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 0 = a ≫ edgeRestriction C 1 ∧
      z ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 ∧
      z ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2 := by
  let X := Mapping T C
  have : InnerFibration (toUnit X) := (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  let e := (Pointwise.flip T C 2).symm
  obtain ⟨v,h₀,h₁,h₃,_⟩ := lift32 (toUnit X) PUnit.unit (e a) (e b) (e d)
    (by unfold e; rw [face_flip,face_flip,s])
    (by unfold e; rw [face_flip,face_flip,k])
    (by unfold e; rw [face_flip,face_flip,l]) rfl rfl rfl
  refine ⟨Pointwise.flip T C 2 (X.δ 2 v),?_,?_,?_⟩
  all_goals
    apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,← face_flip,Equiv.symm_apply_apply]
  · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) v).trans (congrArg (X.δ 1) h₀)
  · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) v).trans (congrArg (X.δ 1) h₁)
  · exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) v).symm.trans (congrArg (X.δ 2) h₃)

def Composite (a b c : T ⟶ Arr C) : Prop :=
  ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = a ∧ z ≫ edgeRestriction C 0 = b ∧
    z ≫ edgeRestriction C 1 = c

lemma Composite.pre {a b c : T ⟶ Arr C} (h : Composite a b c) (p : J ⟶ T) :
    Composite (p ≫ a) (p ≫ b) (p ≫ c) := by
  obtain ⟨z,l,r,k⟩ := h
  exact ⟨p ≫ z,by rw [Category.assoc,l],by rw [Category.assoc,r],by rw [Category.assoc,k]⟩

lemma Composite.post {a b c : T ⟶ Arr C} (h : Composite a b c) (p : C ⟶ A) :
    Composite (a ≫ act p) (b ≫ act p) (c ≫ act p) := by
  obtain ⟨z,l,r,k⟩ := h
  exact ⟨z ≫ (ihom Δ[2]).map p,by rw [facePost,l],by rw [facePost,r],by rw [facePost,k]⟩

variable [C.Quasicategory]
lemma assocL {a b c ab bc abc : T ⟶ Arr C}
    (h : Composite a b ab) (i : Composite b c bc) (j : Composite a bc abc) :
    Composite ab c abc := by
  obtain ⟨x,xl,xr,xk⟩ := h
  obtain ⟨y,yl,yr,yk⟩ := i
  obtain ⟨z,zl,zr,zk⟩ := j
  obtain ⟨q,l,k,r⟩ := paste y z x (yk.trans zr.symm) (yl.trans xr.symm) (zl.trans xl.symm)
  exact ⟨q,r.trans xk,l.trans yr,k.trans zk⟩

lemma assocR {a b c ab bc abc : T ⟶ Arr C}
    (h : Composite a b ab) (i : Composite b c bc) (j : Composite ab c abc) :
    Composite a bc abc := by
  obtain ⟨x,xl,xr,xk⟩ := h
  obtain ⟨y,yl,yr,yk⟩ := i
  obtain ⟨z,zl,zr,zk⟩ := j
  obtain ⟨q,l,k,r⟩ := reassoc y z x (yr.trans zr.symm) (yl.trans xr.symm) (zl.trans xk.symm)
  exact ⟨q,r.trans xl,l.trans yk,k.trans zk⟩

omit [C.Quasicategory] in
lemma natural {F G : A ⟶ C} (η : A ⟶ Arr C) (s : η ≫ src _ = F) (t : η ≫ tgt _ = G)
    {x y : Vertex A} (p : T ⟶ mappingSpace x y) :
    ∃ d, Composite ((p ≫ forgetEndpoints _ _) ≫ act F) (SSet.const (η.app _ y)) d ∧
      Composite (SSet.const (η.app _ x)) ((p ≫ forgetEndpoints _ _) ≫ act G) d := by
  let w := (p ≫ forgetEndpoints _ _) ≫ act η
  refine ⟨tri w 0 ≫ edgeRestriction _ 1,⟨tri w 1,?_,?_,(seam w).symm⟩,tri w 0,?_,?_,rfl⟩
  · rw [left]; unfold w; rw [actComp,s]
  · rw [top]; unfold w; rw [tgt,ev,show (p ≫ _) ≫ _ = _ from (mem p).2,SSet.const_comp]
  · rw [bottom]; unfold w; rw [src,ev,show (p ≫ _) ≫ _ = _ from (mem p).1,SSet.const_comp]
  · rw [right]; unfold w; rw [actComp,t]

lemma sameComp {x y : Vertex C} {a b : T ⟶ Arr C} {p q : T ⟶ mappingSpace x y}
    (h : Composite a b (p ≫ forgetEndpoints _ _)) (k : Composite a b (q ≫ forgetEndpoints _ _)) :
    MotMappingCopowers.Rel p q := by
  obtain ⟨u,l,r,w⟩ := h
  obtain ⟨v,s,t,e⟩ := k
  exact same u v w e (r.trans t.symm) (l.trans s.symm)

omit [C.Quasicategory] in
lemma identity (x y : Vertex C) :
    Composite (still (SSet.const x)) (forgetEndpoints x y) (𝟙 _ ≫ forgetEndpoints x y) ∧
    Composite (forgetEndpoints x y) (still (SSet.const y)) (𝟙 _ ≫ forgetEndpoints x y) := by
  let a := forgetEndpoints x y
  have h := mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at h
  rw [Category.id_comp]
  refine ⟨⟨deg 0 a,?_,degId _ _ _ (.inl rfl),degId _ _ _ (.inr rfl)⟩,
    deg 1 a,degId _ _ _ (.inr rfl),?_,degId _ _ _ (.inl rfl)⟩
  · rw [MotMappingExistence.degOther 0 a 2 (.inl ⟨rfl,rfl⟩)]
    change still (a ≫ evalAt C 1 0) = _
    rw [show a ≫ _ = _ from h.1]
  · rw [MotMappingExistence.degOther 1 a 0 (.inr ⟨rfl,rfl⟩)]
    change still (a ≫ evalAt C 1 1) = _
    rw [show a ≫ _ = _ from h.2]

variable [A.Quasicategory] {L : A ⟶ C} {R : C ⟶ A}

omit [C.Quasicategory] in
lemma preUnit (η : A ⟶ Arr A) (s : η ≫ src _ = 𝟙 _) (t : η ≫ tgt _ = L ≫ R)
    (x : Vertex A) (y : Vertex C) :
    ∃ m : mappingSpace (L.app _ x) y ⟶ mappingSpace x (R.app _ y),
      Composite (SSet.const (η.app _ x)) (forgetEndpoints (L.app _ x) y ≫ act R)
        (m ≫ forgetEndpoints _ _) := by
  have h := mem (𝟙 (mappingSpace (L.app _ x) y))
  rw [Category.id_comp] at h
  obtain ⟨v,l,r⟩ := Comparison.compose (SSet.const (η.app _ x)) (forgetEndpoints (L.app _ x) y ≫ act R)
    (by rw [← SSet.const_comp,Category.assoc,t,src,ev,h.1,SSet.const_comp,SSet.const_comp]; rfl)
  refine ⟨restrictTo (v ≫ edgeRestriction _ 1) ?_ ?_,v,l,r,rfl⟩
  · rw [(faceEnds v).1,l,← SSet.const_comp,Category.assoc,s,Category.comp_id]
  · rw [(faceEnds v).2.1,r,tgt,ev,h.2,SSet.const_comp]

omit [A.Quasicategory] in
lemma postCounit (ε : C ⟶ Arr C) (s : ε ≫ src _ = R ≫ L) (t : ε ≫ tgt _ = 𝟙 _)
    (x : Vertex A) (y : Vertex C) :
    ∃ m : mappingSpace x (R.app _ y) ⟶ mappingSpace (L.app _ x) y,
      Composite (forgetEndpoints x (R.app _ y) ≫ act L) (SSet.const (ε.app _ y))
        (m ≫ forgetEndpoints _ _) := by
  have h := mem (𝟙 (mappingSpace x (R.app _ y)))
  rw [Category.id_comp] at h
  obtain ⟨v,l,r⟩ := Comparison.compose (forgetEndpoints x (R.app _ y) ≫ act L) (SSet.const (ε.app _ y))
    (by rw [tgt,ev,h.2,← SSet.const_comp y ε,Category.assoc _ ε,s,SSet.const_comp,SSet.const_comp]; rfl)
  refine ⟨restrictTo (v ≫ edgeRestriction _ 1) ?_ ?_,v,l,r,rfl⟩
  · rw [(faceEnds v).1,l,src,ev,h.1,SSet.const_comp]
  · rw [(faceEnds v).2.1,r,← SSet.const_comp,Category.assoc,t,Category.comp_id]

def Laws (L : A ⟶ C) (R : C ⟶ A) (η : A ⟶ Arr A) (ε : C ⟶ Arr C) : Prop :=
  (∀ x : Vertex A, Composite (SSet.const (X := pt) (η.app _ x) ≫ act L)
    (SSet.const (ε.app _ (L.app _ x))) (still (SSet.const (L.app _ x)))) ∧
  ∀ y : Vertex C, Composite (SSet.const (X := pt) (η.app _ (R.app _ y)))
    (SSet.const (ε.app _ y) ≫ act R) (still (SSet.const (R.app _ y)))

lemma universal (η : A ⟶ Arr A) (ε : C ⟶ Arr C)
    (hs : η ≫ src _ = 𝟙 _) (ht : η ≫ tgt _ = L ≫ R)
    (es : ε ≫ src _ = R ≫ L) (et : ε ≫ tgt _ = 𝟙 _) (w : Laws L R η ε)
    (x : Vertex A) (y : Vertex C) :
    ∃ m : mappingSpace (L.app _ x) y ⟶ mappingSpace x (R.app _ y),
      Composite (SSet.const (η.app _ x)) (forgetEndpoints (L.app _ x) y ≫ act R)
        (m ≫ forgetEndpoints _ _) ∧ Mot.WeakEquivalence m := by
  obtain ⟨f,hf⟩ := preUnit η hs ht x y
  obtain ⟨g,hg⟩ := postCounit ε es et x y
  refine ⟨f,hf,(Tests.weak f).mp (Tests.ofInverse f g ?_ ?_)⟩
  · obtain ⟨d,h,k⟩ := natural ε es et (𝟙 (mappingSpace (L.app _ x) y))
    simp only [Category.id_comp,act,CategoryTheory.Functor.map_id,Category.comp_id] at h k
    have a := hf.post L
    rw [actComp] at a
    have b := hg.pre f
    rw [← Category.assoc,comp_const,← Category.assoc f g] at b
    have l := (w.1 x).pre (toUnit (mappingSpace (L.app _ x) y))
    rw [← Category.assoc,comp_const,comp_const,stillPre,comp_const] at l
    exact sameComp (assocL l k (assocR a h b)) (identity _ _).1
  · obtain ⟨d,h,k⟩ := natural η hs ht (𝟙 (mappingSpace x (R.app _ y)))
    simp only [Category.id_comp,act,CategoryTheory.Functor.map_id,Category.comp_id] at h k
    have a := hg.post R
    rw [actComp] at a
    have b := hf.pre g
    rw [comp_const,← Category.assoc g (forgetEndpoints _ _),← Category.assoc g f] at b
    have l := (w.2 y).pre (toUnit (mappingSpace x (R.app _ y)))
    rw [comp_const,← Category.assoc,comp_const,stillPre,comp_const] at l
    exact sameComp (assocR h l (assocL k a b)) (identity _ _).2

lemma adj (η : A ⟶ Arr A) (ε : C ⟶ Arr C)
    (hs : η ≫ src _ = 𝟙 _) (ht : η ≫ tgt _ = L ≫ R)
    (es : ε ≫ src _ = R ≫ L) (et : ε ≫ tgt _ = 𝟙 _) (w : Laws L R η ε) : Adj L R := by
  obtain ⟨z,zp,zt,zl⟩ := Frame.make 0 R (𝟙 A) L η hs ht
  refine ⟨η,hs,ht,fun x => ?_⟩
  have aux (a : Vertex (Frame 0 R)) (b : Vertex A) (h : Frame.proj.app _ a = b) :
      ∃ c : Vertex (paths (SSet.const b) R), foot c = Frame.tip.app _ a ∧ bar c = Frame.line.app _ a := by
    subst b
    exact ⟨Frame.pin a,rfl,rfl⟩
  obtain ⟨c,hc,hd⟩ := aux (z.app _ x) x (ConcreteCategory.congr_hom (NatTrans.congr_app zp _) x)
  have e : foot c = L.app _ x := hc.trans (ConcreteCategory.congr_hom (NatTrans.congr_app zt _) x)
  have r : bar c = η.app _ x := hd.trans (ConcreteCategory.congr_hom (NatTrans.congr_app zl _) x)
  refine ⟨c,e,r,MotMappingExistence.initialOfComparison x R c ?_⟩
  intro y
  unfold MappingUniversal.inc fiberAt
  rw [MappingUniversal.constVertex,e,r]
  obtain ⟨m,⟨v,i,j,k⟩,h⟩ := universal η ε hs ht es et w x y
  exact ⟨m,v,h,i,j,k⟩
end Triangle

namespace Strict
open MotMappingCore.LongHom Triangle
abbrev V := Space.{u}
abbrev S := Spaces.{u}
abbrev CS (n : SimplexCategory) := CoherentSimplex SSet.KanComplex.{u} false n

variable {n m : SimplexCategory}

lemma leOf {i j : Index n} {s : Flag n m} (h : Admissible i j s) : i ≤ j :=
  ((h.2 0).2.2 (h.2 0).1).2

def line (X : Index n → V.{u}) (f : ∀ i j, i ≤ j → ((X i).val ⟶ (X j).val))
    (id : ∀ i h, f i i h = 𝟙 _) (comp : ∀ i j k h l r, f i j h ≫ f j k l = f i k r) :
    CS n where
  ob := X
  act i j _ _ h := snd _ _ ≫ f i j (leOf h)
  inv _ _ _ _ _ h := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit i _ _ h _ x := by rw [id]; rfl
  comp i j k _ _ _ _ h l r _ x := by rw [← comp i j k (leOf h) (leOf l)]; rfl

variable (X Y : V.{u}) (p : X.val ⟶ Y.val) (q : Y.val ⟶ X.val)
def edgeObj : Fin 2 → V.{u} := ![X,Y]
def edgeMap : ∀ i j : Fin 2, i ≤ j → ((edgeObj X Y i).val ⟶ (edgeObj X Y j).val)
  | 0,0,_ => 𝟙 X.val
  | 0,1,_ => p
  | 1,1,_ => 𝟙 Y.val
  | 1,0,h => False.elim (by revert h; decide)

def edge : CS ⦋1⦌ :=
  line (n := ⦋1⦌) (edgeObj X Y) (edgeMap X Y p)
    (by intro i; change Fin 2 at i; fin_cases i <;> intro <;> rfl)
    (by
      intro i j k
      change Fin 2 at i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> intros <;> first | rfl | contradiction)

def triObj : Fin 3 → V.{u} := ![X,Y,X]
def triMap : ∀ i j : Fin 3, i ≤ j → ((triObj X Y i).val ⟶ (triObj X Y j).val)
  | 0,0,_ => 𝟙 X.val
  | 0,1,_ => p
  | 0,2,_ => 𝟙 X.val
  | 1,1,_ => 𝟙 Y.val
  | 1,2,_ => q
  | 2,2,_ => 𝟙 X.val
  | 1,0,h | 2,0,h | 2,1,h => False.elim (by revert h; decide)

def triangle (h : p ≫ q = 𝟙 _) : CS ⦋2⦌ :=
  line (n := ⦋2⦌) (triObj X Y) (triMap X Y p q)
    (by intro i; change Fin 3 at i; fin_cases i <;> intro <;> rfl)
    (by
      intro i j k
      change Fin 3 at i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> intros <;> first | rfl | exact h | contradiction)

lemma edgeExt (a b : CS.{u} ⦋1⦌) (o : a.ob = b.ob)
    (r : ∀ m (s : Flag ⦋1⦌ m) (h : Admissible 0 1 s), HEq (row a h) (row b h)) :
    a = b := by
  apply row_ext _ _ o
  intro i j m s h
  have l := leOf h
  by_cases eq : i = j
  · subst j
    have H (z : CS.{u} ⦋1⦌) : row z h = id := funext (z.unit _ _ _ h (singletonFlag h))
    rw [H,H,o]
  have hi : i = 0 := by exact (show ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 by decide) i j l eq
  have hj : j = 1 := by exact (show ∀ a b : Fin 2, a ≤ b → a ≠ b → b = 1 by decide) i j l eq
  subst i j
  exact r _ _ h

lemma readInj {n : ℕ} {a b : pt ⟶ Mapping Δ[n] C} (h : readSimplex a = readSimplex b) : a = b :=
  uncurry_injective ((cancel_epi (ρ_ _).inv).mp (SSet.yonedaEquiv.injective h))

lemma byEdges {a b c : pt ⟶ Arr C} (z : C _⦋2⦌)
    (l : C.δ 2 z = readSimplex a) (r : C.δ 0 z = readSimplex b)
    (d : C.δ 1 z = readSimplex c) : Composite a b c := by
  let v : pt ⟶ Tri C := curry ((ρ_ _).hom ≫ SSet.yonedaEquiv.symm z)
  have e : readSimplex v = z := by
    unfold v readSimplex
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  exact ⟨v,readInj (by rw [← readFace,e,l]),readInj (by rw [← readFace,e,r]),
    readInj (by rw [← readFace,e,d])⟩

lemma composite {a b : pt ⟶ Arr S.{u}} (h : p ≫ q = 𝟙 _)
    (l : readSimplex a = edge X Y p) (r : readSimplex b = edge Y X q) :
    Composite a b (still (SSet.const (spaceSimplex X ⦋0⦌ : Vertex S))) := by
  apply byEdges (triangle X Y p q h)
  · rw [l]; exact edgeExt _ _ (by funext i; change Fin 2 at i; fin_cases i <;> rfl) (by intros; rfl)
  · rw [r]; exact edgeExt _ _ (by funext i; change Fin 2 at i; fin_cases i <;> rfl) (by intros; rfl)
  · rw [still,SSet.comp_const]
    change _ = readSimplex (ident _)
    rw [readIdent]
    exact edgeExt _ _ (by funext i; change Fin 2 at i; fin_cases i <;> rfl) (by intros; rfl)
end Strict

namespace Strict
open Opposite MotMappingCore.LongHom MotMappingExistence.Crossing
variable {K : SSet.{u+1}} {F G : K ⟶ S.{u}}

structure Transformation (F G : K ⟶ S.{u}) where
  app : ∀ {n : SimplexCategory} (z : K.obj (op n)) (i : Index n),
    ((F.app _ z).ob i).val ⟶ ((G.app _ z).ob i).val
  reindex : ∀ {n l : SimplexCategory} (z : K.obj (op n)) (f : l ⟶ n) (i : Index l),
    HEq (app (K.map f.op z) i) (app z (f.toOrderHom i))
  comm : ∀ {n m : SimplexCategory} (z : K.obj (op n)) {a b : Index n}
    {s : Flag n m} (h : Admissible a b s) x,
    (app z b).app (op m) (row (F.app _ z) h x) =
      row (G.app _ z) h ((app z a).app (op m) x)

namespace Transformation
variable (k : Transformation F G)

lemma congrRow {A B C A' B' C' : V.{u}} {m : SimplexCategory}
    {p : Row A B m} {q : Row A' B' m} {r : B.val ⟶ C.val} {s : B'.val ⟶ C'.val}
    (a : A = A') (b : B = B') (c : C = C') (h : HEq p q) (g : HEq r s) :
    HEq (fun x => r.app _ (p x)) (fun x => s.app _ (q x)) := by
  subst_vars
  rfl

def bridge : Bridge F G pt where
  send z _ b _ _ h _ _ x := (k.app z.1 b).app _ (along F z h x)
  nat z _ b _ _ h _ _ _ f x := by
    unfold along obj
    rw [row_nat _ h]
    exact NatTrans.naturality_apply (k.app z.1 _) _ _
  reindex z _ f a b _ _ h i j :=
    congrRow (obj_pull F z f a) (obj_pull F z f b) (obj_pull G z f b)
      (along_pull F z f h) (k.reindex z.1 f b)
  before z _ _ c _ _ _ _ h g d e _ _ _ x :=
    congrArg ((k.app z.1 c).app _) ((F.app _ z.1).comp _ _ _ _ _ _ _ h g d e x)
  after z _ _ c _ _ _ _ h g d e _ _ _ x := by
    exact (congrArg ((k.app z.1 c).app _) ((F.app _ z.1).comp _ _ _ _ _ _ _ h g d e x)).trans
      (k.comm z.1 g _)

def arrow : K ⟶ Arr S.{u} :=
  curry ((β_ _ _).hom ≫ (_ ◁ (ρ_ _).inv) ≫ (encode k.bridge).val)

lemma start : k.arrow ≫ src _ = F := by
  rw [src,← end_uncurry,arrow,uncurry_curry]
  exact congrArg ((ρ_ K).inv ≫ ·) (encode k.bridge).property.1

lemma finish : k.arrow ≫ tgt _ = G := by
  rw [tgt,← end_uncurry,arrow,uncurry_curry]
  exact congrArg ((ρ_ K).inv ≫ ·) (encode k.bridge).property.2

def constCell (x : Vertex K) : At K pt ⦋1⦌ :=
  ((SSet.const (X := Δ[1]) x).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
    stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),PUnit.unit)

lemma read (x : Vertex K) :
    readSimplex (SSet.const (k.arrow.app _ x)) = cell k.bridge (constCell x) := by
  rw [readSimplex,← SSet.const_comp,arrow,uncurry_natural_left,uncurry_curry]
  rfl

private lemma degRow {n : SimplexCategory} {s : Flag ⦋1⦌ n} (h : Admissible 0 1 s)
    {U : CS.{u} ⦋1⦌} {Z X Y : V.{u}} {q : (U.ob 1).val ⟶ Z.val}
    {p : X.val ⟶ Y.val} (a : U = spaceSimplex X ⦋1⦌) (b : Z = Y) (e : HEq q p) :
    HEq (fun t => q.app _ (row U h t)) (row (edge X Y p) h) := by
  subst U Z
  have r : q = p := eq_of_heq e
  subst q
  rfl

lemma readEdge (x : Vertex K) (X Y : V.{u}) (p : X.val ⟶ Y.val)
    (a : F.app _ (constCell x).1 = spaceSimplex X ⦋1⦌)
    (b : G.app _ (constCell x).1 = spaceSimplex Y ⦋1⦌)
    (e : HEq (k.app (constCell x).1 1) p) :
    readSimplex (SSet.const (k.arrow.app _ x)) = edge X Y p := by
  rw [read]
  apply edgeExt
  · funext i
    change Fin 2 at i
    fin_cases i
    · have eq := congrArg (fun v : CS ⦋1⦌ => v.ob 0) a
      exact eq
    · have eq := congrArg (fun v : CS ⦋1⦌ => v.ob 1) b
      exact eq
  · intro m s h
    change HEq (action k.bridge (constCell x) h) _
    exact (cross k.bridge _ h rfl rfl).trans
      (degRow h a (congrArg (fun v : CS ⦋1⦌ => v.ob 1) b) e)

end Transformation
end Strict

namespace Strict
open MotMappingCore.LongHom Triangle Products Opposite
variable {n : SimplexCategory}

abbrev vtx (X : V.{u}) : Vertex S := spaceSimplex X ⦋0⦌
def times (X Y : V.{u}) : V.{u} :=
  ⟨X.val ⊗ Y.val, by have := X.property; have := Y.property; exact productKan⟩

def tensor (x y : CS.{u} n) : CS n where
  ob i := times (x.ob i) (y.ob i)
  act i j m s h := CartesianMonoidalCategory.lift
    ((_ ◁ fst _ _) ≫ x.act i j m s h) ((_ ◁ snd _ _) ≫ y.act i j m s h)
  inv _ _ _ _ _ e := by contradiction
  natural i j m s h l f g := by rw [x.natural i j m s h l f g,y.natural i j m s h l f g]; rfl
  unit i m s h hs z := Prod.ext (x.unit _ _ _ h hs z.1) (y.unit _ _ _ h hs z.2)
  comp i j k m s t r h g d u z := Prod.ext (x.comp _ _ _ _ _ _ _ h g d u z.1)
    (y.comp _ _ _ _ _ _ _ h g d u z.2)

def mul : S.{u} ⊗ S ⟶ S.{u} where
  app _ := ↾fun x => tensor x.1 x.2
  naturality _ _ _ := rfl

def diagTrans : Transformation (𝟙 S.{u}) (dup _ ≫ mul) where
  app _ _ := CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)
  reindex _ _ _ := HEq.rfl
  comm := by intros; rfl

def firstTrans : Transformation (mul ≫ dup _ ≫ fst _ _) (fst S.{u} S) where
  app _ _ := fst _ _
  reindex _ _ _ := HEq.rfl
  comm := by intros; rfl

def secondTrans : Transformation (mul ≫ dup _ ≫ snd _ _) (snd S.{u} S) where
  app _ _ := snd _ _
  reindex _ _ _ := HEq.rfl
  comm := by intros; rfl

def joinArr (a : T ⟶ Arr A) (b : T ⟶ Arr C) : T ⟶ Arr (A ⊗ C) :=
  curry (CartesianMonoidalCategory.lift (uncurry a) (uncurry b))

lemma join_fst (a : T ⟶ Arr A) (b : T ⟶ Arr C) :
    joinArr a b ≫ act (fst _ _) = a := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,joinArr,uncurry_curry,lift_fst]

lemma join_snd (a : T ⟶ Arr A) (b : T ⟶ Arr C) :
    joinArr a b ≫ act (snd _ _) = b := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,joinArr,uncurry_curry,lift_snd]

def projections : S.{u} ⊗ S ⟶ Arr (S ⊗ S) :=
  joinArr firstTrans.arrow secondTrans.arrow

lemma prSource : projections ≫ src _ = mul.{u} ≫ dup _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [src,← ev,projections,join_fst,Category.assoc]; exact firstTrans.start
  · rw [src,← ev,projections,join_snd,Category.assoc]; exact secondTrans.start

lemma prTarget : projections ≫ tgt _ = 𝟙 (S.{u} ⊗ S) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [tgt,← ev,projections,join_fst,Category.id_comp]; exact firstTrans.finish
  · rw [tgt,← ev,projections,join_snd,Category.id_comp]; exact secondTrans.finish

lemma joinComp {a b c : T ⟶ Arr (A ⊗ C)}
    (h : Composite (a ≫ act (fst _ _)) (b ≫ act (fst _ _)) (c ≫ act (fst _ _)))
    (k : Composite (a ≫ act (snd _ _)) (b ≫ act (snd _ _)) (c ≫ act (snd _ _))) :
    Composite a b c := by
  obtain ⟨v,l,r,d⟩ := h
  obtain ⟨w,i,j,u⟩ := k
  let z := curry (CartesianMonoidalCategory.lift (uncurry v) (uncurry w))
  have hf : z ≫ (ihom Δ[2]).map (fst _ _) = v := by
    apply uncurry_injective; unfold z; rw [uncurry_natural_right,uncurry_curry,lift_fst]
  have hg : z ≫ (ihom Δ[2]).map (snd _ _) = w := by
    apply uncurry_injective; unfold z; rw [uncurry_natural_right,uncurry_curry,lift_snd]
  have eq (n : Fin 3) (p : T ⟶ Arr (A ⊗ C))
      (x : v ≫ edgeRestriction _ n = p ≫ act (fst _ _))
      (y : w ≫ edgeRestriction _ n = p ≫ act (snd _ _)) :
      z ≫ edgeRestriction _ n = p := by
    apply uncurry_injective
    apply CartesianMonoidalCategory.hom_ext
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (by rw [← facePost,hf]; exact x)
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (by rw [← facePost,hg]; exact y)
  exact ⟨z,eq _ _ l i,eq _ _ r j,eq _ _ d u⟩

abbrev diagMap (X : V.{u}) : X.val ⟶ (times X X).val :=
  CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)

lemma tensorConst (X Y : V.{u}) (n : SimplexCategory) :
    tensor (spaceSimplex X n) (spaceSimplex Y n) = spaceSimplex (times X Y) n := by
  apply row_ext _ _ rfl
  intro i j m s h
  rfl

lemma diagRead (X : V.{u}) :
    readSimplex (SSet.const (diagTrans.arrow.app _ (vtx X))) = edge X (times X X) (diagMap X) :=
  diagTrans.readEdge _ _ _ _ rfl (tensorConst _ _ _) HEq.rfl

lemma firstRead (X Y : V.{u}) :
    readSimplex (SSet.const (firstTrans.arrow.app _ (vtx X,vtx Y))) =
      edge (times X Y) X (fst _ _) :=
  firstTrans.readEdge _ _ _ _ (tensorConst _ _ _) rfl HEq.rfl

lemma secondRead (X Y : V.{u}) :
    readSimplex (SSet.const (secondTrans.arrow.app _ (vtx X,vtx Y))) =
      edge (times X Y) Y (snd _ _) :=
  secondTrans.readEdge _ _ _ _ (tensorConst _ _ _) rfl HEq.rfl

lemma prRead (X Y : V.{u}) :
    readSimplex (SSet.const (projections.app _ (vtx X,vtx Y))) =
    ((edge (times X Y) X (fst _ _),edge (times X Y) Y (snd _ _)) : (S ⊗ S) _⦋1⦌) := by
  apply Prod.ext
  · change (fst S S).app _ (readSimplex (SSet.const (projections.app _ (vtx X,vtx Y)))) = _
    rw [← readAct,← SSet.const_comp (g := projections),Category.assoc,projections,join_fst,SSet.const_comp]
    exact firstRead X Y
  · change (snd S S).app _ (readSimplex (SSet.const (projections.app _ (vtx X,vtx Y)))) = _
    rw [← readAct,← SSet.const_comp (g := projections),Category.assoc,projections,join_snd,SSet.const_comp]
    exact secondRead X Y

lemma dupLaw (X : V.{u}) :
    Composite (SSet.const (X := pt) (diagTrans.arrow.app _ (vtx X)) ≫ act (dup _))
      (SSet.const (projections.app _ ((dup S).app _ (vtx X))))
      (still (SSet.const ((dup S).app _ (vtx X)))) := by
  apply joinComp
  · rw [actComp,← SSet.const_comp (g := projections),Category.assoc _ projections,
      projections,join_fst,SSet.const_comp,stillPost,SSet.const_comp]
    apply composite X _ (diagMap X) (fst _ _) rfl
    · rw [← SSet.const_comp (g := act _),readAct,diagRead]; rfl
    · exact firstRead X X
  · rw [actComp,← SSet.const_comp (g := projections),Category.assoc _ projections,
      projections,join_snd,SSet.const_comp,stillPost,SSet.const_comp]
    apply composite X _ (diagMap X) (snd _ _) rfl
    · rw [← SSet.const_comp (g := act _),readAct,diagRead]; rfl
    · exact secondRead X X

lemma tensorEdge {X Y U W : V.{u}} (p : X.val ⟶ Y.val) (q : U.val ⟶ W.val) :
    tensor (edge X Y p) (edge U W q) = edge (times X U) (times Y W) (p ⊗ₘ q) := by
  apply edgeExt
  · funext i; change Fin 2 at i; fin_cases i <;> rfl
  · intros; rfl

lemma mulLaw (X Y : V.{u}) :
    Composite (SSet.const (X := pt) (diagTrans.arrow.app _ (mul.app _ (vtx X,vtx Y))))
      (SSet.const (projections.app _ (vtx X,vtx Y)) ≫ act mul)
      (still (SSet.const (mul.app _ (vtx X,vtx Y)))) := by
  have h : mul.app _ (vtx X,vtx Y) = vtx (times X Y) := tensorConst _ _ _
  rw [h]
  apply composite _ _ (diagMap (times X Y)) (fst X.val Y.val ⊗ₘ snd X.val Y.val) rfl
  · exact diagRead _
  · rw [readAct,prRead]
    exact tensorEdge (X := times X Y) (Y := X) (U := times X Y) (W := Y) _ _

theorem mulAdj : Adj (dup S.{u}) mul := by
  have : S.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (S.{u} ⊗ S).Quasicategory := productQuasi
  apply Triangle.adj diagTrans.arrow projections diagTrans.start diagTrans.finish prSource prTarget
  constructor
  · intro x
    rw [MotMappingEnriched.vertex_eq x]
    exact dupLaw _
  · rintro ⟨x,y⟩
    rw [MotMappingEnriched.vertex_eq x,MotMappingEnriched.vertex_eq y]
    exact mulLaw _ _
end Strict

namespace Strict
open MotMappingCore.LongHom Triangle Products Opposite
open MotMappingExistence.Crossing (preFlag)
variable {n m l : SimplexCategory}
variable {P Q U : SSet.{u}}

abbrev evalMap (P Q : SSet.{u}) := uncurry (𝟙 (Mapping P Q))
def value (a : (Mapping P Q).obj (op m)) (p : P.obj (op m)) :=
  (evalMap P Q).app _ (p,a)

lemma valueCurry (f : P ⊗ U ⟶ Q) (a : U.obj (op m)) (p : P.obj (op m)) :
    value ((curry f).app _ a) p = f.app _ (p,a) := by
  have h : (P ◁ curry f) ≫ evalMap P Q = f := by
    rw [evalMap,← uncurry_natural_left,Category.comp_id,uncurry_curry]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op m)) (show (P ⊗ U).obj (op m) from (p,a))

lemma valueExt {a b : (Mapping P Q).obj (op m)}
    (h : ∀ (l : SimplexCategory) (f : l ⟶ m) (p : P.obj (op l)),
      value ((Mapping P Q).map f.op a) p = value ((Mapping P Q).map f.op b) p) :
    a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have eq (c : (Mapping P Q).obj (op m)) :
      uncurry (SSet.yonedaEquiv.symm c) = (P ◁ SSet.yonedaEquiv.symm c) ≫ evalMap P Q := by
    rw [evalMap,← uncurry_natural_left,Category.comp_id]
  rw [eq,eq]
  ext l z
  exact h l.unop (stdSimplex.objEquiv z.2) z.1

def pow (X Y : V.{u}) : V.{u} :=
  ⟨Mapping X.val Y.val,by have := Y.property; infer_instance⟩

def expAct (P : SSet.{u}) (d : Mot.Family m Q U) :
    Mot.Family m (Mapping P Q) (Mapping P U) :=
  curry (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) ((P ◁ snd _ _) ≫ evalMap P Q) ≫ d)

lemma valueExp (d : Mot.Family m Q U) (a : (Mapping P Q).obj (op m)) (p : P.obj (op m)) :
    value (run (expAct P d) a) p = run d (value a p) := by
  unfold expAct run
  rw [valueCurry]; rfl

lemma expPre (P : SSet.{u}) (d : Mot.Family m Q U) (f : l ⟶ m) :
    expAct P ((stdSimplex.map f ▷ _) ≫ d) = (stdSimplex.map f ▷ _) ≫ expAct P d := by
  apply uncurry_injective
  rw [uncurry_natural_left,expAct,expAct,uncurry_curry,uncurry_curry]
  rfl

lemma restrictExp (d : Mot.Family m Q U) (a : (Mapping P Q).obj (op m)) (f : l ⟶ m) :
    (Mapping P U).map f.op (run (expAct P d) a) =
    run (expAct P ((stdSimplex.map f ▷ _) ≫ d)) ((Mapping P Q).map f.op a) := by
  rw [expPre,MotMappingExistence.Crossing.runRestricted]

def powerCell (X : V.{u}) (z : CS.{u} n) : CS n where
  ob i := pow X (z.ob i)
  act i j m s h := expAct X.val (z.act i j m s h)
  inv _ _ _ _ _ e := by contradiction
  natural i j m s h l f k := by rw [z.natural _ _ _ _ h _ f k,expPre]; rfl
  unit i m s h u a := by
    apply valueExt
    intro l f p
    rw [restrictExp,valueExp,← z.natural _ _ _ _ h _ f (preFlag h f)]
    exact z.unit _ _ _ _ (fun j => u _) _
  comp i j k m s t r h g d e a := by
    apply valueExt
    intro l f p
    rw [restrictExp,restrictExp,restrictExp,valueExp,valueExp,valueExp,
      ← z.natural _ _ _ _ h _ f (preFlag h f),← z.natural _ _ _ _ g _ f (preFlag g f),
      ← z.natural _ _ _ _ d _ f (preFlag d f)]
    exact z.comp _ _ _ _ _ _ _ (preFlag h f) (preFlag g f) (preFlag d f) (fun j => e _) _

def power (X : V.{u}) : S.{u} ⟶ S.{u} where
  app _ := ↾fun z => powerCell X z
  naturality _ _ _ := rfl

variable (X : V.{u})
def left : S.{u} ⟶ S.{u} :=
  CartesianMonoidalCategory.lift (SSet.const (vtx X)) (𝟙 S) ≫ mul
def unitMap (Y : V.{u}) : Y.val ⟶ Mapping X.val (times X Y).val :=
  curry (𝟙 (times X Y).val)

lemma unitValue (Y : V.{u}) (x : X.val.obj (op m)) (y : Y.val.obj (op m)) :
    value (P := X.val) (Q := X.val ⊗ Y.val) ((unitMap X Y).app _ y) x = (x,y) :=
  valueCurry (𝟙 (X.val ⊗ Y.val)) y x

lemma triangleLeft (Y : V.{u}) :
    (X.val ◁ unitMap X Y) ≫ evalMap X.val (times X Y).val = 𝟙 (X.val ⊗ Y.val) := by
  rw [evalMap,← uncurry_natural_left,Category.comp_id,unitMap,uncurry_curry]; rfl

lemma unitAction {Y Z : V.{u}} (d : Mot.Family m Y.val Z.val) (y : Y.val.obj (op m)) :
    (unitMap X Z).app _ (run d y) =
      run (expAct X.val (CartesianMonoidalCategory.lift (snd _ _ ≫ fst X.val Y.val)
        ((_ ◁ snd X.val Y.val) ≫ d))) ((unitMap X Y).app _ y) := by
  have e : d ≫ unitMap X Z =
      (_ ◁ unitMap X Y) ≫ expAct X.val (CartesianMonoidalCategory.lift
        (snd _ _ ≫ fst X.val Y.val) ((_ ◁ snd X.val Y.val) ≫ d)) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_left,expAct,uncurry_curry]
    rw [show uncurry (unitMap X Z) = (X.val ◁ unitMap X Z) ≫ evalMap X.val (times X Z).val from by rw [evalMap,← uncurry_natural_left,Category.comp_id]]
    rw [triangleLeft,Category.comp_id]
    ext n z
    exact Prod.ext rfl (congrArg (fun t => d.app _ (z.2.1,t))
      (congrArg Prod.snd (unitValue X Y z.1 z.2.2)).symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op m))
    (show (stdSimplex.obj m ⊗ Y.val).obj (op m) from (stdSimplex.objEquiv.symm (𝟙 m),y))

def unit : Transformation (𝟙 S.{u}) (left X ≫ power X) where
  app z i := unitMap X (z.ob i)
  reindex _ _ _ := HEq.rfl
  comm z i j _ h y := unitAction X (Y := z.ob i) (Z := z.ob j) (z.act _ _ _ _ h) y

def counit : Transformation (power X ≫ left X) (𝟙 S.{u}) where
  app z i := evalMap X.val (z.ob i).val
  reindex _ _ _ := HEq.rfl
  comm z _ _ _ h y := valueExp (z.act _ _ _ _ h) y.2 y.1

lemma powerConst (Y : V.{u}) (n : SimplexCategory) :
    powerCell X (spaceSimplex Y n) = spaceSimplex (pow X Y) n := by
  refine row_ext _ _ ?_ ?_
  · rfl
  intro i j m s h
  apply heq_of_eq
  funext a
  apply valueExt
  intro l f p
  change value ((Mapping X.val Y.val).map f.op (run (expAct X.val (snd _ _)) a)) p =
    value ((Mapping X.val Y.val).map f.op a) p
  rw [restrictExp,valueExp]
  rfl

lemma unitRead (Y : V.{u}) :
    readSimplex (SSet.const ((unit X).arrow.app _ (vtx Y))) =
      edge Y (pow X (times X Y)) (unitMap X Y) := by
  apply Transformation.readEdge
  · rfl
  · change powerCell X (tensor (spaceSimplex X _) (spaceSimplex Y _)) = _
    rw [tensorConst,powerConst]
  · rfl

lemma counitRead (Y : V.{u}) :
    readSimplex (SSet.const ((counit X).arrow.app _ (vtx Y))) =
      edge (times X (pow X Y)) Y (evalMap X.val Y.val) := by
  apply Transformation.readEdge
  · change tensor (spaceSimplex X _) (powerCell X (spaceSimplex Y _)) = _
    rw [powerConst,tensorConst]
  · rfl
  · rfl

def postMap {Y Z : V.{u}} (f : Y.val ⟶ Z.val) :
    (pow X Y).val ⟶ (pow X Z).val := curry (evalMap X.val Y.val ≫ f)

lemma powerEdge {Y Z : V.{u}} (f : Y.val ⟶ Z.val) :
    (power X).app _ (edge Y Z f) =
      edge (pow X Y) (pow X Z) (postMap X (Y := Y) (Z := Z) f) := by
  apply edgeExt
  · funext i; change Fin 2 at i; fin_cases i <;> rfl
  · intro m s h
    apply heq_of_eq
    funext a
    apply valueExt
    intro l g p
    change value ((Mapping X.val Z.val).map g.op
        (run (expAct X.val (snd _ _ ≫ f)) a)) p =
      value ((Mapping X.val Z.val).map g.op ((curry (evalMap X.val Y.val ≫ f)).app _ a)) p
    rw [restrictExp,valueExp,← NatTrans.naturality_apply,valueCurry]
    rfl

lemma leftEdge {Y Z : V.{u}} (f : Y.val ⟶ Z.val) :
    (left X).app _ (edge Y Z f) =
      edge (times X Y) (times X Z) (X.val ◁ f) := by
  apply edgeExt
  · funext i; change Fin 2 at i; fin_cases i <;> rfl
  · intros; rfl

lemma triangleRight (Y : V.{u}) :
    unitMap X (pow X Y) ≫ postMap X (Y := times X (pow X Y)) (Z := Y) (evalMap X.val Y.val) =
      𝟙 (pow X Y).val := by
  apply uncurry_injective
  rw [uncurry_natural_left,postMap,uncurry_curry,← Category.assoc,triangleLeft,Category.id_comp]
  rfl

lemma leftLaw (Y : V.{u}) :
    Composite (SSet.const (X := pt) ((unit X).arrow.app _ (vtx Y)) ≫ act (left X))
      (SSet.const ((counit X).arrow.app _ ((left X).app _ (vtx Y))))
      (still (SSet.const ((left X).app _ (vtx Y)))) := by
  have h : (left X).app _ (vtx Y) = vtx (times X Y) := tensorConst _ _ _
  rw [h]
  apply composite (times X Y) (times X (pow X (times X Y))) _ _ (triangleLeft X Y)
  · rw [readAct,unitRead,leftEdge]
  · exact counitRead _ _

lemma rightLaw (Y : V.{u}) :
    Composite (SSet.const (X := pt) ((unit X).arrow.app _ ((power X).app _ (vtx Y))))
      (SSet.const ((counit X).arrow.app _ (vtx Y)) ≫ act (power X))
      (still (SSet.const ((power X).app _ (vtx Y)))) := by
  have h : (power X).app _ (vtx Y) = vtx (pow X Y) := powerConst _ _ _
  rw [h]
  apply composite (pow X Y) (pow X (times X (pow X Y))) _ _ (triangleRight X Y)
  · exact unitRead _ _
  · rw [readAct,counitRead,powerEdge]

theorem leftAdj : Adj (left X) (power X) := by
  have : S.{u}.Quasicategory := MotMappingCore.spaces.1
  apply Triangle.adj (unit X).arrow (counit X).arrow (unit X).start (unit X).finish
    (counit X).start (counit X).finish
  constructor
  · intro y
    rw [MotMappingEnriched.vertex_eq y]
    exact leftLaw _ _
  · intro y
    rw [MotMappingEnriched.vertex_eq y]
    exact rightLaw _ _

end Strict

namespace Products
variable {X : SSet.{u+1}}

lemma productWith [X.Quasicategory] (p : X ⊗ X ⟶ X) (h : Adj (dup X) p)
    (e : X ⊗ X ⟶ X ⊗ X) [IsIso e] (he : dup X ≫ e = dup X)
    (a b : T ⟶ X) (j : T ⟶ X ⊗ X) (hj : j ≫ e = CartesianMonoidalCategory.lift a b) :
    ProductFamily a b (j ≫ p) := by
  have : (X ⊗ X).Quasicategory := productQuasi
  obtain ⟨ε,s,t,w⟩ := h.counit
  refine ⟨(j ≫ ε) ≫ act (e ≫ pairing X),?_,?_,?_⟩
  · rw [src,ev,Category.assoc j,s,Category.assoc j,Category.assoc p,
      ← Category.assoc (dup X),he,dup_pair,Category.assoc]
  · rw [tgt,ev,Category.assoc j,t,Category.comp_id,← Category.assoc,hj,
      pairing,pairPre,lift_fst,lift_snd]
  intro z
  let y := j.app (Opposite.op ⦋0⦌) z
  obtain ⟨d,hd,hl,ht⟩ := w y
  let r := e.app (Opposite.op ⦋0⦌) y
  let f := pairDiagram (X := X) r.1 r.2
  have l : 𝟙 X ≫ diagonal bd X = dup X ≫ e ≫ pairing X := by
    rw [Category.id_comp,← Category.assoc,he,dup_pair]
  have k : 𝟙 X ≫ fixedDiagram f = SSet.const y ≫ e ≫ pairing X := by
    rw [Category.id_comp,← Category.assoc,SSet.const_comp]
    unfold f
    rw [fixedDiagram,name,pairDiagram,← Category.assoc (ρ_ _).hom,Iso.hom_inv_id,
      Category.id_comp,curry_uncurry,pairPre,SSet.comp_const,SSet.comp_const,
      pairing,pairPre,SSet.const_comp,SSet.const_comp]
    rfl
  let g : paths (dup X) (SSet.const y) ⟶ cones f := mapPaths (𝟙 X) (e ≫ pairing X) l k
  have : IsIso g := postIso _ _ _
  exact ⟨f,g.app _ d,hd,congrArg ((act (e ≫ pairing X)).app _) hl,terminalImage g d ht⟩

open Strict
theorem closedSpaces : CartesianClosedSpaces.{u} := by
  have : Strict.S.{u}.Quasicategory := MotMappingCore.spaces.1
  intro x
  rw [MotMappingEnriched.vertex_eq x]
  let X := x.ob 0
  let j := CartesianMonoidalCategory.lift (SSet.const (vtx X)) (𝟙 Strict.S)
  refine ⟨Strict.left X,Strict.power X,leftAdj X,?_,?_⟩
  · exact productWith Strict.mul mulAdj (𝟙 _) (Category.comp_id _) _ _ j (Category.comp_id _)
  · exact productWith Strict.mul mulAdj (β_ Strict.S Strict.S).hom rfl _ _ j rfl

end Products

theorem productSeparate_conditional : Expected.productSeparate.{u} :=
  Products.productSeparate_of_distributivity
    (Products.distributivityOfClosed Products.closedSpaces)

end GeoVolumeTwo.Mot.Based

theorem _root_.«GeoVolumeTwo».«Mot».«Based».«adjointPreserves» : _root_.«GeoVolumeTwo».«Mot».«Based».«Expected».«adjointPreserves» :=
  @_root_.«GeoVolumeTwo».«Mot».«Based».«adjointPreserves_conditional»
theorem _root_.«GeoVolumeTwo».«Mot».«Based».«productSeparate» : _root_.«GeoVolumeTwo».«Mot».«Based».«Expected».«productSeparate» :=
  @_root_.«GeoVolumeTwo».«Mot».«Based».«productSeparate_conditional»
