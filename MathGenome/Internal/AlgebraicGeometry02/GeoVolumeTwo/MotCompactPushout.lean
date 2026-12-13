import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactPushout
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTests
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTransport
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotCompactPushout
open Mot SSet MotCompactTransport MotCompactTests.Expected MotMappingCore
open Mot.MappingUniversal MotFilteredCompactClosure MotMappingPointwise
set_option maxHeartbeats 800000
variable {J C K L U A B T : SSet.{u}} {f : J ⟶ C} {c : Vertex (cocones f)}
  {s : Data f c}

lemma p_iff : P f c K ↔ ∀ D : K ⟶ C, (∀ k : Vertex K, PreservesAt (D.app _ k) f c) →
    PreservesAt (Named D) (f ≫ diagonal K C) ((mapCocone f (diagonal K C)).app _ c) := by
  constructor
  · intro h D hd
    obtain ⟨d,⟨u,v⟩,e⟩ := h D hd
    rwa [← show d = (mapCocone f (diagonal K C)).app _ c from Subtype.ext (Prod.ext u v)]
  · exact fun h D hd => ⟨_,⟨rfl,rfl⟩,h D hd⟩

lemma criterion [C.Quasicategory] (g : Geometry s) (D : K ⟶ C) :
    PreservesAt (Named D) (f ≫ diagonal K C) ((mapCocone f (diagonal K C)).app _ c) ↔
      Mot.WeakEquivalence (s.q D) := by
  have : (Mapping K C).Quasicategory := exponentials.2 _ _
  obtain ⟨d,⟨u,v⟩,e,_,he⟩ := (g D).1
  have ed : d = (mapCocone f (diagonal K C)).app _ c := Subtype.ext (Prod.ext u v)
  subst d
  rw [Tests.squareCriterion,← weakPre e.hom (anodyneExtensions.of_isIso _) (s.q D)]
  constructor
  · rintro ⟨p,hp,w⟩
    have eq : p = e.hom ≫ s.q D := mapExt (hp.trans he.symm)
    rwa [← eq]
  · exact fun w => ⟨_,he,w⟩

section Push
variable {M N : SSet.{u}} {a : U ⟶ L} {b : U ⟶ M} {i : L ⟶ K} {j : M ⟶ K}
  (po : IsPushout a b i j)
include po
lemma expExt {x y : T ⟶ Mapping K C}
    (l : x ≫ (pre i).app C = y ≫ (pre i).app C)
    (r : x ≫ (pre j).app C = y ≫ (pre j).app C) : x = y := by
  apply uncurry_injective
  apply (po.map (tensorRight T)).hom_ext
  · change (i ▷ T) ≫ uncurry x = (i ▷ T) ≫ uncurry y
    rw [← uncurry_pre_app,← uncurry_pre_app,l]
  · change (j ▷ T) ≫ uncurry x = (j ▷ T) ≫ uncurry y
    rw [← uncurry_pre_app,← uncurry_pre_app,r]

lemma edgeExt {x y : T ⟶ E (Mapping K C)}
    (l : x ≫ post ((pre i).app C) = y ≫ post ((pre i).app C))
    (r : x ≫ post ((pre j).app C) = y ≫ post ((pre j).app C)) : x = y := by
  apply uncurry_injective
  apply expExt po
  · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry l
  · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry r

lemma edgeGlue (x : T ⟶ E (Mapping L C)) (y : T ⟶ E (Mapping M C))
    (h : x ≫ post ((pre a).app C) = y ≫ post ((pre b).app C)) :
    ∃ z : T ⟶ E (Mapping K C), z ≫ post ((pre i).app C) = x ∧
      z ≫ post ((pre j).app C) = y := by
  have w : (a ▷ _) ≫ uncurry (uncurry x) = (b ▷ _) ≫ uncurry (uncurry y) := by
    rw [← uncurry_pre_app,← uncurry_pre_app,← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg (fun t => uncurry (uncurry t)) h
  let t := po.map (tensorRight (Δ[1] ⊗ T))
  refine ⟨curry (curry (t.desc _ _ w)),?_,?_⟩
  · apply uncurry_injective
    rw [post,uncurry_natural_right,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry]
    exact t.inl_desc _ _ w
  · apply uncurry_injective
    rw [post,uncurry_natural_right,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry]
    exact t.inr_desc _ _ w
end Push

structure Move (s : Data f c) (R : J.Subcomplex) where
  k : Vertex J
  t : ∀ {K : SSet.{u}} (D : K ⟶ C), Piece (f := f) (c := c) R D ⟶ V f c D k
  fac : ∀ {K : SSet.{u}} (D : K ⟶ C), t D ≫ s.stage D k = second _ _ ≫ s.q D
  slide : ∀ {K : SSet.{u}} (D : K ⟶ C),
    Slide (s.q D) (second R.ι (π f c D)) (t D ≫ s.inc D k)
  nat : ∀ {K : SSet.{u}} (D : K ⟶ C) {U : SSet.{u}} (i : U ⟶ K) {T : SSet.{u}}
      (b : T ⟶ Piece (f := f) (c := c) R D) (d : T ⟶ Piece (f := f) (c := c) R (i ≫ D)),
      b ≫ first _ _ = d ≫ first _ _ → b ≫ second _ _ ≫ s.rx D i = d ≫ second _ _ →
      b ≫ t D ≫ s.rv D i k = d ≫ t (i ≫ D)

lemma moveExists {κ : Cardinal.{v}} (reg : κ.IsRegular) (fil : FilteredAt κ J)
    (tr : Transport s) (R : J.Subcomplex) [R.toSSet.Finite] : Nonempty (Move s R) := by
  obtain ⟨a⟩ := fil.2 R.toSSet (hasCardinalLT_of_finite _ _ reg.aleph0_le) R.ι
  obtain ⟨t,h⟩ := tr R a
  exact ⟨⟨_,@t,fun D => (h D).1,fun D => (h D).2.1,fun D => (h D).2.2⟩⟩

variable {R : J.Subcomplex}
def pieceMap (D : K ⟶ C) (R : J.Subcomplex) :
    (R.preimage (π f c D) : SSet) ⟶ Piece (f := f) (c := c) R D :=
  pairOver (R.fromPreimage _) (Subcomplex.ι _) rfl

lemma slidePre {Z Y : SSet.{u}} {p : Z ⟶ Y} {x y : A ⟶ Z}
    (h : Slide p x y) (m : T ⟶ A) : Slide p (m ≫ x) (m ≫ y) := by
  obtain ⟨H,l,r,w⟩ := h
  exact ⟨(m ▷ _) ≫ H,by rw [ι₀_comp_assoc,l],by rw [ι₁_comp_assoc,r],
    by rw [Category.assoc,w,whiskerRight_fst_assoc,Category.assoc]⟩

lemma supportLift (g : Geometry s) (z : Move s R) (D : K ⟶ C)
    {m : A ⟶ B} {a : A ⟶ X f c D} {b : B ⟶ Y f c D}
    (h : StrictSupport (π f c D) (s.q D) m a b R)
    (p : A ⟶ Piece (f := f) (c := c) R D) (hp : p ≫ second _ _ = a) :
    ∃ l : B ⟶ V f c D z.k, m ≫ l = p ≫ z.t D ∧ l ≫ s.stage D z.k = b := by
  obtain ⟨u,hu,h⟩ := h
  have e : u ≫ pieceMap D R = p := by
    apply over_ext
    · apply (cancel_mono R.ι).mp
      rw [Category.assoc p]
      have w := (fiberProductSquare R.ι (π f c D)).w
      rw [w,← Category.assoc p,hp,← hu]
      rfl
    · rw [hp]; exact hu
  rw [← e,Category.assoc]
  exact h ⟨_,(g D).2.2 z.k |>.1⟩ (pieceMap D R ≫ z.t D) (s.stage D z.k)
    ((g D).2.2 z.k).2.1 (by rw [Category.assoc,z.fac]; rfl)

lemma finSup (R S : J.Subcomplex) [R.toSSet.Finite] [S.toSSet.Finite] :
    (R ⊔ S).toSSet.Finite := by
  rw [← show (⨆ b : Bool, if b then R else S) = R ⊔ S by simp [iSup_bool_eq]]
  apply (finite_iSup_iff _).mpr
  rintro (_|_) <;> simp <;> infer_instance


lemma pieceExt {D : K ⟶ C} {x y : A ⟶ Piece (f := f) (c := c) R D}
    (h : x ≫ second _ _ = y ≫ second _ _) : x = y := by
  apply over_ext _ h
  apply (cancel_mono R.ι).mp
  rw [Category.assoc,Category.assoc,(fiberProductSquare R.ι (π f c D)).w,
    ← Category.assoc,h,Category.assoc]

open MotKan in
lemma cylinder {Z Y : SSet.{u}} (S : B.Subcomplex) (p : Z ⟶ Y)
    (x y : B ⟶ Z) (b : B ⟶ Y)
    (l : x ≫ p = b) (r : y ≫ p = b) (e : S.ι ≫ x = S.ι ≫ y) :
    let W := S.unionProd (SSet.boundary 1)
    ∃ (a : (W : SSet) ⟶ Z) (u v : B ⟶ (W : SSet)) (w : (S : SSet) ⊗ Δ[1] ⟶ (W : SSet)),
      a ≫ p = W.ι ≫ fst _ _ ≫ b ∧
      u ≫ W.ι = ι₀ ∧ v ≫ W.ι = ι₁ ∧ w ≫ W.ι = S.ι ▷ _ ∧
      u ≫ a = x ∧ v ≫ a = y ∧ w ≫ a = fst _ _ ≫ S.ι ≫ x := by
  let T := SSet.boundary.{u} 1
  let po := Subcomplex.unionProd.isPushout S T
  have h : (S.ι ▷ (T : SSet)) ≫ both x y = ((S : SSet) ◁ T.ι) ≫ fst _ _ ≫ S.ι ≫ x := by
    apply both_ext
    · rfl
    · exact e.symm
  refine ⟨po.desc _ _ h,ins _ 0 ≫ Subcomplex.unionProd.ι₁ S T,
    ins _ 1 ≫ Subcomplex.unionProd.ι₁ S T,Subcomplex.unionProd.ι₂ S T,?_,rfl,rfl,rfl,
    ?_,?_,po.inr_desc _ _ h⟩
  · apply po.hom_ext
    · rw [← Category.assoc,po.inl_desc]
      apply both_ext
      · exact l
      · exact r
    · rw [← Category.assoc,po.inr_desc,Category.assoc,Category.assoc,l]
      rfl
  · rw [Category.assoc,po.inl_desc]; rfl
  · rw [Category.assoc,po.inl_desc]; rfl

lemma piecePre {D : K ⟶ C} {x y : A ⟶ Piece (f := f) (c := c) R D}
    (z : Move s R) (h : x ≫ second _ _ = y ≫ second _ _) :
    x ≫ z.t D = y ≫ z.t D := by rw [pieceExt h]

lemma monoInc (n : Natural s) (D : K ⟶ C) (k : Vertex J) : Mono (s.inc D k) := by
  constructor
  intro T x y h
  exact ((n.1 D).2.2.2 k).2.2.2 (x ≫ s.inc D k)
    (by rw [Category.assoc,((n.1 D).2.2.2 k).1,comp_const]) |>.unique rfl h.symm

lemma stageNat (n : Natural s) (D : K ⟶ C) (i : L ⟶ K) (k : Vertex J) :
    s.rv D i k ≫ s.stage (i ≫ D) k = s.stage D k ≫ s.ry D i := by
  rw [Data.stage,Data.stage,← Category.assoc,(n.2 D i).2.2.2.2.1 k,
    Category.assoc,(n.2 D i).2.2.2.1,Category.assoc]


structure Res (s : Data f c) (D : K ⟶ C) (F : L ⟶ C) (i : L ⟶ K) where
  x : X f c D ⟶ X f c F
  y : Y f c D ⟶ Y f c F
  v : ∀ k, V f c D k ⟶ V f c F k
  idx : x ≫ π f c F = π f c D
  ed : x ≫ edge f c F = edge f c D ≫ post ((pre i).app (E C))
  ey : y ≫ forgetY f c F = forgetY f c D ≫ post ((pre i).app C)
  cmp : x ≫ s.q F = s.q D ≫ y
  inc : ∀ k, v k ≫ s.inc F k = s.inc D k ≫ x
  move : ∀ {R : J.Subcomplex} (z : Move s R) {T : SSet.{u}}
      (p : T ⟶ Piece (f := f) (c := c) R D) (r : T ⟶ Piece (f := f) (c := c) R F),
      p ≫ second _ _ ≫ x = r ≫ second _ _ →
      p ≫ z.t D ≫ v z.k = r ≫ z.t F

def res (n : Natural s) (D : K ⟶ C) (i : L ⟶ K) :
    Res s D (i ≫ D) i where
  x := s.rx D i
  y := s.ry D i
  v := s.rv D i
  idx := (n.2 D i).1
  ed := (n.2 D i).2.1
  ey := (n.2 D i).2.2.1
  cmp := (n.2 D i).2.2.2.1
  inc := (n.2 D i).2.2.2.2.1
  move := by
    intro R z T p r e
    apply z.nat D i p r _ e
    apply (cancel_mono R.ι).mp
    rw [Category.assoc,Category.assoc,(fiberProductSquare R.ι (π f c D)).w,
      (fiberProductSquare R.ι (π f c (i ≫ D))).w,← Category.assoc r,← e,
      Category.assoc,Category.assoc,(n.2 D i).1]

lemma resOfEq (n : Natural s) (D : K ⟶ C) (i : L ⟶ K) (F : L ⟶ C)
    (e : i ≫ D = F) : Nonempty (Res s D F i) := by
  subst F
  exact ⟨res n D i⟩

lemma resStage {D : K ⟶ C} {F : L ⟶ C} {i : L ⟶ K} (r : Res s D F i) (k : Vertex J) :
    r.v k ≫ s.stage F k = s.stage D k ≫ r.y := by
  rw [Data.stage,Data.stage,← Category.assoc,r.inc,Category.assoc,r.cmp,Category.assoc]

lemma diagPre (i : L ⟶ K) : diagonal K C ≫ (pre i).app C = diagonal L C := by
  rw [diagonal,curry_pre_app]; rfl

lemma namedPre (i : L ⟶ K) (D : K ⟶ C) : ((pre i).app C).app _ (Named D) = Named (i ≫ D) := by
  have h : name D ≫ (pre i).app C = name (i ≫ D) := by
    rw [name,curry_pre_app]; rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit

section Square
variable {M : SSet.{u}} {a : U ⟶ L} {b : U ⟶ M} {i : L ⟶ K} {j : M ⟶ K}
  (po : IsPushout a b i j) (n : Natural s) (D : K ⟶ C)
  (r : Res s (i ≫ D) (b ≫ j ≫ D) a)
include po n
lemma squareX (r : Res s (i ≫ D) (b ≫ j ≫ D) a) :
    s.rx D i ≫ r.x = s.rx D j ≫ s.rx (j ≫ D) b := by
  apply over_ext
  · change _ ≫ π f c _ = _ ≫ π f c _
    rw [Category.assoc,Category.assoc,r.idx,(n.2 D i).1,(n.2 _ b).1,(n.2 D j).1]
  · change _ ≫ edge f c _ = _ ≫ edge f c _
    rw [Category.assoc,Category.assoc,r.ed,(n.2 _ b).2.1,← Category.assoc,
      (n.2 D i).2.1,← Category.assoc (s.rx D j),(n.2 D j).2.1,
      Category.assoc,Category.assoc,post,post,post,post,← Functor.map_comp,← Functor.map_comp,
      ← NatTrans.comp_app,← NatTrans.comp_app,← pre_map,← pre_map,po.w]

lemma squareY (r : Res s (i ≫ D) (b ≫ j ≫ D) a) 
    (k : Vertex J) (x : T ⟶ V f c (i ≫ D) k) (y : T ⟶ V f c (j ≫ D) k)
    (d : T ⟶ Y f c D)
    (hx : x ≫ s.stage _ k = d ≫ s.ry D i) (hy : y ≫ s.stage _ k = d ≫ s.ry D j) :
    x ≫ r.v k ≫ s.stage _ k = y ≫ s.rv _ b k ≫ s.stage _ k := by
  rw [resStage,stageNat n,← Category.assoc x,hx,← Category.assoc y,hy]
  -- The equality on targets follows by testing the underlying arrows.
  apply mapExt
  change _ ≫ forgetY f c _ = _ ≫ forgetY f c _
  simp only [Category.assoc,r.ey,(n.2 _ b).2.2.1]
  rw [← Category.assoc (s.ry D i),(n.2 D i).2.2.1,← Category.assoc (s.ry D j),
    (n.2 D j).2.2.1,Category.assoc,Category.assoc (forgetY _ _ _),post,post,post,post,
    ← Functor.map_comp,← Functor.map_comp,← NatTrans.comp_app,← NatTrans.comp_app,
    ← pre_map,← pre_map,po.w]
end Square

section Square
variable {M : SSet.{u}} {a : U ⟶ L} {b : U ⟶ M} {i : L ⟶ K} {j : M ⟶ K}
  (po : IsPushout a b i j) (n : Natural s) (D : K ⟶ C)
include po n

lemma xExt {x y : T ⟶ X f c D}
    (h : x ≫ s.rx D i = y ≫ s.rx D i) (e : x ≫ s.rx D j = y ≫ s.rx D j) : x = y := by
  apply over_ext
  · change x ≫ π f c D = y ≫ π f c D
    rw [← (n.2 D i).1,← Category.assoc,h,Category.assoc]
  · apply edgeExt po
    · change (x ≫ edge f c D) ≫ _ = (y ≫ edge f c D) ≫ _
      rw [Category.assoc,Category.assoc,← (n.2 D i).2.1,← Category.assoc,h,Category.assoc]
    · change (x ≫ edge f c D) ≫ _ = (y ≫ edge f c D) ≫ _
      rw [Category.assoc,Category.assoc,← (n.2 D j).2.1,← Category.assoc,e,Category.assoc]

lemma yExt {x y : T ⟶ Y f c D}
    (h : x ≫ s.ry D i = y ≫ s.ry D i) (e : x ≫ s.ry D j = y ≫ s.ry D j) : x = y := by
  apply mapExt
  apply edgeExt po
  · change (x ≫ forgetY f c D) ≫ _ = (y ≫ forgetY f c D) ≫ _
    rw [Category.assoc,Category.assoc,← (n.2 D i).2.2.1,← Category.assoc,h,Category.assoc]
  · change (x ≫ forgetY f c D) ≫ _ = (y ≫ forgetY f c D) ≫ _
    rw [Category.assoc,Category.assoc,← (n.2 D j).2.2.1,← Category.assoc,e,Category.assoc]

omit po n in
lemma endsLocal (i : L ⟶ K) (x : T ⟶ X f c (i ≫ D)) (z : T ⟶ E (Mapping K (E C)))
    (l : T ⟶ J) (h : z ≫ post ((pre i).app (E C)) = x ≫ edge f c _)
    (w : x ≫ π f c _ = l) :
    (z ≫ evalAt _ 1 0) ≫ (pre i).app _ = (l ≫ SSet.const (startD D)) ≫ (pre i).app _ ∧
    (z ≫ evalAt _ 1 1) ≫ (pre i).app _ = (l ≫ finishD f c K) ≫ (pre i).app _ := by
  rw [← ev,← ev]
  change z ≫ act _ = _ at h
  rw [h,← w]
  constructor
  · rw [Category.assoc _ (SSet.const _),const_comp,startD,namedPre]
    exact (endsOf x).1
  · rw [Category.assoc _ (finishD _ _ _),finishD,Category.assoc (legs f c),diagPre]
    exact (endsOf x).2

lemma xGlue (r : Res s (i ≫ D) (b ≫ j ≫ D) a)
    (x : T ⟶ X f c (i ≫ D)) (y : T ⟶ X f c (j ≫ D))
    (h : x ≫ r.x = y ≫ s.rx (j ≫ D) b) :
    ∃ z : T ⟶ X f c D, z ≫ s.rx D i = x ∧ z ≫ s.rx D j = y := by
  have w : y ≫ π f c _ = x ≫ π f c _ := by
    rw [← r.idx,← Category.assoc x,h,Category.assoc,(n.2 _ b).1]
  obtain ⟨z,hz,kz⟩ := edgeGlue po (x ≫ edge f c _) (y ≫ edge f c _) (by
    rw [Category.assoc,Category.assoc,← r.ed,← (n.2 _ b).2.1,← Category.assoc,h,Category.assoc])
  have l := endsLocal D i x z _ hz rfl
  have t := endsLocal D j y z _ kz w
  refine ⟨pack (x ≫ π f c _) z (expExt po l.1 t.1) (expExt po l.2 t.2),?_,?_⟩
  · apply over_ext
    · change _ ≫ π f c _ = _
      rw [Category.assoc,(n.2 D i).1]; rfl
    · change _ ≫ edge f c _ = _
      rw [Category.assoc,(n.2 D i).2.1]; exact hz
  · apply over_ext
    · change _ ≫ π f c _ = _
      rw [Category.assoc,(n.2 D j).1]; exact w.symm
    · change _ ≫ edge f c _ = _
      rw [Category.assoc,(n.2 D j).2.1]; exact kz
end Square


def atStage (s : Data f c) (D : K ⟶ C) (k : Vertex J)
    (r : T ⟶ (R : SSet)) (hr : r ≫ R.ι = SSet.const k) (x : T ⟶ V f c D k)
    (n : Natural s) : T ⟶ Piece (f := f) (c := c) R D :=
  pairOver r (x ≫ s.inc D k) (by rw [hr,Category.assoc,((n.1 D).2.2.2 k).1,comp_const])

lemma nextStage {κ : Cardinal.{v}} (reg : κ.IsRegular) (fil : FilteredAt κ J)
    (n : Natural s) (g : Geometry s) (tr : Transport s)
    (D : K ⟶ C) (good : Mot.WeakEquivalence (s.q D)) (k : Vertex J)
    [B.Finite] (S : B.Subcomplex)
    (x y : B ⟶ V f c D k) (d : B ⟶ Y f c D)
    (l : x ≫ s.stage D k = d) (r : y ≫ s.stage D k = d) (e : S.ι ≫ x = S.ι ≫ y) :
    ∃ (R : J.Subcomplex) (z : Move s R) (v : B ⟶ (R : SSet)) (hv : v ≫ R.ι = SSet.const k)
      (H : B ⊗ Δ[1] ⟶ V f c D z.k),
      ι₀ ≫ H = atStage s D k v hv x n ≫ z.t D ∧
      ι₁ ≫ H = atStage s D k v hv y n ≫ z.t D ∧
      (S.ι ▷ _) ≫ H = fst _ _ ≫ S.ι ≫ ι₀ ≫ H ∧ H ≫ s.stage D z.k = fst _ _ ≫ d := by
  have := (g D).2.1
  let W := S.unionProd (SSet.boundary 1)
  have : W.toSSet.Finite := finite_of_mono W.ι
  obtain ⟨a,u,v,w,ha,hu,hv,hw,ua,va,wa⟩ := cylinder S (s.q D)
    (x ≫ s.inc D k) (y ≫ s.inc D k) d
    (by rw [Category.assoc]; exact l) (by rw [Category.assoc]; exact r)
    (by rw [← Category.assoc,e,Category.assoc])
  obtain ⟨R,fin,h⟩ := Localization.strictFinite (π f c D) (s.q D) W.ι a
    (fst _ _ ≫ d) good ha
  obtain ⟨z⟩ := moveExists reg fil tr R
  obtain ⟨m,hm,hh⟩ := h
  let p := m ≫ pieceMap (f := f) (c := c) D R
  have hp : p ≫ second _ _ = a := hm
  obtain ⟨H,hH,hd⟩ := supportLift g z D (m := W.ι) (b := fst _ _ ≫ d) ⟨m,hm,hh⟩ p hp
  let q := u ≫ p ≫ first _ _
  have hq : q ≫ R.ι = SSet.const k := by
    unfold q
    rw [Category.assoc,Category.assoc,
      (fiberProductSquare R.ι (π f c D)).w,← Category.assoc p,hp,← Category.assoc,ua,
      Category.assoc,((n.1 D).2.2.2 k).1,comp_const]
  have left : ι₀ ≫ H = atStage s D k q hq x n ≫ z.t D := by
    rw [← hu,Category.assoc,hH,← Category.assoc]
    apply piecePre
    rw [Category.assoc,hp,ua]; rfl
  refine ⟨R,z,q,hq,H,left,?_,?_,hd⟩
  · rw [← hv,Category.assoc,hH,← Category.assoc]
    apply piecePre
    rw [Category.assoc,hp,va]; rfl
  · rw [← hw,Category.assoc,hH,left,← Category.assoc,← Category.assoc S.ι,
      ← Category.assoc (fst _ _)]
    apply piecePre
    rw [Category.assoc,hp,wa]; rfl


lemma rectify (n : Natural s) (g : Geometry s) (D : K ⟶ C) (i : L ⟶ K) [Mono i]
    (k : Vertex J) (S : B.Subcomplex) (x : B ⟶ V f c D k)
    (H : B ⊗ Δ[1] ⟶ V f c (i ≫ D) k)
    (l : ι₀ ≫ H = x ≫ s.rv D i k)
    (e : (S.ι ▷ _) ≫ H = fst _ _ ≫ S.ι ≫ ι₀ ≫ H)
    (w : H ≫ s.stage _ k = fst _ _ ≫ ι₀ ≫ H ≫ s.stage _ k) :
    ∃ y : B ⟶ V f c D k, S.ι ≫ y = S.ι ≫ x ∧ y ≫ s.rv D i k = ι₁ ≫ H ∧
      y ≫ s.stage D k = x ≫ s.stage D k := by
  obtain ⟨r,rf,rs,hr⟩ := ((g D).2.2 k).2.2 i
  let F := s.stage (i ≫ D) k
  let G := s.ry D i
  let p := pairOver (f := F) (g := G) H (fst _ _ ≫ x ≫ s.stage D k)
    (by rw [w,← Category.assoc ι₀,l,Category.assoc,stageNat n]; simp only [Category.assoc]; rfl)
  have hp : ι₀ ≫ p = x ≫ r := by
    apply over_ext
    · rw [Category.assoc x,rf]; exact l
    · rw [Category.assoc x,rs]; rfl
  have w' : (S.ι ▷ _) ≫ p = fst _ _ ≫ S.ι ≫ x ≫ r := by
    apply over_ext
    · rw [Category.assoc (S.ι ▷ _),Category.assoc (fst _ _),Category.assoc S.ι,Category.assoc x,rf,← l]
      exact e
    · rw [Category.assoc (fst _ _),Category.assoc S.ι,Category.assoc x,rs]; rfl
  obtain ⟨t,_,ht,ht'⟩ := hr S.ι 0 x (fst _ _ ≫ S.ι ≫ x) p (by rfl) hp
    (by rw [w',Category.assoc,Category.assoc])
  refine ⟨ι₁ ≫ t,by rw [← ι₁_comp_assoc,ht]; simp,?_,?_⟩
  · rw [← rf,← Category.assoc,Category.assoc ι₁ t,ht']; rfl
  · rw [← rs,← Category.assoc,Category.assoc ι₁ t,ht',rs]; rfl

section First
variable {M : SSet.{u}} {i : L ⟶ K} {j : M ⟶ K}
  {κ : Cardinal.{v}} (reg : κ.IsRegular) (fil : FilteredAt κ J)
  (n : Natural s) (g : Geometry s) (tr : Transport s)
include reg fil n g tr
lemma firstStage (D : K ⟶ C)
    (gi : Mot.WeakEquivalence (s.q (i ≫ D))) (gj : Mot.WeakEquivalence (s.q (j ≫ D)))
    [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : A ⟶ X f c D) (d : B ⟶ Y f c D) (e : a ≫ s.q D = m ≫ d) :
    ∃ (k : Vertex J) (u : A ⟶ V f c D k) (x : B ⟶ V f c (i ≫ D) k)
      (y : B ⟶ V f c (j ≫ D) k),
      Slide (s.q D) a (u ≫ s.inc D k) ∧ m ≫ x = u ≫ s.rv D i k ∧
      m ≫ y = u ≫ s.rv D j k ∧ x ≫ s.stage _ k = d ≫ s.ry D i ∧
      y ≫ s.stage _ k = d ≫ s.ry D j := by
  have := (g (i ≫ D)).2.1
  have := (g (j ≫ D)).2.1
  obtain ⟨R,hR,h⟩ := Localization.strictFinite (π f c _) _ m (a ≫ s.rx D i) (d ≫ s.ry D i) gi
    (by rw [Category.assoc,(n.2 D i).2.2.2.1,← Category.assoc,e,Category.assoc])
  obtain ⟨S,hS,t⟩ := Localization.strictFinite (π f c _) _ m (a ≫ s.rx D j) (d ≫ s.ry D j) gj
    (by rw [Category.assoc,(n.2 D j).2.2.2.1,← Category.assoc,e,Category.assoc])
  let Q := R ⊔ S ⊔ Subcomplex.range (a ≫ π f c D)
  have := finSup R S
  have : Q.toSSet.Finite := finSup _ _
  obtain ⟨z⟩ := moveExists reg fil tr Q
  let v : A ⟶ (Q : SSet) := Subcomplex.lift (a ≫ π f c D) le_sup_right
  let p := pairOver (f := Q.ι) (g := π f c D) v a rfl
  let l := pairOver (f := Q.ι) (g := π f c (i ≫ D)) v (a ≫ s.rx D i)
    (by rw [Category.assoc,(n.2 D i).1]; rfl)
  let r := pairOver (f := Q.ι) (g := π f c (j ≫ D)) v (a ≫ s.rx D j)
    (by rw [Category.assoc,(n.2 D j).1]; rfl)
  obtain ⟨x,hx,ex⟩ := supportLift g z _ (Localization.strictMono _ _ _ _ _
    (show R ≤ Q from le_sup_left.trans le_sup_left) h) l rfl
  obtain ⟨y,hy,ey⟩ := supportLift g z _ (Localization.strictMono _ _ _ _ _
    (show S ≤ Q from le_sup_right.trans le_sup_left) t) r rfl
  exact ⟨z.k,p ≫ z.t D,x,y,slidePre (z.slide D) p,
    by rw [hx,Category.assoc]; exact (z.nat D i p l rfl rfl).symm,
    by rw [hy,Category.assoc]; exact (z.nat D j p r rfl rfl).symm,ex,ey⟩
end First


lemma boundaryMove (n : Natural s) (z : Move s R) (D : K ⟶ C) (i : L ⟶ K)
    (k : Vertex J) (v : B ⟶ (R : SSet)) (hv : v ≫ R.ι = SSet.const k)
    (m : A ⟶ B) (u : A ⟶ V f c D k) (x : B ⟶ V f c (i ≫ D) k)
    (e : m ≫ x = u ≫ s.rv D i k) :
    let p := atStage s D k (m ≫ v) (by rw [Category.assoc,hv,comp_const]) u n
    m ≫ atStage s (i ≫ D) k v hv x n ≫ z.t _ =
      p ≫ z.t D ≫ s.rv D i z.k := by
  dsimp only
  rw [← Category.assoc]
  symm
  apply (res n D i).move
  change (u ≫ s.inc D k) ≫ s.rx D i = m ≫ x ≫ s.inc _ k
  rw [← Category.assoc m,e,Category.assoc u (s.rv D i k),(n.2 D i).2.2.2.2.1,Category.assoc]

lemma moveFac (n : Natural s) (z : Move s R) (D : K ⟶ C)
    (k : Vertex J) (v : B ⟶ (R : SSet)) (hv : v ≫ R.ι = SSet.const k)
    (x : B ⟶ V f c D k) :
    (atStage s D k v hv x n ≫ z.t D) ≫ s.stage D z.k = x ≫ s.stage D k := by
  rw [Category.assoc,z.fac]; rfl

section Solve
variable {M : SSet.{u}} {a : U ⟶ L} {b : U ⟶ M} {i : L ⟶ K} {j : M ⟶ K}
  {κ : Cardinal.{v}} (reg : κ.IsRegular) (fil : FilteredAt κ J)
  (n : Natural s) (g : Geometry s) (tr : Transport s)
  (po : IsPushout a b i j) (D : K ⟶ C)
include n po

lemma squareV (r : Res s (i ≫ D) (b ≫ j ≫ D) a) (k : Vertex J) :
    s.rv D i k ≫ r.v k = s.rv D j k ≫ s.rv (j ≫ D) b k := by
  have := monoInc n (b ≫ j ≫ D) k
  apply (cancel_mono (s.inc _ k)).mp
  rw [Category.assoc,r.inc,← Category.assoc (s.rv D i k),(n.2 D i).2.2.2.2.1,Category.assoc,
    squareX po n D r,Category.assoc (s.rv D j k),(n.2 _ b).2.2.2.2.1,
    ← Category.assoc (s.rv D j k),(n.2 D j).2.2.2.2.1,Category.assoc]

lemma finishGlue (r : Res s (i ≫ D) (b ≫ j ≫ D) a) (k : Vertex J) (m : A ⟶ B)
    (u : A ⟶ V f c D k) (x : B ⟶ V f c (i ≫ D) k) (y : B ⟶ V f c (j ≫ D) k)
    (d : B ⟶ Y f c D)
    (lx : m ≫ x = u ≫ s.rv D i k) (ly : m ≫ y = u ≫ s.rv D j k)
    (hx : x ≫ s.stage _ k = d ≫ s.ry D i) (hy : y ≫ s.stage _ k = d ≫ s.ry D j)
    (e : x ≫ r.v k = y ≫ s.rv _ b k) :
    ∃ t : B ⟶ X f c D, m ≫ t = u ≫ s.inc D k ∧ t ≫ s.q D = d := by
  obtain ⟨t,l,h⟩ := xGlue po n D r (x ≫ s.inc _ k) (y ≫ s.inc _ k)
    (by rw [Category.assoc,← r.inc,← Category.assoc x,e,Category.assoc,
      (n.2 _ b).2.2.2.2.1,Category.assoc])
  refine ⟨t,xExt po n D ?_ ?_,yExt po n D ?_ ?_⟩
  · rw [Category.assoc,l,← Category.assoc,lx,Category.assoc,(n.2 D i).2.2.2.2.1,Category.assoc]
  · rw [Category.assoc,h,← Category.assoc,ly,Category.assoc,(n.2 D j).2.2.2.2.1,Category.assoc]
  · rw [Category.assoc,← (n.2 D i).2.2.2.1,← Category.assoc,l,Category.assoc]; exact hx
  · rw [Category.assoc,← (n.2 D j).2.2.2.1,← Category.assoc,h,Category.assoc]; exact hy

include reg fil g tr
lemma solve [Mono b] (gi : Mot.WeakEquivalence (s.q (i ≫ D)))
    (gj : Mot.WeakEquivalence (s.q (j ≫ D))) (gu : Mot.WeakEquivalence (s.q (b ≫ j ≫ D)))
    [B.Finite] (S : B.Subcomplex) (p : (S : SSet) ⟶ X f c D) (d : B ⟶ Y f c D)
    (w : p ≫ s.q D = S.ι ≫ d) :
    ∃ (p' : (S : SSet) ⟶ X f c D) (t : B ⟶ X f c D),
      Slide (s.q D) p p' ∧ Slide (s.q D) p' (S.ι ≫ t) ∧ t ≫ s.q D = d := by
  have : S.toSSet.Finite := finite_of_mono S.ι
  obtain ⟨r⟩ := resOfEq n (i ≫ D) a (b ≫ j ≫ D) (by rw [← Category.assoc,po.w,Category.assoc])
  obtain ⟨k,u,x,y,sl,lx,ly,hx,hy⟩ := firstStage reg fil n g tr D gi gj S.ι p d w
  have e : S.ι ≫ y ≫ s.rv _ b k = S.ι ≫ x ≫ r.v k := by
    rw [← Category.assoc S.ι,ly,Category.assoc,← squareV n po D r k,
      ← Category.assoc u,← lx,Category.assoc]
  have eq := squareY po n D r k x y d hx hy
  obtain ⟨R,z,v,hv,H,l,h,side,baseH⟩ := nextStage reg fil n g tr _ gu k S
    (y ≫ s.rv _ b k) (x ≫ r.v k) ((y ≫ s.rv _ b k) ≫ s.stage _ k)
    rfl (by rw [Category.assoc,Category.assoc]; exact eq) e
  let P := atStage s D k (S.ι ≫ v) (by rw [Category.assoc,hv,comp_const]) u n
  let x' := atStage s _ k v hv x n ≫ z.t _
  let y' := atStage s _ k v hv y n ≫ z.t _
  have hl : ι₀ ≫ H = y' ≫ s.rv _ b z.k := by
    unfold y'
    rw [l,Category.assoc]
    symm
    apply (res n (j ≫ D) b).move
    change (y ≫ s.inc _ k) ≫ s.rx _ b = (y ≫ s.rv _ b k) ≫ s.inc _ k
    rw [Category.assoc,Category.assoc,(n.2 _ b).2.2.2.2.1]
  have hh : ι₁ ≫ H = x' ≫ r.v z.k := by
    unfold x'
    rw [h,Category.assoc]
    symm
    apply r.move
    change (x ≫ s.inc _ k) ≫ r.x = (x ≫ r.v k) ≫ s.inc _ k
    rw [Category.assoc,Category.assoc,r.inc]
  obtain ⟨y'',ey,fy,gy⟩ := rectify n g (j ≫ D) b z.k S y' H hl side
    (by rw [baseH]; simp)
  obtain ⟨t,ht,et⟩ := finishGlue n po D r z.k S.ι (P ≫ z.t D) x' y'' d
    (by rw [Category.assoc]; exact boundaryMove n z D i k v hv _ u x lx)
    (by rw [ey,Category.assoc]; exact boundaryMove n z D j k v hv _ u y ly)
    ((moveFac n z _ k v hv x).trans hx)
    (gy.trans ((moveFac n z _ k v hv y).trans hy)) (hh.symm.trans fy.symm)
  refine ⟨_,t,sl,?_,et⟩
  rw [ht,Category.assoc]
  exact slidePre (z.slide D) P
end Solve


theorem glue_conditional (transport : MotCompactTransport.expected.{u}) : expected.{u,v} := by
  intro κ reg C _ J _ fil f c U L M K a b i j mono po hu hi hj
  obtain ⟨s,n,g,tr⟩ := transport f c
  rw [p_iff] at hu hi hj ⊢
  intro D hd
  rw [criterion g]
  have := (g D).2.1
  apply Tests.twoSlides (s.q D) (π f c D)
  · intro R fin
    obtain ⟨z⟩ := moveExists reg fil tr R
    obtain ⟨H,l,h,_⟩ := slidePre (z.slide D) (pieceMap D R)
    exact ⟨⟨_,((g D).2.2 z.k).1⟩,s.inc D z.k,pieceMap D R ≫ z.t D,H,l,h⟩
  · intro m p d w
    exact solve reg fil n g tr po D
      ((criterion g _).mp (hi (i ≫ D) (fun k => hd _)))
      ((criterion g _).mp (hj (j ≫ D) (fun k => hd _)))
      ((criterion g _).mp (hu (b ≫ j ≫ D) (fun k => hd _)))
      (SSet.boundary m) p d w

end GeoVolumeTwo.MotCompactPushout

universe v8_closure_777e74604e63c80d_u0 v8_closure_777e74604e63c80d_u1
theorem _root_.«GeoVolumeTwo».«MotCompactPushout».«glue» : _root_.«GeoVolumeTwo».«MotCompactPushout».«expected».{v8_closure_777e74604e63c80d_u0, v8_closure_777e74604e63c80d_u1} :=
  @_root_.«GeoVolumeTwo».«MotCompactPushout».«glue_conditional».{v8_closure_777e74604e63c80d_u0, v8_closure_777e74604e63c80d_u1} (@_root_.«GeoVolumeTwo».«MotCompactTransport».«transportTheorem».{v8_closure_777e74604e63c80d_u0})
