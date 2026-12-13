import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockBinaryRim
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockBinaryProduct
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary

/-! Restrict cocone legs to the two sides of the rim. The overlap has
contractible space of legs since its final vertex maps to the pointed zero. -/
namespace RimProof
open Limits
open Pieces (monoWhisker classPath endsOfPair endsPost endsMatch pairClass pb_inj pb_surj)
open MonoidalClosed
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
open Pointwise Comparison MappingUniversal GeoVolumeTwo.MotMappingPointwise Border
set_option backward.isDefEq.respectTransparency false

variable {J X T U C : SSet.{u}}

/-- A contraction from the identity to a specified final vertex. -/
structure Finish (J : SSet.{u}) where
  v : Vertex J
  η : J ⟶ Arr J
  s : η ≫ src _ = 𝟙 _
  t : η ≫ tgt _ = SSet.const v

abbrev insertAt (v : Vertex J) (T : SSet.{u}) : T ⟶ J ⊗ T :=
  lift (SSet.const v) (𝟙 _)

def motion (H : Finish J) (T : SSet.{u}) : J ⊗ T ⟶ Arr (J ⊗ T) :=
  curry ((α_ _ _ _).inv ≫ (uncurry H.η ▷ T))

lemma motionTarget (H : Finish J) (T : SSet.{u}) :
    motion H T ≫ tgt _ = snd J T ≫ insertAt H.v T := by
  rw [tgt,← end_uncurry,motion,uncurry_curry]
  change (atEnd 1 J ▷ T) ≫ (uncurry H.η ▷ T) = _
  rw [← comp_whiskerRight,end_uncurry,show H.η ≫ evalAt J 1 1 = _ from H.t]; rfl

lemma motionSource (H : Finish J) (T : SSet.{u}) : motion H T ≫ src _ = 𝟙 _ := by
  rw [src,← end_uncurry,motion,uncurry_curry]
  change (atEnd 0 J ▷ T) ≫ (uncurry H.η ▷ T) = _
  rw [← comp_whiskerRight,end_uncurry,show H.η ≫ evalAt J 1 0 = _ from H.s,id_whiskerRight]

lemma motionPre (H : Finish J) (i : U ⟶ T) :
    (J ◁ i) ≫ motion H T = motion H U ≫ act (J ◁ i) := by
  apply uncurry_injective
  rw [act,uncurry_natural_left,uncurry_natural_right,motion,motion,uncurry_curry,uncurry_curry]
  rfl

/-- Extend a partial family of arrows into a constant target using
an extension at the final vertex and the contraction. -/
lemma extendLeg [C.Quasicategory] (H : Finish J) (i : U ⟶ T) [Mono i]
    (x : Vertex C) (f : J ⟶ C) (a : J ⊗ U ⟶ Arr C) (b : T ⟶ Arr C)
    (ha : a ≫ src C = fst _ _ ≫ f) (ka : a ≫ tgt C = SSet.const x)
    (hb : b ≫ src C = SSet.const (f.app _ H.v)) (kb : b ≫ tgt C = SSet.const x)
    (e : insertAt H.v U ≫ a = i ≫ b) :
    ∃ z : J ⊗ T ⟶ Arr C, z ≫ src C = fst _ _ ≫ f ∧ z ≫ tgt C = SSet.const x ∧
      (J ◁ i) ≫ z = a := by
  have := monoWhisker J i
  let d := motion H T
  have ms : d ≫ evalAt _ 1 1 = _ := motionTarget H T
  have mt : d ≫ evalAt _ 1 0 = _ := motionSource H T
  obtain ⟨z,l,r,_,w⟩ := fillLim (J ◁ i) d x (fst J T ≫ f) (snd _ _ ≫ b)
    (motion H U ≫ act a)
    (by rw [tgt,ev,ms,Category.assoc,hb,Category.assoc,← Category.assoc (insertAt _ _),
      insertAt,lift_fst,SSet.const_comp])
    (by rw [tgt,ev,Category.assoc,kb,SSet.comp_const,SSet.comp_const])
    (by rw [tgt,ev,show motion H U ≫ evalAt _ 1 1 = _ from motionTarget H U,
      Category.assoc,e]; rfl)
    (by rw [actComp,ha,← Category.assoc,show (J ◁ i) ≫ d = _ from motionPre H i,actComp]; rfl)
    (by rw [actComp,ka,← Category.assoc,show (J ◁ i) ≫ d = _ from motionPre H i,
      actComp,SSet.comp_const])
  refine ⟨z ≫ src _,?_,?_,?_⟩
  · rw [src,← ev,l,ev,mt,Category.id_comp]
  · rw [src,← ev,r,ev,SSet.comp_const]
  · rw [← Category.assoc,w,src,ev,show motion H U ≫ evalAt _ 1 0 = _ from motionSource H U,
      Category.id_comp]

abbrev Legs (x : Vertex C) (f : J ⟶ C) := mappingSpace (Named f) (frozen J x)

def view {x : Vertex C} {f : J ⟶ C} (a : T ⟶ Legs x f) : J ⊗ T ⟶ Arr C :=
  Border.swap (a ≫ forgetEndpoints _ _)

lemma viewSides {x : Vertex C} {f : J ⟶ C} (a : T ⟶ Legs x f) :
    view a ≫ src C = fst J T ≫ f ∧ view a ≫ tgt C = SSet.const x := by
  unfold view
  rw [src,tgt,swapEnd,swapEnd,show (a ≫ _) ≫ evalAt _ 1 0 = _ from (MappingUniversal.mem a).1,
    show (a ≫ _) ≫ evalAt _ 1 1 = _ from (MappingUniversal.mem a).2,frozenEq,constName,name,
    uncurry_natural_left,uncurry_curry]
  exact ⟨rfl,rfl⟩

lemma fromView (x : Vertex C) (f : J ⟶ C) (a : J ⊗ T ⟶ Arr C)
    (s : a ≫ src C = fst _ _ ≫ f) (t : a ≫ tgt C = SSet.const x) :
    ∃ z : T ⟶ Legs x f, view z = a := by
  obtain ⟨e,rfl⟩ := swapSurj a
  refine ⟨restrictTo e ?_ ((swappedEnd e 1 x).mp t),rfl⟩
  apply uncurry_injective
  rw [src,← swapEnd,constName,name,uncurry_natural_left,uncurry_curry]
  exact s

lemma viewExt {x : Vertex C} {f : J ⟶ C} {a b : T ⟶ Legs x f}
    (e : view a = view b) : a = b :=
  mapExt (swapInj e)

lemma viewPre {x : Vertex C} {f : J ⟶ C} (a : T ⟶ Legs x f) (i : U ⟶ T) :
    view (i ≫ a) = (J ◁ i) ≫ view a := by
  rw [view,Category.assoc,swapLeft]; rfl

open GeoVolumeTwo.MotKan SSet
variable {x : Vertex C} {f : J ⟶ C}

def atPoint (x : Vertex C) (f : J ⟶ C) (v : Vertex J) :
    Legs x f ⟶ mappingSpace (f.app _ v) x :=
  restrictTo (insertAt v _ ≫ view (𝟙 (Legs x f)))
    (by rw [Category.assoc,(viewSides _).1,← Category.assoc,insertAt,lift_fst,const_comp])
    (by rw [Category.assoc,(viewSides _).2,comp_const])

lemma atPoint_eq (v : Vertex J) (a : T ⟶ Legs x f) :
    (a ≫ atPoint x f v) ≫ forgetEndpoints _ _ = insertAt v _ ≫ view a := by
  have e := viewPre (𝟙 (Legs x f)) a
  rw [Category.comp_id] at e
  rw [e]; rfl

lemma extendAt [C.Quasicategory] (H : Finish J) (i : U ⟶ T) [Mono i]
    (a : U ⟶ Legs x f) (b : T ⟶ mappingSpace (f.app _ H.v) x)
    (e : a ≫ atPoint x f H.v = i ≫ b) :
    ∃ z : T ⟶ Legs x f, i ≫ z = a := by
  obtain ⟨z,s,t,w⟩ := extendLeg H i x f (view a) (b ≫ forgetEndpoints _ _)
    (viewSides a).1 (viewSides a).2 (MappingUniversal.mem b).1 (MappingUniversal.mem b).2
    (by rw [← atPoint_eq,e,Category.assoc])
  obtain ⟨d,rfl⟩ := fromView _ _ _ s t
  exact ⟨d,viewExt (by rw [viewPre,w])⟩

lemma overlap [C.Quasicategory] (H : Finish J) (x : Vertex C) (f : J ⟶ C)
    (h : ∀ w : Vertex C, Contractible (mappingSpace (f.app _ H.v) w)) :
    Contractible (Legs x f) := by
  intro n a
  obtain ⟨b,e⟩ := h x n (a ≫ atPoint _ _ _)
  exact extendAt H _ a b e.symm

lemma center_inj [C.Quasicategory] (H : Finish J) (x : Vertex C) (f : J ⟶ C) :
    Function.Injective (mapπ₀ (atPoint x f H.v)) := by
  intro a b e
  obtain ⟨a,rfl⟩ := π₀.mk_surjective a
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  have := mappingKan (f.app _ H.v) x
  obtain ⟨g⟩ := classPath (a := (atPoint x f H.v).app _ a) (b := (atPoint x f H.v).app _ b) e
  obtain ⟨z,hz⟩ := extendAt H ∂Δ[1].ι (endsOfPair a b) (SSet.yonedaEquiv.symm g.edge)
    ((endsPost _ _ _).trans (endsMatch g).symm)
  exact pairClass z hz

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

variable {Y Z W : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z} {r : W ⟶ X} {s : W ⟶ Y}

def cut (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) : Legs x f ⟶ Legs x (i ≫ f) :=
  Reindex.postPaths ((pre i).app C) ((const_comp _ _).trans (congrArg SSet.const (namedPre i f)))
    ((const_comp _ _).trans (congrArg SSet.const (Transport.preDiagApp i x)))

lemma cutLeg (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) :
    cut x f i ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act ((pre i).app C) :=
  Reindex.postLeg _ _ _

lemma cutView (i : U ⟶ J) (a : T ⟶ Legs x f) :
    view (a ≫ cut x f i) = (i ▷ T) ≫ view a := by
  unfold view
  rw [Category.assoc,cutLeg,← Category.assoc]
  exact swapPre _ _

lemma cutPoint (i : U ⟶ J) (v : Vertex U) :
    cut x f i ≫ atPoint x (i ≫ f) v = atPoint x f (i.app _ v) := by
  apply mapExt
  rw [atPoint_eq,← Category.id_comp (cut _ _ _),cutView]
  rw [← Category.assoc]
  change (insertAt v _ ≫ i ▷ _) ≫ view (𝟙 (Legs x f)) = _
  rw [insertAt,lift_whiskerRight,const_comp]
  rfl

lemma insertMono (v : Vertex J) (T : SSet.{u}) : Mono (insertAt v T) :=
  mono_of_mono_fac (show insertAt v T ≫ snd _ _ = 𝟙 T from rfl)

lemma center_section [C.Quasicategory] (H : Finish J)
    (hv : SSet.const (X := pt) H.v ≫ H.η = still (SSet.const H.v))
    (x : Vertex C) (f : J ⟶ C) :
    ∃ d : mappingSpace (f.app _ H.v) x ⟶ Legs x f, d ≫ atPoint x f H.v = 𝟙 _ := by
  let T := mappingSpace (f.app _ H.v) x
  let e : T ⟶ Arr C := forgetEndpoints _ _
  have es : e ≫ src C = SSet.const (f.app _ H.v) := (MappingUniversal.mem (𝟙 T)).1
  have et : e ≫ tgt C = SSet.const x := (MappingUniversal.mem (𝟙 T)).2
  let a := snd J T ≫ e
  let b := fst J T ≫ H.η ≫ act f
  have bs : b ≫ tgt C = SSet.const (f.app _ H.v) := by
    unfold b
    rw [Category.assoc,tgt,ev,show H.η ≫ evalAt J 1 1 = _ from H.t,const_comp,comp_const]
  have bt : b ≫ src C = fst J T ≫ f := by
    unfold b
    rw [Category.assoc,src,ev,show H.η ≫ evalAt J 1 0 = _ from H.s,Category.id_comp]
  have hη : SSet.const (X := T) H.v ≫ H.η = still (SSet.const H.v) := by
    have w := congrArg (toUnit T ≫ ·) hv
    rwa [← Category.assoc,comp_const,stillPre,comp_const] at w
  have w : deg 0 e ≫ edgeRestriction C 2 = insertAt H.v T ≫ b := by
    rw [degConst 0 e (still (𝟙 T)) _ 2 es (.inl ⟨rfl,rfl⟩),stillPost,comp_const]
    unfold b
    rw [← Category.assoc,insertAt,lift_fst,← Category.assoc,hη,stillPost,const_comp]
  have := insertMono H.v T
  obtain ⟨z,l,r,k⟩ := liftSpine (insertAt H.v T) b a (deg 0 e)
    (by rw [bs]; unfold a; rw [Category.assoc,es,comp_const]) w (degId 0 e 0 (.inl rfl))
  obtain ⟨d,hd⟩ := fromView x f (z ≫ edgeRestriction C 1)
    (by rw [(faceEnds z).1,l,bt])
    (by rw [(faceEnds z).2.1,r]; unfold a; rw [Category.assoc,et,comp_const])
  refine ⟨d,mapExt ?_⟩
  rw [atPoint_eq,hd,← Category.assoc,k,degId 0 e 1 (.inr rfl)]
  rfl
def cutAlong (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) {g : U ⟶ C}
    (h : i ≫ f = g) : Legs x f ⟶ Legs x g :=
  Reindex.postPaths ((pre i).app C) ((const_comp _ _).trans (congrArg SSet.const ((namedPre i f).trans (congrArg Named h))))
    ((const_comp _ _).trans (congrArg SSet.const (Transport.preDiagApp i x)))

lemma cutPB {i : W ⟶ X} {j : W ⟶ Y} {r : X ⟶ J} {s : Y ⟶ J} (P : IsPushout i j r s)
    (x : Vertex C) (f : J ⟶ C) :
    IsPullback (cut x f r) (cut x f s) (cut x (r ≫ f) i)
      (cutAlong x (s ≫ f) j (by rw [← Category.assoc,← P.w,Category.assoc])) :=
  Reindex.path_pullback (Reindex.mapping_pullback P C) _ _ _ _ _ _ _ _

lemma center_surj [C.Quasicategory] (H : Finish J)
    (hv : SSet.const (X := pt) H.v ≫ H.η = still (SSet.const H.v))
    (x : Vertex C) (f : J ⟶ C) : Function.Surjective (mapπ₀ (atPoint x f H.v)) := by
  obtain ⟨d,e⟩ := center_section H hv x f
  intro a
  refine ⟨mapπ₀ d a,?_⟩
  change (mapπ₀ (atPoint x f H.v) ∘ mapπ₀ d) a = _
  rw [← compZero]
  rw [e,mapπ₀_id_apply]

/-- Restriction is a fibration on one side. Contractibility on the
overlap then turns the pullback into a product on components. -/
lemma glued_bijective [C.Quasicategory]
    {i : W ⟶ X} {j : W ⟶ Y} {r : X ⟶ J} {s : Y ⟶ J} (P : IsPushout i j r s)
    (x : Vertex C) (f : J ⟶ C) [Fibration (cut x (r ≫ f) i)]
    (R : Finish X) (S : Finish Y)
    (hr : SSet.const (X := pt) R.v ≫ R.η = still (SSet.const R.v))
    (hs : SSet.const (X := pt) S.v ≫ S.η = still (SSet.const S.v))
    (h : Contractible (Legs x (i ≫ r ≫ f))) :
    Function.Bijective (fun a : π₀ (Legs x f) =>
      (mapπ₀ (atPoint x f (r.app _ R.v)) a,mapπ₀ (atPoint x f (s.app _ S.v)) a)) := by
  have Q := cutPB P x f
  have : (Legs x (r ≫ f)).KanComplex := mappingKan _ _
  have : (Legs x (s ≫ f)).KanComplex := mappingKan _ _
  rw [← cutPoint r R.v,← cutPoint s S.v,compZero,compZero]
  constructor
  · intro a b e
    exact pb_inj h Q (center_inj R x _ (congrArg Prod.fst e))
      (center_inj S x _ (congrArg Prod.snd e))
  · rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := center_surj R hr x (r ≫ f) a
    obtain ⟨v,hv⟩ := center_surj S hs x (s ≫ f) b
    obtain ⟨w,l,k⟩ := pb_surj h Q u v
    exact ⟨w,by simp only [Function.comp_apply,l,k,hu,hv]⟩

local instance cut_fibration [C.Quasicategory] (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) [Mono i] :
    Fibration (cut x f i) := by
  let p := (pre i).app C
  have aux (a b : Vertex (Mapping U C))
      (e : p.app _ (Named f) = a) (g : p.app _ (frozen J x) = b)
      (w : Legs x f ⟶ mappingSpace a b)
      (h : w ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p) : Fibration w := by
    subst a b
    rw [show w = Transport.onMaps p _ _ from mapExt h]
    exact Interchange.MappingFibration.fibration p _ _
  exact aux _ _ (namedPre i f) (Transport.preDiagApp i x) _ (cutLeg _ _ _)

open Prism
section Index
variable {T : Listing two.{u+1}}
def endLeg {U : Listing two.{u+1}} (f : U ⟶ T) (i : Fin 2) : pick U T i ⟶ T :=
  step (𝟙 U) (𝟙 T) f i 1 (Fin.le_last _)

lemma endLeg_comp {U V : Listing two.{u+1}} (g : V ⟶ U) (f : U ⟶ T)
    (i j : Fin 2) (h : i ≤ j) :
    step g (𝟙 T) f i j h ≫ endLeg f j = endLeg (g ≫ f) i := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  · rfl

abbrev BasicObj (T : Listing two.{u+1}) : Prop :=
  nerveEquiv.symm T ∈ (Basic.{u} 2).obj (op ⦋0⦌)

def lastObj (h : BasicObj T) : Vertex (overB T) :=
  tag ⟨nerveEquiv.symm T,h⟩ (𝟙 T)

def slideB (h : BasicObj T) : Δ[1] ⊗ overB T ⟶ B :=
  Subcomplex.lift (prism T) (by
    rintro m _ ⟨⟨t,x,f⟩,rfl⟩ i
    let j := i.unop.toOrderHom 0
    have e : (K 2).map i ((prism T).app _ (t,tag x f)) =
        nerveEquiv.symm (pick ((seqB x).obj j) T (stdSimplex.asOrderHom t j)) :=
      ComposableArrows.ext₀ rfl
    rw [e]
    unfold pick
    split
    · have a := x.property i
      rw [show (K 2).map i x.val = nerveEquiv.symm ((seqB x).obj j) from ComposableArrows.ext₀ rfl] at a
      exact a
    · exact h (𝟙 _))

/-- Append the terminal tag to each chain, retaining its tag until
the chain reaches the constant end of the prism. -/
def slide (h : BasicObj T) : Δ[1] ⊗ overB T ⟶ overB T where
  app m := ↾fun z => tag ((slideB h).app m z) (endLeg z.2.2 (stdSimplex.asOrderHom z.1 (Fin.last _)))
  naturality := by
    intro m l i
    apply ConcreteCategory.hom_ext
    rintro ⟨t,x,f⟩
    let j := i.unop.toOrderHom (Fin.last _)
    let r := stdSimplex.asOrderHom t
    have H : r j ≤ r (Fin.last _) := r.monotone (Fin.le_last _)
    have e : (slideB h).app l ((Δ[1] ⊗ overB T : SSet).map i (t,tag x f)) =
        Binary.B.map i ((slideB h).app m (t,tag x f)) := NatTrans.naturality_apply _ _ _
    apply Sigma.ext e
    have k : (cone (X := seqB x) f).app (Fin.last _) = f := by
      change (seqB x).map (𝟙 _) ≫ f = _
      rw [CategoryTheory.Functor.map_id,Category.id_comp]
    have aux (a : lastB x ⟶ T) (ha : a = f) :
        endLeg (tailMap i x ≫ f) (r j) =
          step (tailMap i x) (𝟙 T) a _ _ H ≫ endLeg f (r (Fin.last _)) := by
      subst a
      exact (endLeg_comp _ _ _ _ _).symm
    exact heq_of_eq (aux _ k)
lemma slide_start (h : BasicObj T) :
    atEnd 0 _ ≫ slide h = 𝟙 _ := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨x,f⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · rfl

lemma slide_stop (h : BasicObj T) :
    atEnd 1 _ ≫ slide h = SSet.const (lastObj h) := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨x,f⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · rfl

def finish (h : BasicObj T) : Finish (overB T) :=
  ⟨lastObj h,curry (slide h),
    by rw [src,← end_uncurry,uncurry_curry,slide_start],
    by rw [tgt,← end_uncurry,uncurry_curry,slide_stop]⟩

lemma finish_fixed (h : BasicObj T) :
    SSet.const (X := pt) (finish h).v ≫ (finish h).η = still (SSet.const (finish h).v) := by
  apply uncurry_injective
  change uncurry (SSet.const (lastObj h) ≫ curry (slide h)) = _
  rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨t,z⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · apply Functor.hext
    · intro i
      change pick T T (stdSimplex.asOrderHom t i) = T
      unfold pick; split <;> rfl
    intro i j g
    change HEq (step (𝟙 T) (𝟙 T) (𝟙 T ≫ 𝟙 T) _ _ ((stdSimplex.asOrderHom t).monotone (leOfHom g))) (𝟙 T)
    have aux (a b : Fin 2) (e : a ≤ b) : HEq (Prism.step (𝟙 T) (𝟙 T) (𝟙 T ≫ 𝟙 T) a b e) (𝟙 T) := by
      fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) e)
    exact aux _ _ _
  · change HEq (endLeg (𝟙 T ≫ 𝟙 T) (stdSimplex.asOrderHom t (Fin.last _))) (𝟙 T ≫ 𝟙 T)
    generalize stdSimplex.asOrderHom t (Fin.last _) = i
    fin_cases i <;> rfl

lemma basic_nil : BasicObj (nil two.{u+1}) := fun _ => Or.inl rfl
lemma basic_atom (i : Fin 2) : BasicObj (atom (n := two.{u+1}) i) :=
  fun _ => Or.inr (Or.inl ⟨i,rfl⟩)

def finishB : Finish B.{u} where
  v := ⟨nerveEquiv.symm (nil two),basic_nil⟩
  η := pointB (nil two) ≫ (finish basic_nil).η ≫ act (forgetB _)
  s := by
    rw [src,Category.assoc,ev,show (finish basic_nil).η ≫ evalAt _ 1 0 = _ from (finish basic_nil).s,Category.id_comp]
    rfl
  t := by
    rw [tgt,Category.assoc,ev,show (finish basic_nil).η ≫ evalAt _ 1 1 = _ from (finish basic_nil).t,const_comp,comp_const]
    rfl
end Index

open Pointed
lemma rimLegs {D : SSet.{u+1}} [D.Quasicategory] (q : domain ⟶ D)
    (hi : Initial (zeroValue q)) (x : Vertex D) :
    Function.Bijective (fun a : π₀ (Legs x (rimDiagram q)) =>
      (mapπ₀ (atPoint x (rimDiagram q) (rimVertex 0)) a,
       mapπ₀ (atPoint x (rimDiagram q) (rimVertex 1)) a)) := by
  exact glued_bijective axes_pushout x (rimDiagram q)
    (finish (basic_atom 0)) (finish (basic_atom 1)) (finish_fixed _) (finish_fixed _)
    (overlap finishB x _ hi)

open GeoVolumeTwo.MotPointedSmash.Binary SSet.HomotopyCategory
section Morphisms
variable {J C : SSet.{u+1}} (f : J ⟶ C) (v : Vertex J) {x y : Vertex C}

lemma evalSwap {T : SSet.{u+1}} (e : T ⟶ Arr (Mapping J C)) :
    insertAt v T ≫ Border.swap e = e ≫ act (evaluate C v) := by
  apply uncurry_injective
  rw [uncurry_natural_left,Border.swap,uncurry_curry,act,uncurry_natural_right]
  have a := uncurry_natural_left (uncurry e) (𝟙 (Mapping J C))
  rw [Category.comp_id] at a
  rw [a]
  rfl

lemma evalDiag (C : SSet.{u+1}) (v : Vertex J) : diagonal J C ≫ evaluate C v = 𝟙 C :=
  Contraction.diagEval C v

lemma evalFrozen (v : Vertex J) (x : Vertex C) :
    (evaluate C v).app _ (frozen J x) = x :=
  by
    change ((diagonal J C ≫ evaluate C v).app (op ⦋0⦌)) x = x
    rw [evalDiag]
    rfl

def restrictHom (l : mk (Named f) ⟶ mk (frozen J x)) : mk (f.app _ v) ⟶ mk x :=
  eqToHom (congrArg mk (GeoVolumeTwo.MotCompact.evaluateNamed f v).symm) ≫
    send (evaluate C v) l ≫ eqToHom (congrArg mk (evalFrozen v x))

lemma castEdge {x y a b : Vertex C} (p : x = a) (q : y = b) (e : Edge x y) :
    ∃ d : Edge a b, d.edge = e.edge ∧
      eqToHom (congrArg mk p.symm) ≫ homMk e ≫ eqToHom (congrArg mk q) = homMk d := by
  subst a b
  exact ⟨e,rfl,by simp⟩

lemma restrictEdge (e : Edge (Named f) (frozen J x)) :
    ∃ d : Edge (f.app _ v) x, d.edge = (evaluate C v).app _ e.edge ∧
      restrictHom f v (homMk e) = homMk d :=
  castEdge (GeoVolumeTwo.MotCompact.evaluateNamed f v) (evalFrozen v x) (e.map _)

lemma restrictClass (a : π₀ (Legs x f)) :
    restrictHom f v (GeoVolumeTwo.MotCompact.classOf a) =
      GeoVolumeTwo.MotCompact.classOf (mapπ₀ (atPoint x f v) a) := by
  obtain ⟨a,rfl⟩ := π₀.mk_surjective a
  obtain ⟨d,hd,k⟩ := restrictEdge f v (GeoVolumeTwo.MotCompact.edge a)
  refine k.trans (congrArg homMk ?_)
  apply Edge.ext
  rw [hd]
  have e := atPoint_eq (f := f) (x := x) v (SSet.const (X := pt) a)
  rw [view,evalSwap,Category.assoc,const_comp,const_comp] at e
  have t := congrArg readSimplex e
  rw [readAct] at t
  exact t.symm

lemma restrictComp [C.Quasicategory] (l : mk (Named f) ⟶ mk (frozen J x)) (k : mk x ⟶ mk y) :
    restrictHom f v (l ≫ send (diagonal J C) k) = restrictHom f v l ≫ k := by
  have h : send (evaluate C v) (send (diagonal J C) k) ≫ eqToHom (congrArg mk (evalFrozen v y)) =
      eqToHom (congrArg mk (evalFrozen v x)) ≫ k := by
    rw [send_twice]
    suffices ∀ (p : C ⟶ C) (hp : p = 𝟙 _),
        send p k ≫ eqToHom (congrArg mk (show p.app _ y = y from
          ConcreteCategory.congr_hom (NatTrans.congr_app hp _) y)) =
        eqToHom (congrArg mk (show p.app _ x = x from
          ConcreteCategory.congr_hom (NatTrans.congr_app hp _) x)) ≫ k from
      this _ (evalDiag C v)
    rintro _ rfl
    rw [send_id]; simp
  rw [restrictHom,send_comp,Category.assoc,h,restrictHom,Category.assoc,Category.assoc]

/-- Evaluation of the universal transformation reads the actual edge
in the specified cocone, including the endpoint identifications. -/
lemma actualLeg (c : Vertex (cocones f)) :
    ∃ d : Edge (f.app _ v) (apex f c),
      SSet.yonedaEquiv (Transport.unname ((legs f c).app _ v)) = d.edge ∧
      restrictHom f v (homMk (component c)) = homMk d := by
  obtain ⟨d,hd,k⟩ := restrictEdge f v (x := apex f c) (component c)
  refine ⟨d,?_,k⟩
  rw [hd]
  change _ = (evaluate C v).app _ (readSimplex (SSet.const (bar c)))
  rw [← readAct,← evalSwap]
  unfold Transport.unname legs
  rw [← SSet.const_comp,uncurry_natural_left,uncurry_curry,uncurry_natural_left,
    readSimplex,uncurry_natural_left,Border.swap,uncurry_curry]
  rfl
end Morphisms

section Universal
variable {D : SSet.{u+1}} [D.Quasicategory] (q : domain ⟶ D)

lemma rimHom (hi : Initial (zeroValue q)) (x : Vertex D) :
    Function.Bijective (fun a : mk (Named (rimDiagram q)) ⟶ mk (frozen _ x) =>
      (restrictHom (rimDiagram q) (rimVertex 0) a,
       restrictHom (rimDiagram q) (rimVertex 1) a)) := by
  have := GeoVolumeTwo.MotMappingCore.exponentials.2 (rim : SSet) D
  have e := rimLegs q hi x
  constructor
  · intro a b h
    obtain ⟨a,rfl⟩ := GeoVolumeTwo.MotCompact.fullClass a
    obtain ⟨b,rfl⟩ := GeoVolumeTwo.MotCompact.fullClass b
    apply congrArg GeoVolumeTwo.MotCompact.classOf
    apply e.injective
    apply Prod.ext
    · apply GeoVolumeTwo.MotCompact.faithfulClass
      rw [← restrictClass,← restrictClass]
      exact congrArg Prod.fst h
    · apply GeoVolumeTwo.MotCompact.faithfulClass
      rw [← restrictClass,← restrictClass]
      exact congrArg Prod.snd h
  · rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := GeoVolumeTwo.MotCompact.fullClass a
    obtain ⟨b,rfl⟩ := GeoVolumeTwo.MotCompact.fullClass b
    obtain ⟨d,h⟩ := e.surjective (a,b)
    refine ⟨GeoVolumeTwo.MotCompact.classOf d,Prod.ext ?_ ?_⟩
    · exact (restrictClass _ _ _).trans (congrArg GeoVolumeTwo.MotCompact.classOf (congrArg Prod.fst h))
    · exact (restrictClass _ _ _).trans (congrArg GeoVolumeTwo.MotCompact.classOf (congrArg Prod.snd h))

/-- Apply the comma category universal property to the unique
transformation determined by the two prescribed arrows. -/
lemma rimUniversal (hi : Initial (zeroValue q)) (c : Vertex (cocones (rimDiagram q)))
    (hc : Mot.IsColimit _ c) : RimColimit q := by
  let f := rimDiagram q
  have := GeoVolumeTwo.MotMappingCore.exponentials.2 (rim : SSet) D
  choose j hj kj using fun i => actualLeg f (rimVertex i) c
  refine ⟨c,hc,j,hj,?_⟩
  intro z a b
  obtain ⟨k,hk⟩ := (rimHom q hi z).surjective (a,b)
  dsimp only at hk
  apply uniqueOf (desc (v := name f) (g := diagonal _ D) c hc z k)
  intro h
  let m : mk (Named f) ⟶ mk (frozen _ (apex f c)) := homMk (component c)
  change (m ≫ send (diagonal _ D) h = k) ↔ _
  rw [← (rimHom q hi z).injective.eq_iff,hk,Prod.mk.injEq]
  rw [restrictComp,restrictComp]
  change (restrictHom f (rimVertex 0) (homMk (component c)) ≫ h = a ∧
    restrictHom f (rimVertex 1) (homMk (component c)) ≫ h = b) ↔ _
  rw [kj 0,kj 1]
end Universal

lemma rimExists {C A : SSet.{u+1}} [C.Quasicategory]
    (hc : HasSmallColimits.{u+1,u} C) (q : domain ⟶ Mapping A C)
    (hi : Initial (zeroValue q)) : RimColimit q := by
  have := GeoVolumeTwo.MotMappingCore.exponentials.2 A C
  obtain ⟨c,hc',_⟩ := Family.jointOfFamily 0 (rimDiagram q) (hc _ Size.rim_small)
  exact rimUniversal q hi c hc'

end RimProof

theorem Pointed.rimColimit : Expected.rimColimit.{u} := by
  intro k _ M t ht loc y hy L R e₁ e₂ adj ff F af sm hs sep b h hcalc
  obtain ⟨hi,_,_⟩ := product.{u} M t ht loc hy L R e₁ e₂ adj ff F af sm hs sep b h hcalc
  obtain ⟨_,qh,_⟩ := M.line.generated.1.1
  have : (Under y).Quasicategory := GeoVolumeTwo.MotMappingCore.Pointwise.pathsQuasi _ _
  apply RimProof.rimExists (Generation.Fat.colimits M.line.generated.1.2 y)
  rw [Pointed.zero_eq]
  exact GeoVolumeTwo.MotPointedSmash.constantInitial _ hi

end GeoVolumeTwo.Mot.Based.Blocks.Binary
