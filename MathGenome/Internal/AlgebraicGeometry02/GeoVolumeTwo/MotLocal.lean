import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotLocal
open Mot Mot.Relations Mot.MappingUniversal Mot.Kan MotKan MotMappingCore
open MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
set_option maxHeartbeats 800000
variable {A C D T U : SSet.{v}}

lemma cancelPost {f : A ⟶ C} {g : C ⟶ D} (h : SphereIso (f ≫ g)) (hg : SphereIso g) :
    SphereIso f := by
  constructor
  · have e := h.1
    rw [compZero] at e
    exact (hg.1.of_comp_iff' _).mp e
  · intro n x
    have e := h.2 n x
    rw [groupComp] at e
    exact ((hg.2 n _).of_comp_iff' _).mp e

def point (a : Arrow C) := Named (SSet.yonedaEquiv.symm a)

def readEdge (a : Vertex (Arr C)) : Arrow C :=
  SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) a))

lemma constNamed {J : SSet.{v}} (f : J ⟶ C) :
    SSet.const (X := 𝟙_ SSet) (Named f) = name f := by
  rw [Named, ← SSet.const_comp]
  have h : SSet.const (X := 𝟙_ SSet.{v}) PUnit.unit = 𝟙 _ :=
    SemiCartesianMonoidalCategory.toUnit_unique _ _
  rw [h,Category.id_comp]

lemma readPoint (a : Arrow C) : readEdge (point a) = a := by
  rw [readEdge,point,constNamed,name,uncurry_curry, Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

lemma pointRead (a : Vertex (Arr C)) : point (readEdge a) = a := by
  rw [point,readEdge,Equiv.symm_apply_apply,Named,name,Iso.hom_inv_id_assoc,curry_uncurry]
  exact constVertex a _

lemma pointEnd (a : Arrow C) (i : Fin 2) :
    (evalAt C 1 i.rev).app _ (point a) = C.δ i a := by
  let t := SSet.const (X := 𝟙_ SSet) (point a)
  have h := end_uncurry t i.rev
  unfold t at h
  rw [SSet.const_comp,point,constNamed, name, uncurry_curry, ← Category.assoc] at h
  have w : MappingCore.atEnd i.rev (𝟙_ SSet.{v}) ≫ (ρ_ _).hom =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev) := by
    ext m z
    rfl
  rw [w,SSet.const_comp] at h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at e
  change (SSet.yonedaEquiv.symm a).app _ _ = _ at e
  rw [show (SSet.stdSimplex.obj₀Equiv.symm i.rev : Vertex (Δ[1] : SSet.{v})) =
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) by
      fin_cases i <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl] at e
  exact e.symm


namespace Post
variable (x : Vertex C) (e : Vertex (Arr C))
abbrev dataMap (C : SSet.{v}) :=
  lift (edgeRestriction C 0) (edgeRestriction C 2 ≫ src C)
abbrev fixed := lift (SSet.const (X := 𝟙_ SSet) e) (SSet.const (X := 𝟙_ SSet) x)
abbrev Total := fiberProduct (dataMap C) (fixed x e)
abbrev tri := first (dataMap C) (fixed x e)

lemma info : tri x e ≫ edgeRestriction C 0 = SSet.const e ∧
    (tri x e ≫ edgeRestriction C 2) ≫ src C = SSet.const x := by
  have h := (fiberProductSquare (dataMap C) (fixed x e)).w
  constructor
  · have r := congrArg (· ≫ fst (Arr C) C) h
    simpa only [dataMap,fixed,Category.assoc,lift_fst,SSet.comp_const] using r
  · have r := congrArg (· ≫ snd (Arr C) C) h
    simpa only [tri,dataMap,fixed,Category.assoc,lift_snd,SSet.comp_const] using r

def mk (t : T ⟶ Tri C) (h : t ≫ edgeRestriction C 0 = SSet.const e)
    (s : (t ≫ edgeRestriction C 2) ≫ src C = SSet.const x) : T ⟶ Total x e :=
  pairOver t (toUnit _) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,Category.assoc,dataMap,fixed,lift_fst,lift_fst,SSet.comp_const,h]
    · rw [Category.assoc,Category.assoc,dataMap,fixed,lift_snd,lift_snd,SSet.comp_const,
        ← Category.assoc,s])

abbrev short : Total x e ⟶ mappingSpace x ((src C).app _ e) :=
  restrictTo (tri x e ≫ edgeRestriction C 2) (info x e).2
    (by rw [(faceEnds _).2.2,(info x e).1,SSet.const_comp])

abbrev long : Total x e ⟶ mappingSpace x ((tgt C).app _ e) :=
  restrictTo (tri x e ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,(info x e).2])
    (by rw [(faceEnds _).2.1,(info x e).1,SSet.const_comp])

lemma ext {f g : U ⟶ Total x e} (h : f ≫ tri x e = g ≫ tri x e) : f = g :=
  over_ext h (SemiCartesianMonoidalCategory.toUnit_unique _ _)

lemma shortTrivial [C.Quasicategory] : Trivial (short x e) := by
  intro U T i hi
  have : Mono i := hi
  constructor
  intro a b sq
  obtain ⟨t,h,k,l⟩ := liftSpine i (b ≫ forgetEndpoints _ _) (SSet.const e)
    (a ≫ tri x e) (by rw [(mem b).2,SSet.const_comp])
    (by rw [← Category.assoc,← sq.w,Category.assoc]; rfl)
    (by rw [Category.assoc,(info x e).1,SSet.comp_const,SSet.comp_const])
  refine ⟨⟨mk x e t k (by rw [h,(mem b).1]),ext x e ?_,mapExt ?_⟩⟩
  · rw [Category.assoc]; exact l
  · exact h

lemma longTrivial [C.Quasicategory] (he : Good (readEdge e)) : Trivial (long x e) := by
  intro U T i hi
  have : Mono i := hi
  constructor
  intro a b sq
  have g : Good ((flip T C 1).symm (SSet.const e)) := by
    apply detect
    intro j
    rw [eval_flip,constVertex]
    exact he
  obtain ⟨t,h,k,l⟩ := liftRight i (SSet.const e) (b ≫ forgetEndpoints _ _)
    (a ≫ tri x e) (by rw [(mem b).2,SSet.const_comp]) g
    (by rw [Category.assoc,(info x e).1,SSet.comp_const,SSet.comp_const])
    (by rw [← Category.assoc,← sq.w,Category.assoc]; rfl)
  refine ⟨⟨mk x e t h (by rw [← (faceEnds t).1,k,(mem b).1]),ext x e ?_,mapExt ?_⟩⟩
  · rw [Category.assoc]; exact l
  · exact k

end Post

lemma tetrahedron [C.Quasicategory] (a b c : T ⟶ Tri C)
    (h : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 0)
    (k : a ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 0)
    (l : b ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 2) :
    ∃ d : T ⟶ Tri C, d ≫ edgeRestriction C 0 = a ≫ edgeRestriction C 0 ∧
      d ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 ∧
      d ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 1 := by
  have : SSet.InnerFibration (toUnit (Mapping T C)) :=
    (SSet.quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  obtain ⟨z,f,g,r,_⟩ := lift31 (toUnit (Mapping T C)) PUnit.unit
    ((flip T C 2).symm a) ((flip T C 2).symm b) ((flip T C 2).symm c)
    (by rw [face_flip,face_flip,h]) (by rw [face_flip,face_flip,k])
    (by rw [face_flip,face_flip,l]) rfl rfl rfl
  let d := flip T C 2 ((Mapping T C).δ 1 z)
  refine ⟨d,?_,?_,?_⟩
  · apply (flip T C 1).symm.injective
    rw [← face_flip,← face_flip,show (flip T C 2).symm d = _ from Equiv.symm_apply_apply _ _,
      ← f]
    exact (SSet.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) (by decide) z)
  · apply (flip T C 1).symm.injective
    rw [← face_flip,← face_flip,show (flip T C 2).symm d = _ from Equiv.symm_apply_apply _ _,
      ← g]
    exact (SSet.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) (by decide) z).symm
  · apply (flip T C 1).symm.injective
    rw [← face_flip,← face_flip,show (flip T C 2).symm d = _ from Equiv.symm_apply_apply _ _,
      ← r]
    exact (SSet.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) z).symm

lemma restrictExists [C.Quasicategory] (a : Arrow C) (z : Vertex C) :
    ∃ p, Restriction a z p := by
  have m := mem (𝟙 (mappingSpace (C.δ 0 a) z))
  rw [Category.id_comp] at m
  obtain ⟨t,l,r⟩ := compose (SSet.const (point a)) (forgetEndpoints (C.δ 0 a) z)
    (by rw [m.1,SSet.const_comp,show (tgt C).app _ (point a) = _ from pointEnd a 0])
  exact ⟨restrictTo (t ≫ edgeRestriction _ 1)
    (by rw [(faceEnds t).1,l,SSet.const_comp,show (src C).app _ (point a) = _ from pointEnd a 1])
    (by rw [(faceEnds t).2.1,r,m.2]),t,l,r,rfl⟩

lemma replete [C.Quasicategory] (a : Arrow C) (e : Vertex (Arr C)) (he : Good (readEdge e))
    (h : Orthogonal a ((tgt C).app _ e)) : Orthogonal a ((src C).app _ e) := by
  obtain ⟨p,⟨b,b2,b0,b1⟩,hp⟩ := h
  obtain ⟨q,c,c2,c0,c1⟩ := restrictExists a ((src C).app _ e)
  have ht := Post.shortTrivial (C.δ 0 a) e
  let M := mappingSpace (C.δ 0 a) ((src C).app _ e)
  have : HasLiftingProperty (Limits.initial.to M) (Post.short (C.δ 0 a) e) :=
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to _) (Limits.initial.to M) (Post.short (C.δ 0 a) e) (𝟙 M) :=
    ⟨by apply Limits.initial.hom_ext⟩
  let u := sq.lift
  let v := u ≫ Post.long (C.δ 0 a) e
  let w := u ≫ Post.tri (C.δ 0 a) e
  have w2 : w ≫ edgeRestriction C 2 = forgetEndpoints _ _ := by
    change (u ≫ Post.short (C.δ 0 a) e) ≫ forgetEndpoints _ _ = _
    rw [show u ≫ Post.short _ _ = 𝟙 _ from sq.fac_right,Category.id_comp]
  obtain ⟨d,d0,d1,d2⟩ := tetrahedron w (v ≫ b) c
    (by rw [Category.assoc v b,b0]; rfl) (by rw [w2,c0])
    (by rw [Category.assoc,b2,SSet.comp_const,c2])
  rw [Category.assoc,b1,← Category.assoc] at d1
  rw [c1] at d2
  let t := Post.mk (C.δ 1 a) e d (by rw [d0,show w = u ≫ Post.tri _ _ from rfl,Category.assoc,
    (Post.info _ _).1,SSet.comp_const]) (by rw [d2,(mem q).1])
  have : ∀ x y : Vertex C, (mappingSpace x y).KanComplex := mappingKan
  have hv : SphereIso v := (sectionIso _ ht u sq.fac_right).comp
    (trivialIso _ (Post.longTrivial _ e he))
  have hl : t ≫ Post.long _ _ = v ≫ p := mapExt d1
  have hs : t ≫ Post.short _ _ = q := mapExt d2
  have h' := hv.comp ((weakIso _).mp hp)
  rw [← hl] at h'
  have ht' := cancelPost h' (trivialIso _ (Post.longTrivial _ e he))
  refine ⟨q,⟨c,c2,c0,c1⟩,(weakIso _).mpr ?_⟩
  rw [← hs]
  exact ht'.comp (trivialIso _ (Post.shortTrivial _ _))

lemma forgetEnds (x y : Vertex C) : forgetEndpoints x y ≫ src C = SSet.const x ∧
    forgetEndpoints x y ≫ tgt C = SSet.const y := by
  simpa only [Category.id_comp] using mem (𝟙 (mappingSpace x y))

lemma imageFaithful [C.Quasicategory] [D.Quasicategory] {S : Set (Arrow C)} (i : D ⟶ C) (hi : LocalImage S i) :
    Yoneda.fullyFaithful i := by
  have : Mono i := by
    constructor
    intro T a b e
    exact (hi.2 T (b ≫ i) (fun t => hi.1 _)).unique e rfl
  intro x y
  let X := i.app _ x
  let Y := i.app _ y
  let M := mappingSpace X Y
  let r := forgetEndpoints X Y
  have loc : ∀ t : Vertex (Δ[1] ⊗ M), Local S ((uncurry r).app _ t) := by
    rintro ⟨j,t⟩
    obtain ⟨j,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective j
    change Local S (((MappingCore.atEnd j M) ≫ uncurry r).app _ t)
    rw [end_uncurry]
    fin_cases j
    · erw [show r ≫ evalAt C 1 0 = _ from (forgetEnds X Y).1,constVertex]
      exact hi.1 _
    · erw [show r ≫ evalAt C 1 1 = _ from (forgetEnds X Y).2,constVertex]
      exact hi.1 _
  obtain ⟨g,hg,_⟩ := hi.2 _ (uncurry r) loc
  have h : curry g ≫ act i = r := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,hg]
  let inv := restrictTo (x := x) (y := y) (curry g)
    (by apply (cancel_mono i).mp; rw [← ev, h,SSet.const_comp]; exact (forgetEnds X Y).1)
    (by apply (cancel_mono i).mp; rw [← ev, h,SSet.const_comp]; exact (forgetEnds X Y).2)
  let p := restrictTo (x := X) (y := Y) (forgetEndpoints x y ≫ act i)
    (by rw [ev,(forgetEnds x y).1,SSet.const_comp])
    (by rw [ev,(forgetEnds x y).2,SSet.const_comp])
  have e : inv ≫ p = 𝟙 _ := by
    apply mapExt
    rw [Category.id_comp,Category.assoc]
    exact h
  have : Mono p := by
    constructor
    intro T a b w
    apply mapExt
    apply uncurry_injective
    apply (cancel_mono i).mp
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (congrArg (· ≫ r) w)
  have : IsIso p := ⟨inv,(cancel_mono p).mp (by rw [Category.assoc,e,Category.comp_id,Category.id_comp]),e⟩
  have := mappingKan x y
  have := mappingKan X Y
  exact ⟨p,rfl,(weakIso p).mpr (trivialIso p (fun _ _ => inferInstance))⟩

lemma orthoPoint {C : SSet.{u+1}} (a : Arrow C) (z : Vertex C) :
    CompactGeneration.Orthogonal ((src C).app _ (point a)) ((tgt C).app _ (point a)) z
      (point a) ↔ Orthogonal a z := by
  rw [show (src C).app _ (point a) = _ from pointEnd a 1,
    show (tgt C).app _ (point a) = _ from pointEnd a 0]
  exact ⟨fun ⟨p,t,w,h⟩ => ⟨p,⟨t,h⟩,w⟩,fun ⟨p,⟨t,h⟩,w⟩ => ⟨p,t,w,h⟩⟩

lemma isoLocal [C.Quasicategory] {S : Set (Arrow C)} {x y : Vertex C}
    (h : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) (hy : Local S y) :
    Local S x := by
  obtain ⟨e,r⟩ := representative h.hom
  have he : Good (readEdge (point e.edge)) := by
    rw [readPoint,good_iff,r]; exact ⟨h.inv,h.hom_inv_id,h.inv_hom_id⟩
  intro a ha
  have s : (src C).app _ (point e.edge) = x := (pointEnd e.edge 1).trans e.src_eq
  have t : (tgt C).app _ (point e.edge) = y := (pointEnd e.edge 0).trans e.tgt_eq
  rw [← s]
  exact replete a _ he (by rw [t]; exact hy a ha)

lemma reflects {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] {S : Set (Arrow C)}
    {I : Type u} (s : I → Arrow C) (hs : Set.range s = S)
    (L : C ⟶ D) (R : D ⟶ C) (hi : LocalImage S R) (hu : UnitProperty S L R) :
    CompactGeneration.Reflects (fun i => point (s i)) L R := by
  refine ⟨imageFaithful R hi,?_,?_⟩
  · intro z
    have eq : CompactGeneration.Local (fun i => point (s i)) z ↔ Local S z := by
      rw [← hs]
      constructor
      · rintro h _ ⟨i,rfl⟩
        exact (orthoPoint _ _).mp (h i)
      · exact fun h i => (orthoPoint _ _).mpr (h _ ⟨i,rfl⟩)
    rw [eq]
    constructor
    · intro h
      obtain ⟨g,w,_⟩ := hi.2 (𝟙_ SSet) (SSet.const z) (fun t => by rw [constVertex]; exact h)
      refine ⟨g.app _ PUnit.unit,?_⟩
      have r : R.app _ (g.app _ PUnit.unit) = z := by
        change (g ≫ R).app _ PUnit.unit = _
        rw [w,constVertex]
      rw [r]
      exact ⟨Iso.refl _⟩
    · rintro ⟨y,⟨e⟩⟩
      exact isoLocal e (hi.1 y)
  · obtain ⟨H,h,k,w⟩ := hu
    refine ⟨H,h,k,fun x y => ?_⟩
    have r := (orthoPoint (readEdge (H.app _ x)) (R.app _ y)).mpr (w x _ (hi.1 y))
    rw [pointRead] at r
    change CompactGeneration.Orthogonal ((H ≫ evalAt C 1 0).app _ x)
      ((H ≫ evalAt C 1 1).app _ x) _ _ at r
    rw [h,k] at r
    exact r

open Mot.Motivic
lemma quasi {C : SSet.{u+1}} (h : Presentable.{u+1,u} C) : C.Quasicategory := by
  obtain ⟨⟨_,h,_⟩,_⟩ := h
  exact h

lemma stage (hr : Relations.Expected.reflection.{u+1,u})
    (hl : CompactGeneration.Expected.localization.{u}) {C : SSet.{u+1}}
    {G : Vertex C → Prop} (hg : CompactGeneration.Conclusion C G)
    (S : Set (Arrow C)) (hs : Small.{u} S)
    (hc : ∀ a ∈ S, Compact.{u+1,u} (C.δ 1 a) ∧ Compact.{u+1,u} (C.δ 0 a)) :
    Nonempty (Stage C S G) := by
  obtain ⟨D,L,R,hd,hi,hu,hp,hv,_,hw⟩ := hr C hg.1 S hs
  have := quasi hd
  have := quasi hg.1
  let s : Shrink.{u} S → Arrow C := fun i => ((equivShrink S).symm i).val
  have e : Set.range s = S := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩; exact ((equivShrink S).symm i).property
    · intro h
      exact ⟨equivShrink S ⟨a,h⟩,by simp [s]⟩
  have r := reflects s e L R hi hu
  have m := hl C D G hg _ _ (by
    intro i k
    have q := hc (s i) (by rw [← e]; exact ⟨i,rfl⟩)
    fin_cases k
    · change Compact ((src C).app _ (point (s i)))
      rw [show (src C).app _ (point (s i)) = _ from pointEnd (s i) 1]
      exact q.1
    · change Compact ((tgt C).app _ (point (s i)))
      rw [show (tgt C).app _ (point (s i)) = _ from pointEnd (s i) 0]
      exact q.2) L R r
  exact ⟨⟨D,L,R,hi,hu,hp,hv,hw,m.1,m.2.1,m.2.2⟩⟩

variable {k : Type u} [Field k] {J : SSet.{u+1}}
open MotSite
lemma siteLevel (k : Type u) [Field k] (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((B k).obj n) := by
  have := (smallSite k).2.1
  change Small.{u} (Fin (n.unop.len+1) ⥤ Site k)
  infer_instance

lemma siteSmall (k : Type u) [Field k] : Small.{u} (B k).N := by
  have (n : ℕ) : Small.{u} ((B k) _⦋n⦌) := siteLevel k _
  apply small_of_injective (f := fun x : (B k).N =>
    (⟨x.dim,x.simplex⟩ : Σ n : ℕ, (B k) _⦋n⦌))
  rintro ⟨⟨n,x⟩,h⟩ ⟨⟨m,y⟩,g⟩ e
  cases e
  rfl

lemma smallDiagrams (k : Type u) [Field k] (J : SSet.{u+1})
    (h : ∀ n, Small.{u} (J.obj n)) : Small.{u} (J ⟶ B k) := by
  have := siteLevel k
  apply small_of_injective (f := fun f : J ⟶ B k => fun n (x : J.obj n) => f.app n x)
  intro f g e
  ext n x
  exact congrFun (congrFun e n) x

lemma smallCones [J.Finite] (f : J ⟶ B k) : Small.{u} (Vertex (cocones f)) := by
  have := siteLevel k (Opposite.op ⦋0⦌)
  have : Small.{u} (Arrow (Mapping J (B k))) := by
    have := smallDiagrams k (J ⊗ Δ[1]) (by
      intro n
      change Small.{u} (J.obj n × (Δ[1] : SSet.{u+1}).obj n)
      infer_instance)
    exact small_of_injective (MotMappingCore.Pointwise.Prism.un_inj (n := 1))
  have : Small.{u} (Vertex (Arr (Mapping J (B k)))) :=
    small_of_injective (f := readEdge) (Function.LeftInverse.injective pointRead)
  change Small.{u} { p : Vertex (B k) × Vertex (Arr (Mapping J (B k))) // _ }
  infer_instance

variable {j : B k ⟶ P k} {f : J ⟶ B k} {d : Vertex (cocones f)}
open MotMappingPointwise in
lemma comparisons [J.Finite] (h : HasSmallColimits.{u+1,u} (P k))
    (j : B k ⟶ P k) (f : J ⟶ B k) (d : Vertex (cocones f)) :
    Nonempty (Motivic.Comparison j f d) := by
  let t := (mapCocone f j).app _ d
  obtain ⟨c,hc⟩ := h J (by infer_instance) (f ≫ j)
  obtain ⟨a,_⟩ := obtainArrow (hc t)
  obtain ⟨s,r⟩ := mem a
  exact ⟨⟨t,⟨rfl,rfl⟩,c,hc,⟨readSimplex (a ≫ forgetEndpoints _ _),
    readEnd _ _ 0 s, readEnd _ _ 1 r⟩⟩⟩

lemma comparisonSource (c : Motivic.Comparison j f d) :
    (P k).δ 1 c.map = apex (f ≫ j) c.source :=
  (c.factor.map (first _ _)).src_eq

lemma comparisonTarget (c : Motivic.Comparison j f d) :
    (P k).δ 0 c.map = j.app _ (apex f d) :=
  (c.factor.map (first _ _)).tgt_eq.trans c.image.1

lemma descent [ (P k).Quasicategory ] (c : Motivic.Comparison j f d) (Z : Vertex (P k)) :
    Orthogonal c.map Z ↔ Descent c Z := by
  have (x y : Vertex (P k)) := mappingKan x y
  have (x y : Vertex (Mapping J (P k))) := mappingKan x y
  constructor
  · rintro ⟨p,r,hp⟩
    have hu := (universalMaps (f ≫ j) Z).1 c.source c.colimit
    rw [← comparisonSource c] at hu
    obtain ⟨q,t,hq,w⟩ := hu
    exact ⟨p,q,t,r,hq,(weakIso _).mpr (((weakIso _).mp hp).comp ((weakIso _).mp hq)),w⟩
  · rintro ⟨p,q,t,r,hq,h,_⟩
    exact ⟨p,r,(weakIso _).mpr (cancelPost ((weakIso _).mp h) ((weakIso _).mp hq))⟩

variable {Tst : ∀ {f : J ⟶ B k}, Vertex (cocones f) → Prop}
lemma mapsSmall [J.Finite] (t : Tests j J Tst) : Small.{u} (maps t) := by
  have := smallDiagrams k J (fun n => by infer_instance)
  have := @smallCones k _ J _
  let I := Σ f : J ⟶ B k, {d : Vertex (cocones f) // Tst d}
  let a : I → maps t := fun ⟨f,d,h⟩ => ⟨(t f d h).map,f,d,h,rfl⟩
  apply small_of_surjective (f := a)
  rintro ⟨_,f,d,h,rfl⟩
  exact ⟨⟨f,d,h⟩,rfl⟩

lemma mapsCompact [J.Finite] (t : Tests j J Tst)
    (hg : CompactGeneration.Conclusion (P k) (CompactGeneration.FiniteColimitOf j))
    (hc : ∀ b : Vertex (B k), Compact.{u+1,u} (j.app _ b)) :
    ∀ a ∈ maps t, Compact.{u+1,u} ((P k).δ 1 a) ∧ Compact.{u+1,u} ((P k).δ 0 a) := by
  rintro _ ⟨f,d,h,rfl⟩
  rw [comparisonSource,comparisonTarget]
  refine ⟨hg.2.2.1 _ ⟨J,?_,f ≫ j,fun x => ⟨f.app _ x,rfl⟩,_,(t f d h).colimit,rfl⟩,hc _⟩
  rw [Filtered.Below,Cardinal.lift_aleph0,Cardinal.lift_lt_aleph0]
  exact Cardinal.mk_lt_aleph0

lemma testLocal [(P k).Quasicategory] (t : Tests j J Tst) (Z : Vertex (P k)) :
    Local (maps t) Z ↔ ∀ f d h, Descent (t f d h) Z := by
  constructor
  · exact fun r f d h => (descent _ _).mp (r _ ⟨f,d,h,rfl⟩)
  · rintro r _ ⟨f,d,h,rfl⟩
    exact (descent _ _).mpr (r f d h)

theorem construction_conditional (hp : CompactGeneration.Expected.presheaf.{u})
    (hr : Relations.Expected.reflection.{u+1,u})
    (hl : CompactGeneration.Expected.localization.{u}) :
    Motivic.Expected.construction.{u} := by
  intro k _
  obtain ⟨j,y,ff,_,hc,hg⟩ := hp (B k) (siteSmall k)
  have := quasi hg.1
  let e : Tests j Motivic.Void EmptyValue := fun f d _ => (comparisons hg.1.2 j f d).some
  let s : Tests j Span Motivic.Square := fun f d _ => (comparisons hg.1.2 j f d).some
  have := mapsSmall e
  have := mapsSmall s
  obtain ⟨n⟩ := stage hr hl hg (maps e ∪ maps s) (by infer_instance)
    (fun a h => Or.elim h (mapsCompact e hg hc a) (mapsCompact s hg hc a))
  have := siteLevel k (Opposite.op ⦋1⦌)
  have hs : Small.{u} (projections (j ≫ n.L)) := by
    unfold projections
    infer_instance
  obtain ⟨l⟩ := stage hr hl n.generated _ hs (by
    rintro _ ⟨a,_,rfl⟩
    rw [← SSet.δ_naturality_apply,← SSet.δ_naturality_apply]
    exact ⟨n.compact _ (hc _),n.compact _ (hc _)⟩)
  refine ⟨⟨j,y,ff,hg,e,s,n,?_,l,?_⟩⟩
  · intro Z
    rw [← testLocal e,← testLocal s]
    exact ⟨fun h => ⟨fun a ha => h a (.inl ha),fun a ha => h a (.inr ha)⟩,
      fun ⟨u,v⟩ a ha => Or.elim ha (u a) (v a)⟩
  · intro Z
    constructor
    · exact fun h a ha => h _ ⟨a,ha,rfl⟩
    · rintro h _ ⟨a,ha,rfl⟩
      exact h a ha

end GeoVolumeTwo.MotLocal

universe v8_closure_63fa3585225dbeef_u0
theorem _root_.«GeoVolumeTwo».«MotLocal».«construction» : _root_.«GeoVolumeTwo».«Mot».«Motivic».«Expected».«construction».{v8_closure_63fa3585225dbeef_u0} :=
  @_root_.«GeoVolumeTwo».«MotLocal».«construction_conditional».{v8_closure_63fa3585225dbeef_u0} (@_root_.«GeoVolumeTwo».«MotCompact».«presheaf».{v8_closure_63fa3585225dbeef_u0}) (@_root_.«GeoVolumeTwo».«MotRelations».«reflection».{(v8_closure_63fa3585225dbeef_u0 + 1), v8_closure_63fa3585225dbeef_u0}) (@_root_.«GeoVolumeTwo».«MotCompact».«localization».{v8_closure_63fa3585225dbeef_u0})
