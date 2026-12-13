import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaRelativeStep
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaInterchange

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Pointwise.Comparison Transport Family
namespace Restriction.Transformations.Cylinder
open Border
variable {C D T U K : SSet.{u}}
variable [C.Quasicategory] [D.Quasicategory]
set_option maxHeartbeats 1000000

/-- Lift either the spine or the left horn with a prescribed triangle on the parameter subspace. The left horn requires an invertible first edge. -/
lemma horn (p : C ⟶ D) [InnerFibration p] (i : U ⟶ T) [Mono i]
    (a b : T ⟶ Arr C) (j : Fin 3)
    (u : U ⟶ Tri C) (d : T ⟶ Tri D)
    (comm : u ≫ (ihom Δ[2]).map p = i ≫ d)
    (ua : u ≫ edgeRestriction C 2 = i ≫ a)
    (ub : u ≫ edgeRestriction C j = i ≫ b)
    (da : d ≫ edgeRestriction D 2 = a ≫ act p)
    (db : d ≫ edgeRestriction D j = b ≫ act p)
    (h : (j = 0 ∧ a ≫ tgt C = b ≫ src C) ∨
      (j = 1 ∧ a ≫ src C = b ≫ src C ∧ Good ((Pointwise.flip T C 1).symm a))) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = a ∧ z ≫ edgeRestriction C j = b ∧
      i ≫ z = u ∧ z ≫ (ihom Δ[2]).map p = d := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let π : Mapping T C ⟶ q.pt := q.π
  let l : q.pt ⟶ Mapping U C := q.fst
  let r : q.pt ⟶ Mapping T D := q.snd
  have : InnerFibration π := innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner i p q
  have pl : π ≫ l = (MonoidalClosed.pre i).app C := q.π_fst
  have pr : π ≫ r = (ihom T).map p := q.π_snd
  have w : SSet.yonedaEquiv.symm ((Pointwise.flip U C 2).symm u) ≫ (ihom U).map p =
      SSet.yonedaEquiv.symm ((Pointwise.flip T D 2).symm d) ≫ (MonoidalClosed.pre i).app D := by
    rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,pre_flip,← flip_map,comm]
  let t := SSet.yonedaEquiv (q.isPullback.lift _ _ w)
  have tl : l.app _ t = (Pointwise.flip U C 2).symm u := by
    unfold t
    rw [← SSet.yonedaEquiv_comp,show q.isPullback.lift _ _ w ≫ l = _ from q.isPullback.lift_fst _ _ _,Equiv.apply_symm_apply]
  have tr : r.app _ t = (Pointwise.flip T D 2).symm d := by
    unfold t
    rw [← SSet.yonedaEquiv_comp,show q.isPullback.lift _ _ w ≫ r = _ from q.isPullback.lift_snd _ _ _,Equiv.apply_symm_apply]
  have side (k : Fin 3) (e : T ⟶ Arr C) (ue : u ≫ edgeRestriction C k = i ≫ e)
      (de : d ≫ edgeRestriction D k = e ≫ act p) :
      q.pt.δ k t = π.app _ ((Pointwise.flip T C 1).symm e) := by
    apply SSet.yonedaEquiv.symm.injective
    apply q.hom_ext
    · change _ ≫ l = _ ≫ l
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,δ_naturality_apply,tl,
        face_flip,ue,← ConcreteCategory.comp_apply,← NatTrans.comp_app,pl,pre_flip]
    · change _ ≫ r = _ ≫ r
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,δ_naturality_apply,tr,
        face_flip,de,← ConcreteCategory.comp_apply,← NatTrans.comp_app,pr,← flip_map]
  have sol : ∃ x : (Mapping T C) _⦋2⦌,
      (Mapping T C).δ 2 x = (Pointwise.flip T C 1).symm a ∧
      (Mapping T C).δ j x = (Pointwise.flip T C 1).symm b ∧ π.app _ x = t := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h,g⟩
    · obtain ⟨x,s,k,f⟩ := lift21 π t _ _ ((endpoint_iff a b 0 1).mpr h).symm
        (side _ b ub db).symm (side _ a ua da).symm
      exact ⟨x,k,s,f⟩
    · exact relativeTwo π _ _ g ((endpoint_iff b a 1 1).mpr h.symm) t (side _ a ua da) (side _ b ub db)
  obtain ⟨x,s,k,f⟩ := sol
  refine ⟨Pointwise.flip T C 2 x,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,s]
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,k]
  · apply (Pointwise.flip _ _ 2).symm.injective
    rw [← pre_flip,Equiv.symm_apply_apply,← pl,NatTrans.comp_app,ConcreteCategory.comp_apply,f,tl]
  · apply (Pointwise.flip _ _ 2).symm.injective
    rw [flip_map,Equiv.symm_apply_apply,← pr,NatTrans.comp_app,ConcreteCategory.comp_apply,f,tr]

open Square
omit [C.Quasicategory] [D.Quasicategory] in
lemma trianglePost (e : T ⟶ Arr (Arr C)) (p : C ⟶ D) (j : Fin 2) :
    tri (e ≫ act (act p)) j = tri e j ≫ (ihom Δ[2]).map p := by
  apply uncurry_injective
  rw [tri,tri,uncurry_natural_right,uncurry_curry,uncurry_curry,raw,raw,
    act,act,uncurry_natural_right,uncurry_natural_right,Category.assoc,Category.assoc]

lemma squareLift (p : C ⟶ D) [InnerFibration p] (i : U ⟶ T) [Mono i]
    (x y a : T ⟶ Arr C) (w : U ⟶ Arr (Arr C)) (b : T ⟶ Arr (Arr D))
    (g : Good ((Pointwise.flip T C 1).symm x))
    (s : a ≫ src C = x ≫ src C) (t : a ≫ tgt C = y ≫ src C)
    (u : w ≫ src (Arr C) = i ≫ x) (v : w ≫ tgt (Arr C) = i ≫ y)
    (l : w ≫ act (src C) = i ≫ a)
    (bs : b ≫ src (Arr D) = x ≫ act p) (bt : b ≫ tgt (Arr D) = y ≫ act p)
    (bl : b ≫ act (src D) = a ≫ act p) (h : w ≫ act (act p) = i ≫ b) :
    ∃ z : T ⟶ Arr (Arr C), z ≫ src (Arr C) = x ∧ z ≫ tgt (Arr C) = y ∧
      z ≫ act (src C) = a ∧ i ≫ z = w ∧ z ≫ act (act p) = b := by
  have c (j : Fin 2) : tri w j ≫ (ihom Δ[2]).map p = i ≫ tri b j := by
    rw [← trianglePost,h,triPre]
  obtain ⟨d,d₂,d₀,id',pd⟩ := horn p i a y 0 _ _ (c 1) ((left w).trans l)
    ((top w).trans v) ((left b).trans bl) ((top b).trans bt) (.inl ⟨rfl,t⟩)
  obtain ⟨e,e₂,e₁,ie,pe⟩ := horn p i x (d ≫ edgeRestriction C 1) 1 _ _ (c 0)
    ((bottom w).trans u) (by rw [← Category.assoc,id',seam]) ((bottom b).trans bs)
    (by rw [← postFace,pd,seam]) (.inr ⟨rfl,by rw [(faceEnds d).1,d₂,s],g⟩)
  obtain ⟨z,j,k⟩ := Square.glue e d e₁
  refine ⟨z,by rw [← bottom,j,e₂],by rw [← top,k,d₀],by rw [← left,k,d₂],?_,?_⟩
  · apply Square.ext <;> rw [triPre]
    · rw [j,ie]
    · rw [k,id']
  · apply Square.ext <;> rw [trianglePost]
    · rw [j,pe]
    · rw [k,pd]

open Contraction
abbrev zero : pt ⟶ (Δ[1] : SSet.{u}) := atVertex 1 0

local instance : Mono zero.{u} := by
  constructor
  intro Z a b _
  exact SemiCartesianMonoidalCategory.toUnit_unique a b

lemma preZero (A : SSet.{u}) :
    (MonoidalClosed.pre zero).app A = src A ≫ diagonal pt A := by
  apply uncurry_injective
  rw [uncurry_natural_left,diagonal,uncurry_curry]
  conv_lhs => rw [← Category.id_comp ((MonoidalClosed.pre _).app A),uncurry_pre_app]
  rfl

lemma pointEval (A : SSet.{u}) :
    Diagram.evaluate A (J := pt) PUnit.unit ≫ diagonal pt A = 𝟙 _ := by
  rw [← preConst,show SSet.const (X := pt) (PUnit.unit : Vertex pt) = 𝟙 pt from
    SemiCartesianMonoidalCategory.toUnit_unique _ _]
  erw [MonoidalClosed.pre_id]
  rfl

variable (p : C ⟶ D) [InnerFibration p] (q : Rel zero p)
abbrev leg₀ : q.pt ⟶ Mapping pt C := q.fst
abbrev source : q.pt ⟶ C := leg₀ p q ≫ Diagram.evaluate C (J := pt) PUnit.unit
abbrev proj : q.pt ⟶ Arr D := q.snd
abbrev forget : Arr C ⟶ q.pt := q.π

section
omit [C.Quasicategory] [D.Quasicategory] [InnerFibration p]
lemma forgetSource : forget p q ≫ source p q = src C := by
  rw [source,← Category.assoc,show forget p q ≫ leg₀ p q = (MonoidalClosed.pre zero).app C from q.π_fst]
  rw [preZero,Category.assoc,diagEval,Category.comp_id]

lemma forgetProj : forget p q ≫ proj p q = act p := q.π_snd

lemma joint {a b : T ⟶ q.pt} (s : a ≫ source p q = b ≫ source p q)
    (t : a ≫ proj p q = b ≫ proj p q) : a = b := by
  refine q.hom_ext ?_ t
  have h := congrArg (· ≫ diagonal pt C) s
  simp only [source,Category.assoc,pointEval,
    Category.comp_id,Category.comp_id] at h
  exact h

lemma compatible : proj p q ≫ src D = source p q ≫ p := by
  have h : leg₀ p q ≫ (ihom pt).map p =
      proj p q ≫ (MonoidalClosed.pre zero).app D := q.isPullback.w
  rw [preZero,← Category.assoc] at h
  have e : diagonal pt C ≫ (ihom pt).map p = p ≫ diagonal pt D := by
    apply uncurry_injective
    rw [uncurry_natural_right,uncurry_natural_left,diagonal,diagonal,uncurry_curry,uncurry_curry]
    rfl
  rw [← Category.comp_id (proj p q ≫ src D),← diagEval D (J := pt) PUnit.unit,
    ← Category.assoc,← h]
  rw [show leg₀ p q = source p q ≫ diagonal pt C by
        rw [source,Category.assoc,pointEval,Category.comp_id],Category.assoc (source p q) (diagonal pt C),e,
      Category.assoc (source p q),Category.assoc p,diagEval,Category.comp_id]

end
/-- A square starting at an equivalence has a relative filler over the prescribed base square. -/
lemma localSquare (x y : Vertex (Arr C))
    (g : Good (readSimplex (SSet.const (X := pt) x))) :
    Local (forget p q) x y := by
  intro T U w b s t l r h
  let a := b ≫ act (source p q)
  let d := b ≫ act (proj p q)
  have ga : Good ((Pointwise.flip T C 1).symm (SSet.const x)) := by
    simpa only [comp_const] using readGood _ g T
  obtain ⟨z,zs,zt,za,zw,zd⟩ := squareLift p U.ι (SSet.const x) (SSet.const y) a w d ga
    (by unfold a; rw [src,ev,l,const_comp,const_comp,← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app,forgetSource])
    (by unfold a; rw [tgt,ev,r,const_comp,const_comp,← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app,forgetSource])
    (by rw [comp_const,s]) (by rw [comp_const,t])
    (by unfold a; rw [← Category.assoc,← h,actComp,forgetSource])
    (by unfold d; rw [src,ev,l,const_comp,const_comp,← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app,forgetProj])
    (by unfold d; rw [tgt,ev,r,const_comp,const_comp,← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app,forgetProj])
    (by unfold d a; rw [actComp,actComp,compatible])
    (by unfold d; rw [← Category.assoc,← h,actComp,forgetProj])
  refine ⟨z,zs,zt,zw,?_⟩
  apply uncurry_injective
  apply joint p q
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (by rw [actComp,forgetSource,za])
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (by rw [actComp,forgetProj,zd])

lemma liftCylinder (a : K ⟶ C) (d : K ⟶ Arr D) (s : a ≫ p = d ≫ src D)
    (S : K.Subcomplex) (b : (S : SSet) ⟶ Arr C)
    (bs : b ≫ src C = S.ι ≫ a) (bd : b ≫ act p = S.ι ≫ d)
    (v : Vertex K → Vertex (Arr C))
    (vs : ∀ x, (src C).app _ (v x) = a.app _ x)
    (vd : ∀ x, (act p).app _ (v x) = d.app _ x)
    (vb : ∀ x : Vertex (S : SSet), b.app _ x = v x.val)
    (vg : ∀ n (x : K _⦋n+1⦌), x ∉ S.obj _ →
      Good (readSimplex (SSet.const (X := pt) (v (Relative.FirstPoint x))))) :
    ∃ z : K ⟶ Arr C, z ≫ src C = a ∧ z ≫ act p = d ∧ S.ι ≫ z = b := by
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom zero p
  have : Q.pt.Quasicategory := relInner zero p Q
  have : InnerFibration (forget p Q) := innerFibration_pullbackObjObjπ Q
  have w : (a ≫ diagonal pt C) ≫ (ihom pt).map p = d ≫ (MonoidalClosed.pre zero).app D := by
    rw [preZero,← Category.assoc d,← s]
    apply uncurry_injective
    rw [uncurry_natural_right,uncurry_natural_left,uncurry_natural_left,diagonal,diagonal,
      uncurry_curry,uncurry_curry]
    rfl
  let r := Q.isPullback.lift _ _ w
  have rs : r ≫ source p Q = a := by
    rw [source,← Category.assoc,show r ≫ leg₀ p Q = a ≫ diagonal pt C from Q.isPullback.lift_fst _ _ _]
    exact (Category.assoc a (diagonal pt C) _).trans (by rw [diagEval,Category.comp_id])
  have rd : r ≫ proj p Q = d := Q.isPullback.lift_snd _ _ _
  have eq : b ≫ forget p Q = S.ι ≫ r := by
    apply joint p Q
    · rw [Category.assoc,forgetSource,bs,Category.assoc,rs]
    · rw [Category.assoc,forgetProj,bd,Category.assoc,rd]
  have vertices (x : Vertex K) : (forget p Q).app _ (v x) = r.app _ x := by
    have h : SSet.const (X := pt) (v x) ≫ forget p Q = SSet.const x ≫ r := by
      apply joint p Q
      · rw [Category.assoc,forgetSource,Category.assoc,rs,const_comp,const_comp,vs]
      · rw [Category.assoc,forgetProj,Category.assoc,rd,const_comp,const_comp,vd]
    rw [const_comp,const_comp] at h
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
    rwa [constVertex,constVertex] at k
  obtain ⟨z,hz,hb,_⟩ := relativeLift (forget p Q) r S b eq v vertices vb
    (fun n x hx => localSquare p Q _ _ (vg n x hx))
  exact ⟨z,by rw [← forgetSource p Q,← Category.assoc,hz,rs],
    by rw [← forgetProj p Q,← Category.assoc,hz,rd],hb⟩

open Pointwise.Dec
set_option maxHeartbeats 360000
omit [C.Quasicategory] in
lemma arrowPair {a b : T ⟶ Arr (C ⊗ C)}
    (s : a ≫ act (fst _ _) = b ≫ act (fst _ _))
    (t : a ≫ act (snd _ _) = b ≫ act (snd _ _)) : a = b := by
  apply uncurry_injective
  apply CartesianMonoidalCategory.hom_ext
  · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry s
  · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry t

omit [C.Quasicategory] in
lemma vertexPair {a b : Vertex (Arr (C ⊗ C))}
    (s : (act (fst _ _)).app _ a = (act (fst _ _)).app _ b)
    (t : (act (snd _ _)).app _ a = (act (snd _ _)).app _ b) : a = b := by
  have h : SSet.const (X := pt) a = SSet.const b := arrowPair
    (by rw [const_comp,const_comp,s]) (by rw [const_comp,const_comp,t])
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  rwa [constVertex,constVertex] at k

lemma goodSquare (x : Vertex (Arr (Arr C)))
    (h : ∀ i, ∃ z, (act (evalAt C 1 i)).app _ x = frozen Δ[1] z) :
    Good (readSimplex (SSet.const (X := pt) x)) := by
  apply Pointwise.detect
  intro j
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  obtain ⟨z,hz⟩ := h i
  change (Good ((evalAt C 1 i).app _ _))
  rw [← readAct,const_comp,hz,show SSet.const (X := pt) (frozen Δ[1] z) = ident z by
    apply uncurry_injective; rw [frozenEq,ident,uncurry_curry],readIdent]
  exact goodConstant _ _

/-- Extend the cylinder from time zero. Each missing simplex starts where both endpoint tracks are stationary. At missing vertices choose the identity. -/
lemma liftStart (a : K ⟶ Arr C) (h g : K ⟶ Arr C)
    (s : a ≫ src C = h ≫ src C) (t : a ≫ tgt C = g ≫ src C)
    (S : K.Subcomplex) (b : (S : SSet) ⟶ Arr (Arr C))
    (bs : b ≫ src (Arr C) = S.ι ≫ a)
    (bl : b ≫ act (src C) = S.ι ≫ h) (br : b ≫ act (tgt C) = S.ι ≫ g)
    (start : ∀ n (x : K _⦋n⦌), x ∉ S.obj _ →
      let j := Relative.FirstPoint x
      h.app _ j = (still (a ≫ src C)).app _ j ∧
      g.app _ j = (still (a ≫ tgt C)).app _ j) :
    ∃ z : K ⟶ Arr (Arr C), z ≫ src (Arr C) = a ∧ z ≫ act (src C) = h ∧
      z ≫ act (tgt C) = g ∧ S.ι ≫ z = b := by
  classical
  let P := ends (src C) (tgt C)
  have : (C ⊗ C).Quasicategory := productQuasi
  have : InnerFibration P := endsInner C
  let d : K ⟶ Arr (C ⊗ C) := curry (CartesianMonoidalCategory.lift (uncurry h) (uncurry g))
  have dl : d ≫ act (fst C C) = h := by
    apply uncurry_injective
    unfold d; rw [act,uncurry_natural_right,uncurry_curry,lift_fst]
  have dr : d ≫ act (snd C C) = g := by
    apply uncurry_injective
    unfold d; rw [act,uncurry_natural_right,uncurry_curry,lift_snd]
  have sa : a ≫ P = d ≫ src _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [src,← ev,dl]; exact s
    · rw [src,← ev,dr]; exact t
  have sb : b ≫ act P = S.ι ≫ d := by
    apply arrowPair
    · rw [actComp,Category.assoc S.ι,dl]; exact bl
    · rw [actComp,Category.assoc S.ι,dr]; exact br
  let v (x : Vertex K) := if hx : x ∈ S.obj _ then b.app _ ⟨x,hx⟩ else (still a).app _ x
  have vs (x : Vertex K) : (src (Arr C)).app _ (v x) = a.app _ x := by
    unfold v
    split
    · rename_i hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app bs (op ⦋0⦌)) (show Vertex (S : SSet) from ⟨x,hx⟩)
    · change (still a ≫ src (Arr C)).app _ x = _
      rw [src,stillEnd]
  have vd (x : Vertex K) : (act P).app _ (v x) = d.app _ x := by
    unfold v
    split
    · rename_i hx
      have hh := ConcreteCategory.congr_hom (NatTrans.congr_app sb (op ⦋0⦌)) (show Vertex (S : SSet) from ⟨x,hx⟩)
      simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at hh
      exact hh
    · rename_i hx
      have k := start 0 x hx
      simp only [Relative.FirstPoint,yonedaEquiv_symm_zero,constVertex] at k
      apply vertexPair
      · have w : (still a ≫ act P) ≫ act (fst _ _) = still (a ≫ src C) := by
          rw [actComp]; exact stillPost a (src C)
        have hh := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x
        simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at hh
        rw [hh]
        exact
          (k.1.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app dl (op ⦋0⦌)) x).symm)
      · have w : (still a ≫ act P) ≫ act (snd _ _) = still (a ≫ tgt C) := by
          rw [actComp]; exact stillPost a (tgt C)
        have hh := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x
        simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at hh
        rw [hh]
        exact
          (k.2.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app dr (op ⦋0⦌)) x).symm)
  obtain ⟨z,za,zd,zb⟩ := liftCylinder P a d sa S b bs sb v vs vd
    (fun x => by simp [v,x.property]) (by
      intro n x hx
      let j := Relative.FirstPoint x
      apply goodSquare
      intro i
      have k := start _ x hx
      have w := vd j
      fin_cases i
      ·
        have l := ConcreteCategory.congr_hom (NatTrans.congr_app dl (op ⦋0⦌)) j
        rw [NatTrans.comp_app,ConcreteCategory.comp_apply,← w,k.1,stillVertex] at l
        exact ⟨_,l⟩
      ·
        have l := ConcreteCategory.congr_hom (NatTrans.congr_app dr _) j
        rw [NatTrans.comp_app,ConcreteCategory.comp_apply,← w,k.2,stillVertex] at l
        exact ⟨_,l⟩)
  refine ⟨z,za,?_,?_,zb⟩
  · rw [← zd,actComp] at dl; exact dl
  · rw [← zd,actComp] at dr; exact dr

end Restriction.Transformations.Cylinder
namespace Restriction.Transformations.Cylinder
open HomotopicalAlgebra (Fibration)
variable {U T : SSet.{u}}
set_option maxHeartbeats 500000

-- The path replacement argument from the parent draft, specialized here to
-- Kan complexes, where MotKan and Transport supply cancellation directly.

open GeoVolumeTwo.MotMappingPointwise.Border
open GeoVolumeTwo.MotMappingExistence
open CategoryTheory.Limits
namespace Paths
variable {X Y X' Y' : SSet.{u}} (f : X ⟶ Y)

abbrev P := fiberProduct f (src Y)
abbrev left := first f (src Y)
abbrev edge := second f (src Y)
abbrev right := edge f ≫ tgt Y

lemma eqn : edge f ≫ src Y = left f ≫ f := (fiberProductSquare f _).w.symm

/-- Transposition identifies lifting against the mapping path projection
with the homotopy lifting test of MotKan. -/
lemma trivial [X.KanComplex] [Y.KanComplex] :
    Kan.Trivial (right f) ↔ WeakEquivalence f := by
  rw [← MotKan.homotopyTest,← MotKan.boundary]
  constructor
  · intro h n a b H h₀ h₁
    let q := curry ((β_ _ _).hom ≫ H)
    have hq : q ≫ src Y = a ≫ f := by
      unfold q; rw [src,← end_uncurry,uncurry_curry]
      exact h₀
    let d : (∂Δ[n] : SSet) ⟶ P f := pairOver a q hq.symm
    have : HasLiftingProperty ∂Δ[n].ι (right f) := h n
    have sq : CommSq d ∂Δ[n].ι (right f) b := by
      constructor
      change q ≫ tgt Y = _
      unfold q; rw [tgt,← end_uncurry,uncurry_curry]; exact h₁
    let w := sq.lift ≫ edge f
    refine ⟨sq.lift ≫ left f,(β_ _ _).hom ≫ uncurry w,?_,?_,?_,?_⟩
    · rw [← Category.assoc,sq.fac_left]; rfl
    · exact (end_uncurry w 0).trans (by unfold w; rw [Category.assoc,eqn,Category.assoc])
    · exact (end_uncurry w 1).trans sq.fac_right
    · have e : ∂Δ[n].ι ≫ w = q := by unfold w; rw [← Category.assoc,sq.fac_left]; rfl
      have k := congrArg uncurry e
      unfold q at k
      rw [uncurry_natural_left,uncurry_curry] at k
      exact congrArg ((β_ _ _).hom ≫ ·) k
  · intro h n
    constructor
    intro a b sq
    let w := a ≫ edge f
    obtain ⟨d,H,l,u,v,k⟩ := h n (a ≫ left f) b ((β_ _ _).hom ≫ uncurry w)
      ((end_uncurry w 0).trans (by change (a ≫ edge f) ≫ src Y = _; rw [Category.assoc,eqn,Category.assoc]))
      ((end_uncurry w 1).trans sq.w)
    let z := curry ((β_ _ _).hom ≫ H)
    have t : z ≫ src Y = d ≫ f := by unfold z; rw [src,← end_uncurry,uncurry_curry]; exact u
    refine ⟨⟨pairOver d z t.symm,over_ext l ?_,?_⟩⟩
    · change ∂Δ[n].ι ≫ z = w
      apply uncurry_injective
      unfold z
      rw [uncurry_natural_left,uncurry_curry]
      exact congrArg ((β_ _ _).hom ≫ ·) k
    · change z ≫ tgt Y = _
      unfold z; rw [tgt,← end_uncurry,uncurry_curry]; exact v

variable {f} {g : X' ⟶ Y'} {r : X ⟶ X'} {s : Y ⟶ Y'}
def pullbackMap (w : f ≫ s = r ≫ g) : P f ⟶ P g :=
  pairOver (left f ≫ r) (edge f ≫ act s) (by
    rw [Category.assoc,← w,← Category.assoc,← eqn]; exact (ev (edge f) s 0).symm)

lemma natural (w : f ≫ s = r ≫ g) :
    pullbackMap w ≫ right g = right f ≫ s := ev (edge f) s 1

def joint (w : f ≫ s = r ≫ g) : P f ⟶ fiberProduct s (right g) :=
  pairOver (right f) (pullbackMap w) (natural w).symm

lemma extendEdge [Fibration s] (i : U ⟶ T) (hi : anodyneExtensions i)
    (a : U ⟶ Arr Y) (b : T ⟶ Arr Y') (l k : T ⟶ Y)
    (h₀ : a ≫ src Y = i ≫ l) (h₁ : a ≫ tgt Y = i ≫ k)
    (e₀ : b ≫ src Y' = l ≫ s) (e₁ : b ≫ tgt Y' = k ≫ s)
    (h : a ≫ act s = i ≫ b) :
    ∃ d : T ⟶ Arr Y, i ≫ d = a ∧ d ≫ act s = b ∧ d ≫ src Y = l ∧ d ≫ tgt Y = k := by
  let R := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι s
  let proj : Arr Y ⟶ R.pt := R.π
  let lproj : R.pt ⟶ Mapping Border.bd Y := R.fst
  let rproj : R.pt ⟶ Arr Y' := R.snd
  have pl : proj ≫ lproj = (MonoidalClosed.pre ∂Δ[1].ι).app Y := R.π_fst
  have pr : proj ≫ rproj = act s := R.π_snd
  have comm : pairEnds l k ≫ (ihom Border.bd).map s = b ≫ (MonoidalClosed.pre ∂Δ[1].ι).app Y' :=
    (pairPost _ _ _).trans ((pairIff _ _ b).mpr ⟨e₀,e₁⟩).symm
  let z := R.isPullback.lift _ _ comm
  have zl : z ≫ lproj = pairEnds l k := R.isPullback.lift_fst _ _ _
  have zr : z ≫ rproj = b := R.isPullback.lift_snd _ _ _
  have : HasLiftingProperty i proj := hi _ ((HomotopicalAlgebra.fibration_iff _).mp
    (MotKan.restriction _ _ R).1)
  have sq : CommSq a i proj z := by
    constructor
    apply R.hom_ext
    · change _ ≫ lproj = _ ≫ lproj
      rw [Category.assoc,pl,Category.assoc _ z,zl,pairPre]
      exact (pairIff _ _ a).mpr ⟨h₀,h₁⟩
    · change _ ≫ rproj = _ ≫ rproj
      rw [Category.assoc,pr,Category.assoc _ z,zr]; exact h
  have eq := congrArg (· ≫ lproj) sq.fac_right
  have eq' := congrArg (· ≫ rproj) sq.fac_right
  rw [Category.assoc,pl,zl] at eq
  rw [Category.assoc,pr,zr] at eq'
  exact ⟨sq.lift,sq.fac_left,eq',(pairIff _ _ _).mp eq⟩

lemma jointFib [Fibration r] [Fibration s] (w : f ≫ s = r ≫ g) : Fibration (joint w) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A D i hi
  have ha : anodyneExtensions i := fun _ _ _ h => h _ hi
  have : HasLiftingProperty i r := ha _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  constructor
  intro x y sq
  let b := y ≫ second s (right g)
  let d := y ≫ first s (right g)
  have u : x ≫ right f = i ≫ d := congrArg (· ≫ first _ _) sq.w
  have v : x ≫ pullbackMap w = i ≫ b := congrArg (· ≫ second _ _) sq.w
  have h : CommSq (x ≫ left f) i r (b ≫ left g) := ⟨congrArg (· ≫ left g) v⟩
  have bg : (b ≫ edge g) ≫ src Y' = (h.lift ≫ f) ≫ s := by
    rw [Category.assoc,eqn,Category.assoc h.lift,w,← Category.assoc h.lift,h.fac_right,Category.assoc]; rfl
  have be : (b ≫ edge g) ≫ tgt Y' = d ≫ s :=
    congrArg (y ≫ ·) (fiberProductSquare s (right g)).w.symm
  obtain ⟨l,il,ls,l₀,l₁⟩ := extendEdge (s := s) i ha (x ≫ edge f) (b ≫ edge g) (h.lift ≫ f) d
    (by rw [Category.assoc,eqn,← Category.assoc i,h.fac_left]; rfl) u bg be
    (congrArg (· ≫ edge g) v)
  let t : D ⟶ P f := pairOver h.lift l l₀.symm
  refine ⟨⟨t,over_ext h.fac_left il,over_ext l₁ ?_⟩⟩
  change t ≫ pullbackMap w = b
  exact over_ext h.fac_right ls

lemma relative [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    [Fibration r] [Fibration s] (w : f ≫ s = r ≫ g)
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) (j : U ⟶ T) [Mono j]
    (x : U ⟶ P f) (y : T ⟶ Y) (z : T ⟶ P g)
    (e : x ≫ right f = j ≫ y) (d : x ≫ pullbackMap w = j ≫ z)
    (k : y ≫ s = z ≫ right g) :
    ∃ l : T ⟶ P f, j ≫ l = x ∧ l ≫ right f = y ∧ l ≫ pullbackMap w = z := by
  have ht := (trivial f).mpr hf
  have hu : Kan.Trivial (first s (right g)) := by
    unfold Kan.Trivial
    exact MorphismProperty.of_isPullback (fiberProductSquare s (right g)).flip ((trivial g).mpr hg)
  have := trivialFib _ hu
  have := trivialFib _ ht
  have : (P f).KanComplex := HomotopicalAlgebra.isFibrant_of_fibration (right f)
  have : (fiberProduct s (right g)).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (first s (right g))
  have hj : Kan.Trivial (joint w) := (MotKan.equivalence _).mpr
    ⟨jointFib w,cancelWeak (b := first s (right g)) ((MotKan.equivalence _).mp hu).2 ((MotKan.equivalence _).mp ht).2⟩
  have : HasLiftingProperty j (joint w) := hj _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq x j (joint w) (pairOver y z k) := ⟨over_ext e d⟩
  exact ⟨sq.lift,sq.fac_left,congrArg (· ≫ first _ _) sq.fac_right,
    congrArg (· ≫ second _ _) sq.fac_right⟩

variable {Z Z' B B' : SSet.{u}}
variable {h : Z ⟶ Z'} {v : B ⟶ B'}
  {i : B ⟶ X} {j : B ⟶ Z} {k : Z ⟶ X'}
  {i' : B' ⟶ Y} {j' : B' ⟶ Z'} {k' : Z' ⟶ Y'}

lemma pathSquare (a : v ≫ i' = i ≫ f) (b : v ≫ j' = j ≫ h)
    (c : h ≫ k' = k ≫ g) (w : f ≫ s = r ≫ g)
    (e : IsPullback i j r k) (e' : IsPullback i' j' s k') :
    IsPullback (pullbackMap a) (pullbackMap b) (pullbackMap w) (pullbackMap c) := by
  have projections {T L : SSet.{u}} {d₁ d₂ : T ⟶ Arr L} (l : L ⟶ Y) (m : L ⟶ Z')
      (pb : IsPullback l m s k') (u : d₁ ≫ act l = d₂ ≫ act l)
      (z : d₁ ≫ act m = d₂ ≫ act m) : d₁ = d₂ := by
    apply uncurry_injective
    apply pb.hom_ext
    · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry u
    · rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry z
  have sq : CommSq (pullbackMap a) (pullbackMap b) (pullbackMap w) (pullbackMap c) := by
    constructor
    apply over_ext
    · change (left v ≫ i) ≫ r = (left v ≫ j) ≫ k
      rw [Category.assoc,Category.assoc,e.w]
    · change (edge v ≫ act i') ≫ act s = (edge v ≫ act j') ≫ act k'
      rw [actComp,actComp,e'.w]
  refine IsPullback.mk' sq.w ?_ ?_
  · intro T x y hx hy
    apply over_ext
    · apply e.hom_ext
      · exact congrArg (· ≫ left f) hx
      · exact congrArg (· ≫ left h) hy
    · apply projections i' j' e'
      · exact congrArg (· ≫ edge f) hx
      · exact congrArg (· ≫ edge h) hy
  · intro T x y hx
    have m : (x ≫ left f) ≫ r = (y ≫ left h) ≫ k := congrArg (· ≫ left g) hx
    have n : (x ≫ edge f) ≫ act s = (y ≫ edge h) ≫ act k' := congrArg (· ≫ edge g) hx
    have t : uncurry (x ≫ edge f) ≫ s = uncurry (y ≫ edge h) ≫ k' := by
      rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry n
    let l := e.lift _ _ m
    let d := curry (e'.lift _ _ t)
    have li : l ≫ i = x ≫ left f := e.lift_fst _ _ _
    have lj : l ≫ j = y ≫ left h := e.lift_snd _ _ _
    have di : d ≫ act i' = x ≫ edge f := by
      apply uncurry_injective
      unfold d
      rw [act,uncurry_natural_right,uncurry_curry,e'.lift_fst]
    have dj : d ≫ act j' = y ≫ edge h := by
      apply uncurry_injective
      unfold d
      rw [act,uncurry_natural_right,uncurry_curry,e'.lift_snd]
    have eq : l ≫ v = d ≫ src B' := by
      apply e'.hom_ext
      · rw [Category.assoc,a,← Category.assoc,li,src,← ev,di,Category.assoc x,Category.assoc x,← src,eqn]
      · rw [Category.assoc,b,← Category.assoc,lj,src,← ev,dj,Category.assoc y,Category.assoc y,← src,eqn]
    exact ⟨pairOver l d eq,over_ext li di,over_ext lj dj⟩

/-- Compare pullbacks of Kan complexes by solving the path lifting test compatibly on the two factors. -/
lemma pullWeak [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    [Z.KanComplex] [Z'.KanComplex] [B.KanComplex] [B'.KanComplex]
    [Fibration r] [Fibration s] (a : v ≫ i' = i ≫ f) (b : v ≫ j' = j ≫ h)
    (c : h ≫ k' = k ≫ g) (w : f ≫ s = r ≫ g)
    (e : IsPullback i j r k) (e' : IsPullback i' j' s k')
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) (hh : WeakEquivalence h) :
    WeakEquivalence v := by
  apply (trivial v).mp
  intro U T m hm
  have : Mono m := hm
  constructor
  intro x y sq
  have E := pathSquare a b c w e e'
  have : HasLiftingProperty m (right h) := (trivial h).mpr hh _ hm
  have d : CommSq (x ≫ pullbackMap b) m (right h) (y ≫ j') := by
    constructor
    rw [Category.assoc,natural,← Category.assoc,sq.w,Category.assoc]
  obtain ⟨t,l,u,o⟩ := relative w hf hg m (x ≫ pullbackMap a) (y ≫ i')
    (d.lift ≫ pullbackMap c)
    (by rw [Category.assoc,natural,← Category.assoc,sq.w,Category.assoc])
    (by rw [Category.assoc,E.w,← Category.assoc m,d.fac_left,Category.assoc])
    (by rw [Category.assoc,e'.w,Category.assoc d.lift,natural,← Category.assoc d.lift,d.fac_right,
      Category.assoc])
  refine ⟨⟨E.lift t d.lift o,E.hom_ext ?_ ?_,e'.hom_ext ?_ ?_⟩⟩
  · rw [Category.assoc,E.lift_fst,l]
  · rw [Category.assoc,E.lift_snd,d.fac_left]
  · rw [Category.assoc,← natural a,← Category.assoc,E.lift_fst,u]
  · rw [Category.assoc,← natural b,← Category.assoc,E.lift_snd,d.fac_right]
end Paths

variable {K L M E : SSet.{u}}
abbrev NatSpace (h : K ⟶ E) (y : Vertex E) :=
  mappingSpace (Named h) ((diagonal K E).app _ y)

local instance natKan [E.Quasicategory] (h : K ⟶ E) (y : Vertex E) :
    (NatSpace h y).KanComplex := mappingKan _ _

variable {h : K ⟶ E} {h' : L ⟶ E} {y : Vertex E}
def rawNat (a : T ⟶ NatSpace h y) : K ⊗ T ⟶ Arr E :=
  Border.swap (a ≫ forgetEndpoints _ _)

lemma natExt {a b : T ⟶ NatSpace h y} (e : rawNat a = rawNat b) : a = b :=
  mapExt (swapInj e)

lemma rawEnds (a : T ⟶ NatSpace h y) :
    rawNat a ≫ src E = fst K T ≫ h ∧ rawNat a ≫ tgt E = SSet.const y := by
  constructor
  · rw [rawNat,src,swapEnd,← src,(mem a).1,constName,name,uncurry_natural_left,uncurry_curry]
    rfl
  · exact (swappedEnd _ _ _).mpr (mem a).2

lemma packNat (z : K ⊗ T ⟶ Arr E) (s : z ≫ src E = fst K T ≫ h)
    (t : z ≫ tgt E = SSet.const y) : ∃ a : T ⟶ NatSpace h y, rawNat a = z := by
  obtain ⟨a,rfl⟩ := swapSurj z
  have w : a ≫ src _ = SSet.const (Named h) := by
    apply uncurry_injective
    rw [src,← swapEnd,← src,s,constName,name,uncurry_natural_left,uncurry_curry]; rfl
  exact ⟨restrictTo a w ((swappedEnd _ _ _).mp t),rfl⟩

lemma rawParam (a : T ⟶ NatSpace h y) (j : U ⟶ T) :
    rawNat (j ≫ a) = (K ◁ j) ≫ rawNat a := by rw [rawNat,Category.assoc,swapLeft]; rfl

def res (r : L ⟶ K) (e : r ≫ h = h') (y : Vertex E) : NatSpace h y ⟶ NatSpace h' y :=
  restrictTo (forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre r).app E))
    (by
      have s := (mem (𝟙 (NatSpace h y))).1
      rw [Category.id_comp] at s
      rw [src,ev,← src,s,const_comp,namedPre,e])
    (by
      have t := (mem (𝟙 (NatSpace h y))).2
      rw [Category.id_comp] at t
      rw [tgt,ev,← tgt,t,const_comp,preDiagApp])

lemma rawRes (a : T ⟶ NatSpace h y) (r : L ⟶ K) (e : r ≫ h = h') :
    rawNat (a ≫ res r e y) = (r ▷ T) ≫ rawNat a := by
  rw [rawNat,rawNat,← swapPre,Category.assoc]; rfl

lemma resWeak (r : L ⟶ K) (e : r ≫ h = h') (y : Vertex E) :
    WeakEquivalence (res r e y) ↔ WeakEquivalence
      (Interchange.Expected.induced ((MonoidalClosed.pre r).app E) (Named h) ((diagonal K E).app _ y)) := by
  have general {A B : SSet.{u}} (p : A ⟶ B) (x z : Vertex A) (u v : Vertex B)
      (a : mappingSpace x z ⟶ mappingSpace u v)
      (ha : a ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p)
      (l : p.app _ x = u) (k : p.app _ z = v) :
      WeakEquivalence a ↔ WeakEquivalence (Interchange.Expected.induced p x z) := by
    subst u v
    rw [show a = Interchange.Expected.induced p x z from mapExt ha]
  exact general _ _ _ _ _ _ rfl ((namedPre _ _).trans (congrArg Named e)) (preDiagApp _ _)

def transpose (a : T ⟶ Arr (Arr E)) : T ⟶ Arr (Arr E) := curry (Border.swap a)
lemma transTwice (a : T ⟶ Arr (Arr E)) : transpose (transpose a) = a := by
  apply uncurry_injective
  apply uncurry_injective
  unfold transpose Border.swap
  simp only [uncurry_curry]
  rfl

lemma transPre (a : T ⟶ Arr (Arr E)) (i : U ⟶ T) :
    transpose (i ≫ a) = i ≫ transpose a := by
  rw [transpose,transpose,swapLeft,curry_natural_left]

lemma transSide (a : T ⟶ Arr (Arr E)) (i : Fin 2) :
    transpose a ≫ act (evalAt E 1 i) = a ≫ evalAt (Arr E) 1 i := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,transpose,uncurry_curry,swapEnd]

lemma transEnd (a : T ⟶ Arr (Arr E)) (i : Fin 2) :
    transpose a ≫ evalAt (Arr E) 1 i = a ≫ act (evalAt E 1 i) := by
  rw [← transSide,transTwice]

/-- A transformation from the track to the identity at y. Transposing its two interval coordinates exposes its time slices. -/
abbrev Box (H : K ⟶ Arr E) (y : Vertex E) := NatSpace H (frozen Δ[1] y)
variable {H : K ⟶ Arr E} {G : L ⟶ Arr E}

def sheet (a : T ⟶ Box H y) := transpose (rawNat a)

lemma sheetExt {a b : T ⟶ Box H y} (e : sheet a = sheet b) : a = b := by
  apply natExt
  simpa only [sheet,transTwice] using congrArg transpose e

lemma sides (a : T ⟶ Box H y) :
    sheet a ≫ act (src E) = fst K T ≫ H ∧
    sheet a ≫ act (tgt E) = SSet.const (frozen Δ[1] y) := by
  unfold sheet src tgt
  rw [transSide,transSide]
  exact rawEnds a

lemma packBox (z : K ⊗ T ⟶ Arr (Arr E)) (s : z ≫ act (src E) = fst K T ≫ H)
    (t : z ≫ act (tgt E) = SSet.const (frozen Δ[1] y)) :
    ∃ a : T ⟶ Box H y, sheet a = z := by
  obtain ⟨a,ha⟩ := packNat (h := H) (y := frozen Δ[1] y) (transpose z)
    (by rw [src,transEnd]; exact s) (by rw [tgt,transEnd]; exact t)
  exact ⟨a,by rw [sheet,ha,transTwice]⟩

lemma sheetParam (a : T ⟶ Box H y) (j : U ⟶ T) :
    sheet (j ≫ a) = (K ◁ j) ≫ sheet a := by rw [sheet,rawParam,transPre]; rfl

lemma sheetRes (a : T ⟶ Box H y) (r : L ⟶ K) (e : r ≫ H = G) :
    sheet (a ≫ res r e (frozen Δ[1] y)) = (r ▷ T) ≫ sheet a := by
  rw [sheet,rawRes,transPre]; rfl

open Contraction

lemma frozenEnd (i : Fin 2) (y : Vertex E) :
    (evalAt E 1 i).app _ (frozen Δ[1] y) = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (diagEval E (J := Δ[1]) (stdSimplex.const 1 i _)) (op ⦋0⦌)) y

lemma endFamily (i : Fin 2) (e : H ≫ evalAt E 1 i = h) (y : Vertex E) :
    ∃ p : Box H y ⟶ NatSpace h y, rawNat p = sheet (𝟙 (Box H y)) ≫ evalAt _ 1 i := by
  apply packNat
  · rw [← ev, (sides _).1, Category.assoc,e]
  · rw [← ev, (sides _).2,const_comp,frozenEnd]

def atTime (i : Fin 2) (e : H ≫ evalAt E 1 i = h) (y : Vertex E) :=
  (endFamily i e y).choose

lemma atTimeEq (a : T ⟶ Box H y) (i : Fin 2) (e : H ≫ evalAt E 1 i = h) :
    rawNat (a ≫ atTime i e y) = sheet a ≫ evalAt _ 1 i := by
  rw [rawParam,atTime,(endFamily i e y).choose_spec,← Category.assoc,← sheetParam,Category.comp_id]

lemma timeNat (r : L ⟶ K) (e : r ≫ H = G) (w : r ≫ h = h') (i : Fin 2)
    (a : H ≫ evalAt E 1 i = h) (b : G ≫ evalAt E 1 i = h') (y : Vertex E) :
    res r e (frozen Δ[1] y) ≫ atTime i b y = atTime i a y ≫ res r w y := by
  apply natExt
  rw [atTimeEq,rawRes,← Category.id_comp (res r e _),sheetRes,
    ← Category.id_comp (atTime i a _),atTimeEq,Category.assoc]

lemma finishTrivial [E.Quasicategory] (e : H ≫ tgt E = h) (y : Vertex E) :
    Kan.Trivial (atTime 1 e y) := by
  intro U T j hj
  have : Mono j := hj
  constructor
  intro a b sq
  let d := fst K T ≫ H
  have u : sheet a ≫ tgt (Arr E) = (K ◁ j) ≫ rawNat b := by
    rw [← rawParam,← sq.w,atTimeEq]
  have : Mono (K ◁ j) := by
    constructor
    intro V f g e
    apply CartesianMonoidalCategory.hom_ext
    · exact congrArg (· ≫ fst K T) e
    · apply (cancel_mono j).mp
      exact congrArg (· ≫ snd K T) e
  obtain ⟨z,l,r,t,k⟩ := fillLim (K ◁ j) d y (𝟙 E) (rawNat b) (sheet a)
    (by rw [(rawEnds b).1,act,CategoryTheory.Functor.map_id,Category.comp_id]
        unfold d; rw [Category.assoc,e])
    (by rw [(rawEnds b).2,constantArrow,const_comp,frozenEnd])
    u (by rw [(sides a).1,act,CategoryTheory.Functor.map_id,Category.comp_id]; rfl)
    (by rw [(sides a).2,constantArrow,comp_const])
  rw [act,act,CategoryTheory.Functor.map_id,Category.comp_id] at l
  rw [constantArrow] at r
  obtain ⟨w,hw⟩ := packBox (H := H) z l r
  exact ⟨⟨w,sheetExt (by rw [sheetParam,hw,k]),natExt (by rw [atTimeEq,hw]; exact t)⟩⟩

abbrev fixed (K : SSet.{u}) (x : Vertex E) := SSet.const (X := K) x

def readConst {x : Vertex E} (a : T ⟶ NatSpace (fixed K x) y) :
    T ⟶ Mapping K (mappingSpace x y) :=
  curry (restrictTo (rawNat a) ((rawEnds a).1.trans (comp_const _ _)) (rawEnds a).2)

lemma readConstEq {x : Vertex E} (a : T ⟶ NatSpace (fixed K x) y) :
    uncurry (readConst a) ≫ forgetEndpoints _ _ = rawNat a := by
  rw [readConst,uncurry_curry]; rfl

lemma fixedFib [E.Quasicategory] (r : L ⟶ K) [Mono r] (x y : Vertex E) :
    Fibration (res r (show r ≫ fixed K x = fixed L x from comp_const _ _) y) := by
  have := mappingKan x y
  rw [modelCategoryQuillen.fibration_iff]
  intro U T j hj
  constructor
  intro a b sq
  let p := (MonoidalClosed.pre r).app (mappingSpace x y)
  have : Fibration p := by unfold p; infer_instance
  have : HasLiftingProperty j p := ((modelCategoryQuillen.fibration_iff _).mp this) _ hj
  have w : CommSq (readConst a) j p (readConst b) := by
    constructor
    apply uncurry_injective
    apply mapExt
    unfold p
    rw [uncurry_pre_app,uncurry_natural_left,Category.assoc,Category.assoc,
      readConstEq,readConstEq,← rawParam,← sq.w,rawRes]
  obtain ⟨c,hc⟩ := packNat (h := fixed K x) (y := y) (uncurry w.lift ≫ forgetEndpoints x y)
    (by rw [fixed,comp_const]; exact (mem (uncurry w.lift)).1) (mem (uncurry w.lift)).2
  refine ⟨⟨c,natExt ?_,natExt ?_⟩⟩
  · rw [rawParam,hc,← Category.assoc,← uncurry_natural_left,w.fac_left,readConstEq]
  · rw [rawRes,hc,← Category.assoc,← uncurry_pre_app,w.fac_right,readConstEq]

variable {x : Vertex E}

def Anchored (r : L ⟶ K) (H : K ⟶ Arr E) (x : Vertex E) : Prop :=
  ∀ n (t : K _⦋n⦌), t ∉ (Subcomplex.range r).obj _ →
    H.app _ (Relative.FirstPoint t) = frozen Δ[1] x

/-- Glue a parameter boundary and the restriction to the rim, then extend with the entire time-zero transformation fixed. -/
lemma extendStart [E.Quasicategory] (r : L ⟶ K) [Mono r] (e : r ≫ H = G)
    (a : H ≫ src E = fixed K x) (b : G ≫ src E = fixed L x) (anchor : Anchored r H x)
    (U : T.Subcomplex) (u : (U : SSet) ⟶ Box H y)
    (v : T ⟶ NatSpace (fixed K x) y) (w : T ⟶ Box G y)
    (uv : u ≫ atTime 0 a y = U.ι ≫ v)
    (uw : u ≫ res r e (frozen Δ[1] y) = U.ι ≫ w)
    (vw : v ≫ res r (show r ≫ fixed K x = fixed L x from comp_const _ _) y =
      w ≫ atTime 0 b y) :
    ∃ z : T ⟶ Box H y, U.ι ≫ z = u ∧ z ≫ atTime 0 a y = v ∧
      z ≫ res r e (frozen Δ[1] y) = w := by
  let S := Subcomplex.range r
  let i : L ⟶ (S : SSet) := Subcomplex.toRange r
  have : IsIso i := by unfold i; infer_instance
  have eq : i ≫ S.ι = r := rfl
  let W := (inv i ▷ T) ≫ sheet w
  have WI : (i ▷ T) ≫ W = sheet w := by
    unfold W
    rw [← Category.assoc,← comp_whiskerRight,IsIso.hom_inv_id,id_whiskerRight,Category.id_comp]
  have agree : (S.ι ▷ (U : SSet)) ≫ sheet u = ((S : SSet) ◁ U.ι) ≫ W := by
    apply (cancel_epi (i ▷ (U : SSet))).mp
    rw [← Category.assoc,← comp_whiskerRight,eq,← sheetRes u r e,uw,sheetParam,← WI]
    rfl
  let Q := Subcomplex.unionProd.isPushout S U
  let Z := Q.desc _ _ agree
  have l : Subcomplex.unionProd.ι₁ S U ≫ Z = sheet u := Q.inl_desc _ _ _
  have m : Subcomplex.unionProd.ι₂ S U ≫ Z = W := Q.inr_desc _ _ _
  have onS (d : Arr (Arr E) ⟶ Arr E) (f : K ⊗ T ⟶ Arr E)
      (hl : sheet u ≫ d = (K ◁ U.ι) ≫ f)
      (hr : sheet w ≫ d = (r ▷ T) ≫ f) :
      Z ≫ d = (S.unionProd U).ι ≫ f := by
    apply Q.hom_ext
    · rw [← Category.assoc,l,hl,Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [← Category.assoc,m,Subcomplex.unionProd.ι₂_ι_assoc]
      apply (cancel_epi (i ▷ T)).mp
      rw [← Category.assoc,WI,hr,← Category.assoc (i ▷ T),← comp_whiskerRight,eq]
  have z₀ : Z ≫ src (Arr E) = (S.unionProd U).ι ≫ rawNat v :=
    onS _ _ (by rw [← rawParam,← uv,atTimeEq])
      (by rw [← rawRes v r (show r ≫ fixed K x = fixed L x from comp_const _ _),vw,atTimeEq])
  have z₁ : Z ≫ act (src E) = (S.unionProd U).ι ≫ fst K T ≫ H :=
    onS _ _ (by rw [(sides u).1]; rfl)
      (by rw [(sides w).1,← e]; rfl)
  have z₂ : Z ≫ act (tgt E) = (S.unionProd U).ι ≫ SSet.const (frozen Δ[1] y) :=
    onS _ _ (by rw [(sides u).2,comp_const]) (by rw [(sides w).2,comp_const])
  obtain ⟨d,ds,dl,dr,de⟩ := liftStart (rawNat v) (fst K T ≫ H)
    (SSet.const (frozen Δ[1] y))
    (by rw [(rawEnds v).1,Category.assoc,a])
    (by rw [(rawEnds v).2,const_comp,frozenEnd])
    _ Z z₀ z₁ z₂ (by
      intro n t ht
      have hn : t.1 ∉ S.obj _ := fun h => ht ((Subcomplex.mem_unionProd_iff S U t).mpr (.inr h))
      dsimp only
      constructor
      · rw [stillVertex,(rawEnds v).1,fixed,comp_const,constVertex]
        exact anchor _ _ hn
      · rw [stillVertex,(rawEnds v).2,constVertex,constVertex])
  obtain ⟨z,hz⟩ := packBox d dl dr
  refine ⟨z,sheetExt ?_,natExt ?_,sheetExt ?_⟩
  · rw [sheetParam,hz,← Subcomplex.unionProd.ι₁_ι S U,Category.assoc,de,l]
  · rw [atTimeEq,hz]; exact ds
  · rw [sheetRes,hz,← eq,comp_whiskerRight,Category.assoc,
      ← Subcomplex.unionProd.ι₂_ι S U,Category.assoc,de,m,WI]

lemma resSquare {K' L' : SSet.{u}} {k : K' ⟶ E} {l : L' ⟶ E}
    {a : L ⟶ K} {b : L' ⟶ K'} {r : K' ⟶ K} {s : L' ⟶ L}
    (e : r ≫ h = k) (f : s ≫ h' = l) (i : a ≫ h = h') (j : b ≫ k = l)
    (w : b ≫ r = s ≫ a) (y : Vertex E) :
    res r e y ≫ res b j y = res a i y ≫ res s f y := by
  apply natExt
  rw [rawRes,rawRes,← Category.id_comp (res r e _),← Category.id_comp (res a i _),
    rawRes,rawRes,← Category.assoc,← Category.assoc,← comp_whiskerRight,← comp_whiskerRight,w]

open CategoryTheory.Limits
lemma pass {A B A' B' : SSet.{u}} [A.KanComplex] [B.KanComplex]
    [A'.KanComplex] [B'.KanComplex] {r : A ⟶ A'} {s : B ⟶ B'}
    {f : A ⟶ B} {g : A' ⟶ B'} (w : f ≫ s = r ≫ g)
    (tr : Kan.Trivial r) (ts : Kan.Trivial s) :
    WeakEquivalence f ↔ WeakEquivalence g := by
  constructor
  · intro hf
    have : HasLiftingProperty (initial.to A') r := tr _ (MorphismProperty.monomorphisms.infer_property _)
    let q : CommSq (initial.to A) (initial.to A') r (𝟙 _) := ⟨by simp⟩
    have h := (sectionIso r tr q.lift q.fac_right).comp (((weakIso _).mp hf).comp (trivialIso _ ts))
    rw [w,← Category.assoc,q.fac_right,Category.id_comp] at h
    exact (weakIso _).mpr h
  · intro hg
    apply cancelWeak ((weakIso _).mpr (trivialIso _ ts))
    rw [w]
    exact (weakIso _).mpr ((trivialIso _ tr).comp ((weakIso _).mp hg))

structure Region (x : Vertex E) where
  space : SSet.{u}
  rim : SSet.{u}
  inc : rim ⟶ space
  mono : Mono inc
  path : space ⟶ Arr E
  side : rim ⟶ Arr E
  full : space ⟶ E
  bd : rim ⟶ E
  face : inc ≫ path = side
  start : path ≫ src E = fixed space x
  initial : side ≫ src E = fixed rim x
  finish : path ≫ tgt E = full
  final : side ≫ tgt E = bd
  anchor : Anchored inc path x

namespace Region
attribute [local instance] mono
variable (R : Region x) (y : Vertex E)

abbrev constantRes := res R.inc (show R.inc ≫ fixed R.space x = fixed R.rim x from comp_const _ _) y
abbrev tip := atTime 0 R.initial y
abbrev Corner := fiberProduct (R.constantRes y) (R.tip y)
abbrev lft := first (R.constantRes y) (R.tip y)
abbrev rgt := second (R.constantRes y) (R.tip y)

def startMap : Box R.path y ⟶ R.Corner y :=
  pairOver (atTime 0 R.start y) (res R.inc R.face (frozen Δ[1] y))
    (timeNat R.inc R.face _ 0 R.start R.initial y).symm

lemma startTrivial [E.Quasicategory] : Kan.Trivial (R.startMap y) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  obtain ⟨z,t,l,r⟩ := extendStart R.inc R.face R.start R.initial R.anchor (∂Δ[n]) a
    (b ≫ R.lft y) (b ≫ R.rgt y) (congrArg (· ≫ R.lft y) sq.w)
    (congrArg (· ≫ R.rgt y) sq.w) (by
      rw [Category.assoc,Category.assoc]; exact congrArg (b ≫ ·) (fiberProductSquare _ _).w)
  exact ⟨⟨z,t,over_ext l r⟩⟩

local instance constantFib [E.Quasicategory] : Fibration (R.constantRes y) := fixedFib _ _ _

local instance cornerKan [E.Quasicategory] : (R.Corner y).KanComplex := by
  have : Fibration (R.rgt y) := (modelCategoryQuillen.fibration_iff _).mpr
    (MorphismProperty.of_isPullback (fiberProductSquare (R.constantRes y) (R.tip y))
      ((modelCategoryQuillen.fibration_iff _).mp (R.constantFib y)))
  exact HomotopicalAlgebra.isFibrant_of_fibration (R.rgt y)

structure Map (S R : Region x) where
  total : S.space ⟶ R.space
  boundary : S.rim ⟶ R.rim
  comm : S.inc ≫ total = boundary ≫ R.inc
  over : total ≫ R.path = S.path
  side : boundary ≫ R.side = S.side

namespace Map
variable {R S : Region x} (m : Map S R)
lemma last : m.total ≫ R.full = S.full := by
  rw [← R.finish,← Category.assoc,m.over,S.finish]

lemma lastSide : m.boundary ≫ R.bd = S.bd := by
  rw [← R.final,← Category.assoc,m.side,S.final]

abbrev fullConst := res m.total
  (show m.total ≫ fixed R.space x = fixed S.space x from comp_const _ _) y
abbrev rimConst := res m.boundary
  (show m.boundary ≫ fixed R.rim x = fixed S.rim x from comp_const _ _) y
abbrev along := res m.total m.over (frozen Δ[1] y)
abbrev alongRim := res m.boundary m.side (frozen Δ[1] y)

lemma fixedSquare : m.fullConst y ≫ S.constantRes y = R.constantRes y ≫ m.rimConst y :=
  resSquare _ _ _ _ m.comm y

lemma tipSquare : m.alongRim y ≫ S.tip y = R.tip y ≫ m.rimConst y :=
  timeNat _ _ _ _ _ _ _

def corners : R.Corner y ⟶ S.Corner y :=
  pairOver (R.lft y ≫ m.fullConst y) (R.rgt y ≫ m.alongRim y) (by
    rw [Category.assoc,m.fixedSquare,Category.assoc (R.rgt y),m.tipSquare,
      ← Category.assoc,← Category.assoc (R.rgt y)]
    exact congrArg (· ≫ m.rimConst y) (fiberProductSquare _ _).w)

lemma startSquare : m.along y ≫ S.startMap y = R.startMap y ≫ m.corners y := by
  apply over_ext
  · exact timeNat m.total m.over (show m.total ≫ fixed R.space x = fixed S.space x from comp_const _ _)
      0 R.start S.start y
  · exact resSquare m.over m.side R.face S.face m.comm (frozen Δ[1] y)

open Interchange.Expected
/-- At time zero the cylinder maps trivially to the pullback of constant transformations and rim cylinders. At time one it maps trivially to the desired transformation space. -/
theorem compare [E.Quasicategory] (sideTest : RestrictionTest m.boundary R.bd)
    (spaceFixed : RestrictionTest m.total (fixed R.space x))
    (rimFixed : RestrictionTest m.boundary (fixed R.rim x)) :
    RestrictionTest m.total R.full := by
  intro z
  apply (resWeak _ m.last z).mp
  apply (pass (timeNat m.total m.over m.last 1 R.finish S.finish z)
    (finishTrivial _ _) (finishTrivial _ _)).mp
  apply (pass (m.startSquare z) (R.startTrivial z) (S.startTrivial z)).mpr
  have hh : WeakEquivalence (m.alongRim z) :=
    (pass (timeNat m.boundary m.side m.lastSide 1 R.final S.final z)
      (finishTrivial _ _) (finishTrivial _ _)).mpr ((resWeak _ m.lastSide z).mpr (sideTest z))
  have hf : WeakEquivalence (m.fullConst z) := (resWeak _ _ z).mpr (spaceFixed z)
  have hg : WeakEquivalence (m.rimConst z) := (resWeak _ _ z).mpr (rimFixed z)
  exact Paths.pullWeak
    (show m.corners z ≫ S.lft z = R.lft z ≫ m.fullConst z from rfl)
    (show m.corners z ≫ S.rgt z = R.rgt z ≫ m.alongRim z from rfl)
    (m.tipSquare z) (m.fixedSquare z) (fiberProductSquare _ _) (fiberProductSquare _ _) hf hg hh

end Map
end Region

section Simplex
variable {A X Y : SSet.{u}} {n : ℕ}

abbrev originOf (n : ℕ) : Vertex (Δ[n] : SSet.{u}) := stdSimplex.obj₀Equiv.symm 0

def contraction (n : ℕ) : Δ[n] ⟶ Arr (Δ[n] : SSet.{u}) :=
  curry ((β_ _ _).hom ≫ MotKan.shrink n)

lemma contractionStart (n : ℕ) :
    contraction.{u} n ≫ src _ = SSet.const (originOf n) := by
  rw [contraction,src,← end_uncurry,uncurry_curry]
  ext m y; apply stdSimplex.ext; intro k; rfl

lemma contractionEnd (n : ℕ) : contraction.{u} n ≫ tgt _ = 𝟙 _ := by
  rw [contraction,tgt,← end_uncurry,uncurry_curry]
  ext m y; apply stdSimplex.ext; intro k; rfl

lemma contractionFixed (n : ℕ) :
    (contraction.{u} n).app _ (originOf n) = frozen Δ[1] (originOf n) := by
  have h : SSet.const (X := pt) (originOf n) ≫ contraction.{u} n =
      SSet.const (frozen Δ[1] (originOf n)) := by
    apply uncurry_injective
    rw [frozenEq,contraction,uncurry_natural_left,uncurry_curry]
    ext m y; apply stdSimplex.ext; intro k
    change (if stdSimplex.asOrderHom y.1 k = 0 then (0 : Fin (n+1)) else 0) = 0
    split <;> rfl
  rw [const_comp] at h
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  rwa [constVertex,constVertex] at k

variable (p : X ⟶ A) (b : Δ[n] ⟶ A) (f : A ⟶ E)

def rimMap : fiberProduct (∂Δ[n].ι ≫ b) p ⟶ fiberProduct b p :=
  pairOver (first _ p ≫ ∂Δ[n].ι) (second _ p)
    (by rw [Category.assoc,(fiberProductSquare _ _).w])

lemma rimMono : Mono (rimMap p b) := by
  constructor
  intro T l r e
  apply over_ext
  · apply (cancel_mono ∂Δ[n].ι).mp
    exact congrArg (· ≫ first b p) e
  · exact congrArg (· ≫ second b p) e

def track : fiberProduct b p ⟶ Arr E :=
  first b p ≫ contraction n ≫ act (b ≫ f)

lemma trackStart : track p b f ≫ src E =
    fixed _ ((b ≫ f).app _ (originOf n)) := by
  rw [track,Category.assoc,src,ev,← src,contractionStart,const_comp,comp_const]

lemma trackEnd : track p b f ≫ tgt E = first b p ≫ b ≫ f := by
  rw [track,Category.assoc,tgt,ev,← tgt,contractionEnd,Category.id_comp]

/-- Outside the pulled-back boundary the simplex maps onto every vertex, so its first vertex maps to zero. This also covers dimension zero. -/
lemma trackAnchor : Anchored (rimMap p b) (track p b f) ((b ≫ f).app _ (originOf n)) := by
  intro k t ht
  have miss : t.val.1 ∉ (∂Δ[n]).obj _ := by
    intro h
    exact ht ⟨⟨(⟨t.val.1,h⟩,t.val.2),t.property⟩,rfl⟩
  have h : (first b p).app _ (Relative.FirstPoint t) = originOf n := by
    apply stdSimplex.obj₀Equiv.injective
    exact (Relative.firstZero t.val.1 miss).trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply _).symm
  rw [track,NatTrans.comp_app,ConcreteCategory.comp_apply,h,NatTrans.comp_app,
    ConcreteCategory.comp_apply,contractionFixed,frozenAct]

def simplexRegion : Region ((b ≫ f).app _ (originOf n)) where
  space := fiberProduct b p
  rim := fiberProduct (∂Δ[n].ι ≫ b) p
  inc := rimMap p b
  mono := rimMono p b
  path := track p b f
  side := rimMap p b ≫ track p b f
  full := first b p ≫ b ≫ f
  bd := first (∂Δ[n].ι ≫ b) p ≫ (∂Δ[n].ι ≫ b) ≫ f
  face := rfl
  start := trackStart p b f
  initial := by rw [Category.assoc,trackStart,fixed,comp_const]
  finish := trackEnd p b f
  final := by rw [Category.assoc,trackEnd]; rfl
  anchor := trackAnchor p b f

def simplexMap (q : Y ⟶ A) (r : X ⟶ Y) (hr : r ≫ q = p) :
    Region.Map (simplexRegion p b f) (simplexRegion q b f) where
  total := DescentSpec.changeBase p q r hr b
  boundary := DescentSpec.changeBase p q r hr (∂Δ[n].ι ≫ b)
  comm := rfl
  over := rfl
  side := rfl

end Simplex
end Restriction.Transformations.Cylinder

open Restriction.Transformations.Cylinder in
theorem Restriction.Transformations.relativeStep_conditional :
    RelativeStepSpec.relativeStep.{u} := by
  intro A X Y E _ p q r hr f n b d side fixedFull fixedRim
  exact (simplexMap p b f q r hr).compare side (fixedFull _) (fixedRim _)

end GeoVolumeTwo.MotYonedaFree

universe v8_closure_6a54410fe5482ecd_u0
theorem _root_.«GeoVolumeTwo».«MotYonedaFree».«Restriction».«Transformations».«relativeStep» : _root_.«GeoVolumeTwo».«MotYonedaFree».«RelativeStepSpec».«relativeStep».{v8_closure_6a54410fe5482ecd_u0} :=
  @_root_.«GeoVolumeTwo».«MotYonedaFree».«Restriction».«Transformations».«relativeStep_conditional».{v8_closure_6a54410fe5482ecd_u0}
