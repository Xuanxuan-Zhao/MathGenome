import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaClassifier
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaClassifierLocal

/-!
# Relative lifting for the pointed Yoneda classifier

* Transport extends a partial lift backwards over a homotopy whose prescribed
  arrows at the final vertices of missing simplices are stationary.
* Source and Cylinder fill the prism over the transported points of the
  source. The middle tetrahedron uses initiality of the universal cocone
  to correct one face while retaining the specified parameter restriction.
* Data translates the classifier families into maps on the elements.
* Stage contracts the elements towards the target over the maximum map
  on the interval. On the source it uses the prism, and over the target
  and the parameter subcomplex it uses the given triangles.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotYoneda.Pointed.Classifier
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open MotMappingPointwise.Border Square
variable {C D T U E : SSet.{u}}

example : Expected.projectLocal.{u} ↔
    ∀ (p : Vertex Spaces.{u}), Diagram.objectSpace p = 𝟙_ SSet →
      ∀ x y : Vertex (decorated p : SSet), Local (project p) x y := Iff.rfl

namespace Transport

abbrev post (p : C ⟶ D) := (ihom Δ[2]).map p

lemma postFace (a : T ⟶ Tri C) (p : C ⟶ D) (i : Fin 3) :
    (a ≫ post p) ≫ edgeRestriction D i = (a ≫ edgeRestriction C i) ≫ act p := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,post,uncurry_natural_right,act,uncurry_natural_right,
    edgeRestriction,uncurry_pre_app,Category.assoc]

lemma triPost (a : T ⟶ Arr (Arr C)) (p : C ⟶ D) (i : Fin 2) :
    tri (a ≫ act (act p)) i = tri a i ≫ post p := by
  apply uncurry_injective
  rw [tri,uncurry_curry,post,uncurry_natural_right,tri,uncurry_curry,Square.raw,Square.raw,
    act,act,uncurry_natural_right,uncurry_natural_right,Category.assoc,Category.assoc]

/-- Relative horn lifting with both a parameter restriction and a base triangle. -/
lemma triangleLift [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (j : U ⟶ T) [Mono j] (a b : T ⟶ Arr C) (v : U ⟶ Tri C) (d : T ⟶ Tri D)
    (k : Fin 3) (hk : k = 2 ∨ k = 1 ∧ Good ((Pointwise.flip T C 1).symm a))
    (h : (Mapping T C).δ 0 ((Pointwise.flip T C 1).symm b) =
      (Mapping T C).δ (if k = 2 then 1 else 0) ((Pointwise.flip T C 1).symm a))
    (s : v ≫ edgeRestriction C 0 = j ≫ a) (t : v ≫ edgeRestriction C k = j ≫ b)
    (l : d ≫ edgeRestriction D 0 = a ≫ act p) (r : d ≫ edgeRestriction D k = b ≫ act p)
    (w : v ≫ post p = j ≫ d) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 0 = a ∧ z ≫ edgeRestriction C k = b ∧
      j ≫ z = v ∧ z ≫ post p = d := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let π : Mapping T C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping U C := q.fst
  let g : q.pt ⟶ Mapping T D := q.snd
  have : InnerFibration π := innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner j p q
  have pf : π ≫ f = (pre j).app C := q.π_fst
  have pg : π ≫ g = (ihom T).map p := q.π_snd
  let V := (Pointwise.flip U C 2).symm v
  let B := (Pointwise.flip T D 2).symm d
  have e : ((ihom U).map p).app _ V = ((pre j).app D).app _ B := by
    unfold V B
    rw [← flip_map,pre_flip,w]
  let y := q.isPullback.lift (SSet.yonedaEquiv.symm V) (SSet.yonedaEquiv.symm B)
    (by change SSet.yonedaEquiv.symm V ≫ (ihom U).map p = SSet.yonedaEquiv.symm B ≫ (pre j).app D
        rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp]; exact congrArg SSet.yonedaEquiv.symm e)
  let Y := SSet.yonedaEquiv y
  have fy : f.app _ Y = V := by
    rw [← SSet.yonedaEquiv_comp,show y ≫ f = SSet.yonedaEquiv.symm V from q.isPullback.lift_fst _ _ _,Equiv.apply_symm_apply]
  have gy : g.app _ Y = B := by
    rw [← SSet.yonedaEquiv_comp,show y ≫ g = SSet.yonedaEquiv.symm B from q.isPullback.lift_snd _ _ _,Equiv.apply_symm_apply]
  have side (i : Fin 3) (c : T ⟶ Arr C) (u : v ≫ edgeRestriction C i = j ≫ c)
      (m : d ≫ edgeRestriction D i = c ≫ act p) :
      q.pt.δ i Y = π.app _ ((Pointwise.flip T C 1).symm c) := by
    apply SSet.yonedaEquiv.symm.injective
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,δ_naturality_apply,fy,
        ← ConcreteCategory.comp_apply,← NatTrans.comp_app,pf,pre_flip]
      unfold V
      rw [face_flip,u]
    · change _ ≫ g = _ ≫ g
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,δ_naturality_apply,gy,
        ← ConcreteCategory.comp_apply,← NatTrans.comp_app,pg,← flip_map]
      unfold B
      rw [face_flip,m]
  have aux : ∃ z : (Mapping T C) _⦋2⦌, (Mapping T C).δ 0 z = (Pointwise.flip T C 1).symm a ∧
      (Mapping T C).δ k z = (Pointwise.flip T C 1).symm b ∧ π.app _ z = Y := by
    rcases hk with rfl | ⟨rfl,ha⟩
    · exact lift21 π Y _ _ h.symm (side 0 a s l).symm (side 2 b t r).symm
    · exact relativeRight π _ _ ha h Y (side 0 a s l) (side 1 b t r)
  obtain ⟨z,u,m,n⟩ := aux
  refine ⟨Pointwise.flip T C 2 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip T C 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,u]
  · apply (Pointwise.flip T C 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,m]
  · rw [← flip_pre,← pf,NatTrans.comp_app,ConcreteCategory.comp_apply,n,fy]
    exact Equiv.apply_symm_apply _ _
  · apply (Pointwise.flip T D 2).symm.injective
    rw [post,flip_map,Equiv.symm_apply_apply,← pg,NatTrans.comp_app,ConcreteCategory.comp_apply,n,gy]

lemma squareLift [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (j : U ⟶ T) [Mono j] (x y : T ⟶ Arr C) (r : T ⟶ Arr C)
    (a : U ⟶ Arr (Arr C)) (b : T ⟶ Arr (Arr D))
    (s : a ≫ src _ = j ≫ x) (t : a ≫ tgt _ = j ≫ y)
    (u : b ≫ src _ = x ≫ act p) (v : b ≫ tgt _ = y ≫ act p)
    (h : a ≫ act (tgt C) = j ≫ r) (l : b ≫ act (tgt D) = r ≫ act p)
    (w : a ≫ act (act p) = j ≫ b)
    (rs : r ≫ src _ = x ≫ tgt _) (rt : r ≫ tgt _ = y ≫ tgt _)
    (hy : Good ((Pointwise.flip T C 1).symm y)) :
    ∃ z : T ⟶ Arr (Arr C), z ≫ src _ = x ∧ z ≫ tgt _ = y ∧
      z ≫ act (tgt C) = r ∧ j ≫ z = a ∧ z ≫ act (act p) = b := by
  obtain ⟨m,m₀,m₂,jm,pm⟩ := triangleLift p j r x (tri a 0) (tri b 0) 2 (.inl rfl)
    ((endpoint_iff x r 0 1).mpr rs.symm) ((right a).trans h) ((bottom a).trans s)
    ((right b).trans l) ((bottom b).trans u) (by rw [← triPost,w,triPre])
  obtain ⟨n,n₀,n₁,jn,pn⟩ := triangleLift p j y (m ≫ edgeRestriction _ 1)
    (tri a 1) (tri b 1) 1 (.inr ⟨rfl,hy⟩)
    ((endpoint_iff _ y 0 0).mpr (by change _ ≫ tgt _ = _ ≫ tgt _; rw [(faceEnds m).2.1,m₀,rt]))
    ((top a).trans t) (by rw [← Category.assoc,jm,seam]) ((top b).trans v)
    (by rw [← seam b,← pm,postFace]) (by rw [← triPost,w,triPre])
  obtain ⟨z,e,f⟩ := Square.glue m n n₁.symm
  refine ⟨z,by rw [← bottom,e,m₂],by rw [← top,f,n₀],by rw [← right,e,m₀],?_,?_⟩
  · apply Square.ext <;> rw [triPre]
    · rw [e,jm]
    · rw [f,jn]
  · apply Square.ext <;> rw [triPost]
    · rw [e,pm]
    · rw [f,pn]

abbrev one : 𝟙_ SSet.{u} ⟶ Δ[1] := atVertex 1 1

instance : Mono one.{u} := mono_of_mono_fac (show one.{u} ≫ toUnit _ = 𝟙 _ from
  SemiCartesianMonoidalCategory.toUnit_unique _ _)

lemma onePre (C : SSet.{u}) :
    (pre one).app C = tgt C ≫ diagonal (𝟙_ SSet) C := by
  apply uncurry_injective
  rw [← Category.id_comp ((pre one).app C),uncurry_pre_app,diagonal,uncurry_natural_left,uncurry_curry]
  rfl

def unitEval (C : SSet.{u}) : Mapping (𝟙_ SSet) C ⟶ C :=
  (λ_ _).inv ≫ uncurry (𝟙 _)

lemma unitEvalEq (a : T ⟶ Mapping (𝟙_ SSet) C) :
    a ≫ unitEval C = (λ_ _).inv ≫ uncurry a := by
  have e := uncurry_natural_left a (𝟙 (Mapping (𝟙_ SSet) C))
  rw [Category.comp_id] at e
  rw [e]
  rfl

lemma diagEval (C : SSet.{u}) : diagonal (𝟙_ SSet) C ≫ unitEval C = 𝟙 _ := by
  rw [unitEvalEq,diagonal,uncurry_curry]
  rfl

lemma evalDiag (C : SSet.{u}) : unitEval C ≫ diagonal (𝟙_ SSet) C = 𝟙 _ := by
  apply uncurry_injective
  rw [diagonal,uncurry_natural_left,uncurry_curry]
  rfl

lemma localAt [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (q : Rel one p) (x : Vertex (Arr C)) (y : Vertex C) :
    Local q.π x (frozen Δ[1] y) := by
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping (𝟙_ SSet) C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  let t := f ≫ unitEval C
  have pf : π ≫ f = (pre one).app C := q.π_fst
  have pg : π ≫ g = act p := q.π_snd
  have pt : π ≫ t = tgt C := by unfold t; rw [← Category.assoc,pf,onePre,Category.assoc,diagEval,Category.comp_id]
  have tf : t ≫ diagonal (𝟙_ SSet) C = f := by unfold t; rw [Category.assoc,evalDiag,Category.comp_id]
  have comm : g ≫ tgt D = t ≫ p := by
    have e : f ≫ (ihom (𝟙_ SSet)).map p = g ≫ (pre one).app D := q.isPullback.w
    rw [← tf,Category.assoc,← MotMappingPointwise.diagNat,onePre,← Category.assoc,← Category.assoc] at e
    have := mono_of_mono_fac (diagEval D)
    exact (cancel_mono _).mp e.symm
  change Local π x _
  intro T U a b s h l r w
  let X := SSet.const (X := T) x
  let Y := SSet.const (X := T) (frozen Δ[1] y)
  have hy : Good ((Pointwise.flip T C 1).symm Y) := by
    have e : Y = still (SSet.const y) := by
      apply uncurry_injective
      rw [still,uncurry_curry,SSet.comp_const]
      exact frozenEq _ _ _
    rw [e,← Category.id_comp (SSet.const (X := T) y),← stillPost]
    exact fixedGood _ _
  obtain ⟨z,u,v,k,m,n⟩ := squareLift p U.ι X Y (b ≫ act t) a (b ≫ act g)
    (by unfold X; rw [SSet.comp_const,s]) (by unfold Y; rw [SSet.comp_const,h])
    (by rw [src,ev,l,← SSet.const_comp,Category.assoc,pg])
    (by rw [tgt,ev,r,← SSet.const_comp,Category.assoc,pg])
    (by rw [← Category.assoc,← w,actComp,pt])
    (by rw [actComp,comm,actComp]) (by rw [← Category.assoc,← w,actComp,pg])
    (by rw [src,ev,l,← SSet.const_comp,Category.assoc,pt])
    (by rw [tgt,ev,r,← SSet.const_comp,Category.assoc,pt]) hy
  refine ⟨z,u,v,m,?_⟩
  apply uncurry_injective
  apply q.hom_ext
  · change uncurry _ ≫ f = uncurry b ≫ f
    have eq : uncurry (z ≫ act π) ≫ t = uncurry b ≫ t := by
      rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (show (z ≫ act π) ≫ act t = b ≫ act t by rw [actComp,pt,k])
    rw [← tf,← Category.assoc,eq,Category.assoc]
  · change uncurry _ ≫ g = uncurry b ≫ g
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (show (z ≫ act π) ≫ act g = b ≫ act g by rw [actComp,pg,n])

/-- Extend a lift backwards along a homotopy. Each missing simplex must end at
a vertex where the prescribed arrow is stationary. -/
lemma extend [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (S : E.Subcomplex) (a : (S : SSet) ⟶ Arr C) (b : E ⟶ Arr D) (c : E ⟶ C)
    (w : a ≫ act p = S.ι ≫ b) (t : a ≫ tgt C = S.ι ≫ c)
    (l : b ≫ tgt D = c ≫ p)
    (all : ∀ x : Vertex E, x ∈ S.obj _)
    (last : ∀ (n : ℕ) (x : E _⦋n+1⦌), x ∉ S.obj _ →
      let y := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))
      a.app _ ⟨y,all y⟩ = frozen Δ[1] (c.app _ y)) :
    ∃ z : E ⟶ Arr C, z ≫ act p = b ∧ S.ι ≫ z = a ∧ z ≫ tgt C = c := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom one p
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping (𝟙_ SSet) C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  have : InnerFibration π := innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner _ p q
  have pf : π ≫ f = (pre one).app C := q.π_fst
  have pg : π ≫ g = act p := q.π_snd
  have e : (c ≫ diagonal (𝟙_ SSet) C) ≫ (ihom (𝟙_ SSet)).map p = b ≫ (pre one).app D := by
    rw [Category.assoc,← MotMappingPointwise.diagNat,onePre,← Category.assoc b,l,Category.assoc]
  let d := q.isPullback.lift _ _ e
  have df : d ≫ f = c ≫ diagonal (𝟙_ SSet) C := q.isPullback.lift_fst _ _ _
  have dg : d ≫ g = b := q.isPullback.lift_snd _ _ _
  have h : a ≫ π = S.ι ≫ d := by
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [Category.assoc,pf,onePre,← Category.assoc,t,Category.assoc,Category.assoc,df]
    · change _ ≫ g = _ ≫ g
      rw [Category.assoc,pg,w,Category.assoc,dg]
  let v (x : Vertex E) := a.app _ ⟨x,all x⟩
  obtain ⟨r,u,m,_⟩ := relativeLift π d S a h v
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app h _) ⟨x,all x⟩)
    (fun _ => rfl) (by
      intro n x hx
      unfold v
      rw [last n x hx]
      exact localAt p q _ _)
  have k : r ≫ act p = b := by rw [← pg,← Category.assoc,u,dg]
  refine ⟨r,k,m,?_⟩
  have := mono_of_mono_fac (diagEval C)
  apply (cancel_mono (diagonal (𝟙_ SSet) C)).mp
  rw [Category.assoc,← onePre,← pf,← Category.assoc,u,df]

end Transport

namespace Source
variable {A : SSet.{u}} {y : Vertex C} {g : A ⟶ C}
  {c : Vertex (paths (SSet.const y) g)} {x : Vertex A}

def Factor (z : T ⟶ fiberAt (SSet.const y) g x)
    (a : T ⟶ mappingSpace (foot c) x) (v : T ⟶ Tri C) : Prop :=
  v ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
  v ≫ edgeRestriction C 0 = (a ≫ forgetEndpoints _ _) ≫ act g ∧
  v ≫ edgeRestriction C 1 = z ≫ inc (SSet.const y) g x

lemma Factor.pre {z : T ⟶ fiberAt (SSet.const y) g x}
    {a : T ⟶ mappingSpace (foot c) x} {v : T ⟶ Tri C}
    (h : Factor (c := c) z a v) (j : U ⟶ T) :
    Factor (c := c) (j ≫ z) (j ≫ a) (j ≫ v) := by
  unfold Factor
  rw [Category.assoc,h.1,SSet.comp_const,Category.assoc,h.2.1,Category.assoc j v,h.2.2]
  simp only [Category.assoc,and_self]

open MotKan
lemma paste (S : T.Subcomplex) (a b : T ⟶ C) (h : S.ι ≫ a = S.ι ≫ b) :
    ∃ v : ((∂Δ[1]).unionProd S : SSet) ⟶ C,
      Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ v = snd _ _ ≫ S.ι ≫ a ∧
      Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ v = (β_ _ _).hom ≫ both a b := by
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  have e : (∂Δ[1].ι ▷ (S : SSet)) ≫ snd _ _ ≫ S.ι ≫ a =
      (bd ◁ S.ι) ≫ (β_ _ _).hom ≫ both a b := by
    apply (cancel_epi (β_ (S : SSet) bd).hom).mp
    apply both_ext
    · rfl
    · exact h
  exact ⟨q.desc _ _ e,q.inl_desc _ _ _,q.inr_desc _ _ _⟩

lemma pastedExt (S : T.Subcomplex) {a b : ((∂Δ[1]).unionProd S : SSet) ⟶ C}
    (l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ a = Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ b)
    (r : ∀ i, (ins T i ≫ (β_ _ _).hom ≫ Subcomplex.unionProd.ι₂ ∂Δ[1] S) ≫ a =
      (ins T i ≫ (β_ _ _).hom ≫ Subcomplex.unionProd.ι₂ ∂Δ[1] S) ≫ b) : a = b :=
  (Subcomplex.unionProd.isPushout ∂Δ[1] S).hom_ext l
    ((cancel_epi (β_ T bd).hom).mp (both_ext (r 0) (r 1)))

/-- Two factorizations that agree on S admit a homotopy through
factorizations constant on S, keeping the entire diagonal fixed. -/
lemma connect [A.Quasicategory] [C.Quasicategory] (hc : MotMappingPointwise.Universal 0 c)
    (S : T.Subcomplex) {z : T ⟶ fiberAt (SSet.const y) g x}
    {a b : T ⟶ mappingSpace (foot c) x} {v w : T ⟶ Tri C}
    (ha : Factor (c := c) z a v) (hb : Factor (c := c) z b w)
    (e : S.ι ≫ a = S.ι ≫ b) (f : S.ι ≫ v = S.ι ≫ w) :
    ∃ (d : Δ[1] ⊗ T ⟶ mappingSpace (foot c) x) (m : Δ[1] ⊗ T ⟶ Tri C),
      Factor (c := c) (snd _ _ ≫ z) d m ∧
      MappingCore.atEnd 0 T ≫ d = a ∧ MappingCore.atEnd 1 T ≫ d = b ∧
      MappingCore.atEnd 0 T ≫ m = v ∧ MappingCore.atEnd 1 T ≫ m = w ∧
      (Δ[1] ◁ S.ι) ≫ d = snd _ _ ≫ S.ι ≫ a ∧
      (Δ[1] ◁ S.ι) ≫ m = snd _ _ ≫ S.ι ≫ v := by
  let L := (∂Δ[1]).unionProd S
  obtain ⟨d,d₁,d₂⟩ := paste S a b e
  obtain ⟨m,m₁,m₂⟩ := paste S v w f
  let i := Subcomplex.unionProd.ι₁ ∂Δ[1] S
  let j (k : Fin 2) := ins T k ≫ (β_ _ _).hom ≫ Subcomplex.unionProd.ι₂ ∂Δ[1] S
  have d₀ : j 0 ≫ d = a := by unfold j; rw [Category.assoc,Category.assoc,d₂]; rfl
  have d₃ : j 1 ≫ d = b := by unfold j; rw [Category.assoc,Category.assoc,d₂]; rfl
  have m₀ : j 0 ≫ m = v := by unfold j; rw [Category.assoc,Category.assoc,m₂]; rfl
  have m₃ : j 1 ≫ m = w := by unfold j; rw [Category.assoc,Category.assoc,m₂]; rfl
  have h : Factor (c := c) (L.ι ≫ snd _ _ ≫ z) d m := by
    have aux (k : Fin 2) : Factor (c := c) (j k ≫ L.ι ≫ snd _ _ ≫ z) (j k ≫ d) (j k ≫ m) := by
      fin_cases k
      · erw [d₀,m₀]; exact ha
      · erw [d₃,m₃]; exact hb
    have h₁ : Factor (c := c) (i ≫ L.ι ≫ snd _ _ ≫ z) (i ≫ d) (i ≫ m) := by
      unfold i
      rw [d₁,m₁]
      exact ha.pre (snd _ _ ≫ S.ι)
    refine ⟨pastedExt S ?_ ?_,pastedExt S ?_ ?_,pastedExt S ?_ ?_⟩
    · rw [SSet.comp_const,← Category.assoc]; exact h₁.1
    · intro k; rw [SSet.comp_const,← Category.assoc]; exact (aux k).1
    · exact h₁.2.1
    · intro k; exact (aux k).2.1
    · exact h₁.2.2
    · intro k; exact (aux k).2.2
  obtain ⟨r,t,rd,tm,l,n,o⟩ := MotMappingPointwise.triangleCol L.ι y g c hc x d m h.1 h.2.1
    (snd _ _ ≫ z) (by rw [← Category.assoc]; exact h.2.2)
  refine ⟨r,t,⟨l,n,o⟩,?_,?_,?_,?_,?_,?_⟩
  · exact (congrArg (j 0 ≫ ·) rd).trans d₀
  · exact (congrArg (j 1 ≫ ·) rd).trans d₃
  · exact (congrArg (j 0 ≫ ·) tm).trans m₀
  · exact (congrArg (j 1 ≫ ·) tm).trans m₃
  · exact (congrArg (i ≫ ·) rd).trans d₁
  · exact (congrArg (i ≫ ·) tm).trans m₁
end Source

namespace Transport

lemma boundaryDesc {n : ℕ} (F : Fin (n+3) → (Δ[n+1] ⟶ C))
    (h : ∀ (i j : Fin (n+3)) (e : i < j),
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt e)) ≫ F i =
      stdSimplex.δ (i.castPred (Fin.ne_last_of_lt e)) ≫ F j) :
    ∃ a : (∂Δ[n+2] : SSet) ⟶ C, ∀ i, SSet.boundary.ι i ≫ a = F i := by
  apply desc
  intro m i j a b w
  obtain ⟨k,hi,hj⟩ : ∃ k : Fin (n+3), i ≠ k ∧ j ≠ k := by
    by_cases e : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,e⟩
    by_cases d : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,d⟩
    have ne : (0 : Fin (n+3)) ≠ 1 := by simp
    push Not at e d
    by_cases a : i = 0
    · have b := d (a ▸ ne)
      exact ⟨⟨2,by omega⟩,by rw [a,b]; simp [Fin.ext_iff]⟩
    · have b := e a
      have l : i = 1 := by by_contra u; exact ne (b.symm.trans (d u))
      exact ⟨⟨2,by omega⟩,by rw [l,b]; simp [Fin.ext_iff]⟩
  have c : horn.IsCompatible (i := k) (fun l _ => F l) := fun l r _ _ e => h l r e
  obtain ⟨q,hq⟩ := c.exists_desc
  have eq : (horn.ι k i hi).app _ (stdSimplex.objEquiv.symm a) =
      (horn.ι k j hj).app _ (stdSimplex.objEquiv.symm b) := by
    apply Subtype.ext
    exact congrArg stdSimplex.objEquiv.symm w
  rw [← hq i hi,← hq j hj,NatTrans.comp_app,NatTrans.comp_app,ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply,eq]

lemma deform {n : ℕ} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (v : Δ[n+2] ⟶ C) (F : Fin (n+3) → (Δ[n+1] ⟶ Arr C))
    (h : ∀ (i j : Fin (n+3)) (e : i < j),
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt e)) ≫ F i =
      stdSimplex.δ (i.castPred (Fin.ne_last_of_lt e)) ≫ F j)
    (t : ∀ i, F i ≫ tgt C = stdSimplex.δ i ≫ v)
    (w : ∀ i, F i ≫ act p = stdSimplex.δ i ≫ still (v ≫ p))
    (s : F 0 = still (stdSimplex.δ 0 ≫ v) ∨ F 1 = still (stdSimplex.δ 1 ≫ v)) :
    ∃ z : Δ[n+2] ⟶ Arr C, z ≫ act p = still (v ≫ p) ∧
      (∀ i, stdSimplex.δ i ≫ z = F i) ∧ z ≫ tgt C = v := by
  obtain ⟨a,ha⟩ := boundaryDesc F h
  have all (x : Vertex (Δ[n+2] : SSet.{u})) : x ∈ (∂Δ[n+2]).obj _ := by
    rw [boundary_obj_eq_univ 0 (n+2)]; trivial
  obtain ⟨z,l,r,d⟩ := extend p ∂Δ[n+2] a (still (v ≫ p)) v (by
      apply SSet.boundary.hom_ext
      intro i
      rw [← Category.assoc,ha,SSet.boundary.ι_ι_assoc,w]) (by
      apply SSet.boundary.hom_ext
      intro i
      rw [← Category.assoc,ha,SSet.boundary.ι_ι_assoc,t]) (stillEnd _ 1) all (by
        intro m x hx
        have sur : Function.Surjective (stdSimplex.asOrderHom x) := Classical.byContradiction hx
        obtain ⟨k,hk⟩ := sur (Fin.last _)
        have ex : (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _)) =
            stdSimplex.obj₀Equiv.symm (Fin.last _) := by
          apply stdSimplex.ext
          intro j
          have : j = 0 := by omega
          subst j
          exact le_antisymm (Fin.le_last _) (hk ▸ (stdSimplex.asOrderHom x).monotone (Fin.le_last k))
        obtain ⟨i,hi,e⟩ : ∃ i : Fin (n+3), i < Fin.last _ ∧ F i = still (stdSimplex.δ i ≫ v) := by
          rcases s with s | s
          · exact ⟨0,by simp [Fin.lt_def],s⟩
          · exact ⟨1,by simp [Fin.lt_def],s⟩
        obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq_iff.mpr hi.ne'
        let u : Vertex (Δ[n+1] : SSet.{u}) := stdSimplex.obj₀Equiv.symm j
        have e' : (stdSimplex.δ i).app _ u = stdSimplex.obj₀Equiv.symm (Fin.last _) := by
          apply stdSimplex.ext
          intro k
          have : k = 0 := by omega
          subst k
          exact hj
        have g := congrArg (fun f => f.app (op ⦋0⦌) u) ((ha i).trans e)
        dsimp only at g
        rw [stillVertex] at g
        exact (congrArg (a.app _ ·) (Subtype.ext (ex.trans e'.symm))).trans
          (g.trans (congrArg (fun y => frozen Δ[1] (v.app _ y)) (e'.trans ex.symm))))
  refine ⟨z,l,fun i => ?_,d⟩
  rw [← SSet.boundary.ι_ι,Category.assoc,r,ha]
end Transport

namespace Transport
open MotMappingPointwise.Family (turn)
variable {J K : SSet.{u}}

lemma turnTurn (v : T ⟶ Mapping J C) : turn (turn v) = v := by
  rw [turn,turn,uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]

lemma turnInj {a b : T ⟶ Mapping J C} (h : turn a = turn b) : a = b := by
  rw [← turnTurn a,h,turnTurn]

lemma turnPre (v : T ⟶ Mapping J C) (j : U ⟶ T) :
    turn (j ≫ v) = turn v ≫ (pre j).app C := by
  apply uncurry_injective
  rw [turn,uncurry_curry,uncurry_natural_left,uncurry_pre_app,turn,uncurry_curry]
  rfl

lemma turnFace (v : T ⟶ Mapping J C) (j : K ⟶ J) :
    turn (v ≫ (pre j).app C) = j ≫ turn v := by
  apply turnInj
  rw [turnTurn,turnPre,turnTurn]

def path (a : I ⊗ T ⟶ Mapping J C) : J ⟶ Arr (Mapping T C) :=
  curry (curry ((α_ T I J).inv ≫ ((β_ T I).hom ▷ J) ≫ uncurry (turn a)))

lemma pathEnd (a : I ⊗ T ⟶ Mapping J C) (i : Fin 2) :
    path a ≫ evalAt _ 1 i = turn (MappingCore.atEnd i T ≫ a) := by
  rw [← end_uncurry,path,uncurry_curry,turnPre]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,uncurry_pre_app]
  rfl

lemma pathStill (a : T ⟶ Mapping J C) :
    path (snd I T ≫ a) = still (turn a) := by
  apply uncurry_injective
  rw [path,uncurry_curry,still,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,turnPre,uncurry_pre_app,uncurry_natural_left]
  rfl

lemma pathPre (a : I ⊗ T ⟶ Mapping J C) (j : U ⟶ T) :
    path ((I ◁ j) ≫ a) = path a ≫ act ((pre j).app C) := by
  apply uncurry_injective
  rw [path,uncurry_curry,act,uncurry_natural_right,path,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,turnPre,uncurry_pre_app,uncurry_pre_app,uncurry_curry]
  rfl

lemma pathFace (a : I ⊗ T ⟶ Mapping J C) (j : K ⟶ J) :
    path (a ≫ (pre j).app C) = j ≫ path a := by
  apply uncurry_injective
  rw [path,uncurry_curry,uncurry_natural_left,path,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,turnFace,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  rfl

lemma pathInj {a b : I ⊗ T ⟶ Mapping J C} (e : path a = path b) : a = b := by
  apply turnInj
  apply uncurry_injective
  unfold path at e
  exact (cancel_epi _).mp ((cancel_epi _).mp (curry_injective (curry_injective e)))

lemma pathSurj (a : J ⟶ Arr (Mapping T C)) : ∃ b : I ⊗ T ⟶ Mapping J C, path b = a := by
  refine ⟨turn (curry (((β_ I T).hom ▷ J) ≫ (α_ T I J).hom ≫ uncurry (uncurry a))),?_⟩
  rw [path,turnTurn,uncurry_curry]
  change curry (curry (𝟙 _ ≫ uncurry (uncurry a))) = a
  rw [Category.id_comp,curry_uncurry,curry_uncurry]

abbrev face {n : ℕ} (C : SSet.{u}) (i : Fin (n+2)) := (pre (stdSimplex.δ i)).app C

lemma move {n : ℕ} [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (v : T ⟶ Mapping Δ[n+2] C) (F : Fin (n+3) → (I ⊗ T ⟶ Mapping Δ[n+1] C))
    (h : ∀ (i k : Fin (n+3)) (e : i < k),
      F i ≫ face C (k.pred (Fin.ne_zero_of_lt e)) =
      F k ≫ face C (i.castPred (Fin.ne_last_of_lt e)))
    (t : ∀ i, MappingCore.atEnd 1 T ≫ F i = v ≫ face C i)
    (w : ∀ i, (I ◁ j) ≫ F i = snd _ _ ≫ j ≫ v ≫ face C i)
    (s : F 0 = snd _ _ ≫ v ≫ face C 0 ∨ F 1 = snd _ _ ≫ v ≫ face C 1) :
    ∃ z : I ⊗ T ⟶ Mapping Δ[n+2] C, (I ◁ j) ≫ z = snd _ _ ≫ j ≫ v ∧
      (∀ i, z ≫ face C i = F i) ∧ MappingCore.atEnd 1 T ≫ z = v := by
  obtain ⟨m,l,r,d⟩ := deform ((pre j).app C) (turn v) (fun i => path (F i))
    (by intro i k e; rw [← pathFace,← pathFace,h i k e])
    (by intro i; rw [tgt,pathEnd,t,face,turnFace])
    (by intro i; rw [← pathPre,w,pathStill,turnPre,face,turnFace,Category.assoc,stillPre])
    (by
      rcases s with s | s
      · left; rw [s,pathStill,face,turnFace]
      · right; rw [s,pathStill,face,turnFace])
  obtain ⟨z,rfl⟩ := pathSurj m
  refine ⟨z,pathInj ?_,fun i => pathInj ?_,turnInj ?_⟩
  · rw [pathPre,l,pathStill,turnPre]
  · rw [face,pathFace,r]
  · rw [← pathEnd]; exact d

abbrev Tet (C : SSet.{u}) := Mapping Δ[3] C
abbrev side (C : SSet.{u}) (i : Fin 4) := face C i
abbrev push (g : C ⟶ D) := (ihom Δ[3]).map g

lemma pushSide (a : T ⟶ Tet C) (g : C ⟶ D) (i : Fin 4) :
    (a ≫ push g) ≫ side D i = (a ≫ side C i) ≫ post g := by
  apply uncurry_injective
  rw [side,face,uncurry_pre_app,push,uncurry_natural_right,post,uncurry_natural_right,
    side,face,uncurry_pre_app,Category.assoc]

lemma sideFlip (a : T ⟶ Tet C) (i : Fin 4) :
    (Mapping T C).δ i ((Pointwise.flip T C 3).symm a) =
    (Pointwise.flip T C 2).symm (a ≫ side C i) := by
  apply (Pointwise.flip T C 2).injective
  rw [flip_face,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma overlapSide (v : T ⟶ Tet C) (i k : Fin 4) (e : i < k) :
    (v ≫ side C i) ≫ edgeRestriction C (k.pred (Fin.ne_zero_of_lt e)) =
    (v ≫ side C k) ≫ edgeRestriction C (i.castPred (Fin.ne_last_of_lt e)) := by
  apply (Pointwise.flip T C 1).symm.injective
  rw [← face_flip,← face_flip,← sideFlip,← sideFlip]
  have aux (x : (Mapping T C) _⦋3⦌) (l r : Fin 3) (w : l ≤ r) :
      (Mapping T C).δ r ((Mapping T C).δ l.castSucc x) =
        (Mapping T C).δ l ((Mapping T C).δ r.succ x) :=
    (δ_comp_δ_apply w x).symm
  have u := aux ((Pointwise.flip T C 3).symm v) (i.castPred (Fin.ne_last_of_lt e))
    (k.pred (Fin.ne_zero_of_lt e)) (by simp [Fin.le_def,Fin.val_pred]; omega)
  rw [Fin.castSucc_castPred,Fin.succ_pred] at u
  exact u

lemma liftMiddle [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (a b d : T ⟶ Tri C)
    (ab : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (ad : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (bd : b ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 1)
    (u : v ≫ side C 0 = j ≫ a) (m : v ≫ side C 1 = j ≫ b)
    (n : v ≫ side C 3 = j ≫ d) :
    ∃ z : T ⟶ Tet C, z ≫ side C 0 = a ∧ z ≫ side C 1 = b ∧ z ≫ side C 3 = d ∧ j ≫ z = v := by
  obtain ⟨z,l,r,s,t⟩ := lift32 ((pre j).app C) ((Pointwise.flip U C 3).symm v)
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm b)
    ((Pointwise.flip T C 2).symm d) (by rw [face_flip,face_flip,ab])
    (by rw [face_flip,face_flip,ad]) (by rw [face_flip,face_flip,bd])
    (by rw [pre_flip,sideFlip,u]) (by rw [pre_flip,sideFlip,m]) (by rw [pre_flip,sideFlip,n])
  refine ⟨Pointwise.flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,l]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,r]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,s]
  · rw [← flip_pre,t,Equiv.apply_symm_apply]

lemma endFace (a b : T ⟶ Arr C) (i j : Fin 2)
    (h : a ≫ evalAt C 1 i.rev = b ≫ evalAt C 1 j.rev) :
    a ≫ face C i = b ≫ face C j := by
  have e := (endpoint_iff a b i j).mpr h
  have k := congrArg (Pointwise.flip T C 0) e
  rw [flip_face,flip_face,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k
  exact k

lemma moveMiddle [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : T ⟶ Tri C)
    (a : I ⊗ T ⟶ Arr C)
    (s : a ≫ src C = snd _ _ ≫ (v ≫ edgeRestriction C 1) ≫ src C)
    (t : a ≫ tgt C = snd _ _ ≫ (v ≫ edgeRestriction C 1) ≫ tgt C)
    (h : MappingCore.atEnd 1 T ≫ a = v ≫ edgeRestriction C 1)
    (l : (I ◁ j) ≫ a = snd _ _ ≫ j ≫ v ≫ edgeRestriction C 1) :
    ∃ z : I ⊗ T ⟶ Tri C, (I ◁ j) ≫ z = snd _ _ ≫ j ≫ v ∧
      z ≫ edgeRestriction C 0 = snd _ _ ≫ v ≫ edgeRestriction C 0 ∧
      z ≫ edgeRestriction C 1 = a ∧
      z ≫ edgeRestriction C 2 = snd _ _ ≫ v ≫ edgeRestriction C 2 ∧
      MappingCore.atEnd 1 T ≫ z = v := by
  let f (k : Fin 3) := snd I T ≫ v ≫ edgeRestriction C k
  let F := ![f 0,a,f 2]
  have u : f 0 ≫ face C 0 = a ≫ face C 0 := by
    apply endFace
    change f 0 ≫ tgt C = a ≫ tgt C
    rw [t,(faceEnds v).2.1]
    rfl
  have m : f 0 ≫ face C 1 = f 2 ≫ face C 0 := by
    apply endFace
    change f 0 ≫ src C = f 2 ≫ tgt C
    exact congrArg (snd I T ≫ ·) (faceEnds v).2.2.symm
  have n : a ≫ face C 1 = f 2 ≫ face C 1 := by
    apply endFace
    change a ≫ src C = f 2 ≫ src C
    rw [s,(faceEnds v).1]
    rfl
  obtain ⟨z,w,k,d⟩ := move j v F
    (by intro i r e; fin_cases i <;> fin_cases r <;> first | contradiction | assumption)
    (by intro i; fin_cases i; rfl; exact h; rfl)
    (by intro i; fin_cases i; rfl; exact l; rfl) (.inl rfl)
  exact ⟨z,w,k 0,k 1,k 2,d⟩
end Transport

namespace Transport

lemma four {M N : Type u} (f : M → Fin 3 → N) (a b c d : M)
    (u : f a 0 = f b 0) (v : f a 1 = f c 0) (w : f a 2 = f d 0)
    (x : f b 1 = f c 1) (y : f b 2 = f d 1) (z : f c 2 = f d 2) :
    ∀ (i k : Fin 4) (e : i < k),
      f (![a,b,c,d] i) (k.pred (Fin.ne_zero_of_lt e)) =
      f (![a,b,c,d] k) (i.castPred (Fin.ne_last_of_lt e)) := by
  intro i k e
  fin_cases i <;> fin_cases k <;> try contradiction
  · exact u
  · exact v
  · exact w
  · exact x
  · exact y
  · exact z

lemma fourFaces (a b c d : T ⟶ Tri C)
    (u : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (v : a ≫ edgeRestriction C 1 = c ≫ edgeRestriction C 0)
    (w : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (x : b ≫ edgeRestriction C 1 = c ≫ edgeRestriction C 1)
    (y : b ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 1)
    (z : c ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2) :
    ∀ (i k : Fin 4) (e : i < k),
      ![a,b,c,d] i ≫ face C (k.pred (Fin.ne_zero_of_lt e)) =
      ![a,b,c,d] k ≫ face C (i.castPred (Fin.ne_last_of_lt e)) := by
  exact four (fun r i => r ≫ edgeRestriction C i) a b c d u v w x y z

lemma allFour {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

lemma correct [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : T ⟶ Tet C)
    (a b : I ⊗ T ⟶ Tri C)
    (h₀ : MappingCore.atEnd 1 T ≫ a = v ≫ side C 0)
    (h₂ : MappingCore.atEnd 1 T ≫ b = v ≫ side C 2)
    (l₀ : (I ◁ j) ≫ a = snd _ _ ≫ j ≫ v ≫ side C 0)
    (l₂ : (I ◁ j) ≫ b = snd _ _ ≫ j ≫ v ≫ side C 2)
    (s₀ : a ≫ edgeRestriction C 0 = snd _ _ ≫ (v ≫ side C 0) ≫ edgeRestriction C 0)
    (t₀ : a ≫ edgeRestriction C 2 = snd _ _ ≫ (v ≫ side C 0) ≫ edgeRestriction C 2)
    (s₂ : b ≫ edgeRestriction C 1 = snd _ _ ≫ (v ≫ side C 2) ≫ edgeRestriction C 1)
    (t₂ : b ≫ edgeRestriction C 2 = snd _ _ ≫ (v ≫ side C 2) ≫ edgeRestriction C 2)
    (ab : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 0) :
    ∃ z : T ⟶ Tet C, j ≫ z = j ≫ v ∧ z ≫ side C 0 = MappingCore.atEnd 0 T ≫ a ∧
      z ≫ side C 1 = v ≫ side C 1 ∧ z ≫ side C 2 = MappingCore.atEnd 0 T ≫ b ∧
      z ≫ side C 3 = v ≫ side C 3 := by
  let f (i : Fin 4) := snd I T ≫ v ≫ side C i
  have e (i k : Fin 4) (w : i < k) := congrArg (snd I T ≫ ·) (overlapSide v i k w)
  let F := ![a,f 1,b,f 3]
  have F0 : F 0 = a := rfl
  have F1 : F 1 = f 1 := rfl
  have F2 : F 2 = b := rfl
  have F3 : F 3 = f 3 := rfl
  have ef (i : Fin 4) : MappingCore.atEnd 1 T ≫ f i = v ≫ side C i := by
    unfold f
    rw [← Category.assoc,show MappingCore.atEnd 1 T ≫ snd I T = 𝟙 _ from rfl,Category.id_comp]
  have lf (i : Fin 4) : (I ◁ j) ≫ f i = snd _ _ ≫ j ≫ v ≫ side C i := by
    unfold f
    rw [whiskerLeft_snd_assoc]
  have e' (i k : Fin 4) (w : i < k) :
      f i ≫ edgeRestriction C (k.pred (Fin.ne_zero_of_lt w)) =
      f k ≫ edgeRestriction C (i.castPred (Fin.ne_last_of_lt w)) := by
    unfold f
    rw [Category.assoc,Category.assoc _ (v ≫ _)]
    exact e i k w
  obtain ⟨z,r,m,_⟩ := move j v F
    (fourFaces a (f 1) b (f 3)
      (by rw [s₀,← Category.assoc]; exact e' 0 1 (by decide)) ab
      (by rw [t₀,← Category.assoc]; exact e' 0 3 (by decide))
      (by rw [s₂,← Category.assoc (snd I T)]; exact e' 1 2 (by decide)) (e' 1 3 (by decide))
      (by rw [t₂,← Category.assoc]; exact e' 2 3 (by decide)))
    (by apply allFour; rw [F0]; exact h₀; rw [F1]; exact ef 1; rw [F2]; exact h₂; rw [F3]; exact ef 3)
    (by apply allFour; rw [F0]; exact l₀; rw [F1]; exact lf 1; rw [F2]; exact l₂; rw [F3]; exact lf 3)
    (.inr F1)
  have m' (i : Fin 4) : (MappingCore.atEnd 0 T ≫ z) ≫ side C i = MappingCore.atEnd 0 T ≫ F i := by
    rw [Category.assoc]; exact congrArg (MappingCore.atEnd 0 T ≫ ·) (m i)
  refine ⟨MappingCore.atEnd 0 T ≫ z,?_,?_,?_,?_,?_⟩
  · rw [← Category.assoc,show j ≫ MappingCore.atEnd 0 T = MappingCore.atEnd 0 U ≫ (I ◁ j) from rfl,
      Category.assoc,r,← Category.assoc,show MappingCore.atEnd 0 U ≫ snd I U = 𝟙 _ from rfl,Category.id_comp]
  · rw [m',F0]
  · rw [m',F1]; rfl
  · rw [m',F2]
  · rw [m',F3]; rfl
end Transport
namespace Source
open Transport
variable {A : SSet.{u}} {y : Vertex C} {g : A ⟶ C}
  {c : Vertex (paths (SSet.const y) g)} {x : Vertex A}

lemma adjust [A.Quasicategory] [C.Quasicategory] (hc : MotMappingPointwise.Universal 0 c)
    (S : T.Subcomplex) (z : T ⟶ fiberAt (SSet.const y) g x)
    (v : T ⟶ Tet C) (d : T ⟶ Tri A) (pv : v ≫ side C 0 = d ≫ post g)
    (a b : T ⟶ mappingSpace (foot c) x) (w : T ⟶ Tri C)
    (da : d ≫ edgeRestriction A 1 = a ≫ forgetEndpoints _ _)
    (ha : Factor (c := c) z a (v ≫ side C 2)) (hb : Factor (c := c) z b w)
    (e : S.ι ≫ b = S.ι ≫ a) (f : S.ι ≫ w = S.ι ≫ v ≫ side C 2) :
    ∃ (u : T ⟶ Tet C) (r : T ⟶ Tri A),
      S.ι ≫ u = S.ι ≫ v ∧ S.ι ≫ r = S.ι ≫ d ∧
      u ≫ side C 0 = r ≫ post g ∧ u ≫ side C 1 = v ≫ side C 1 ∧
      u ≫ side C 2 = w ∧ u ≫ side C 3 = v ≫ side C 3 ∧
      r ≫ edgeRestriction A 0 = d ≫ edgeRestriction A 0 ∧
      r ≫ edgeRestriction A 1 = b ≫ forgetEndpoints _ _ ∧
      r ≫ edgeRestriction A 2 = d ≫ edgeRestriction A 2 := by
  obtain ⟨k,m,hk,k₀,k₁,m₀,m₁,ik,im⟩ := connect hc S hb ha e f
  let l := k ≫ forgetEndpoints _ _
  obtain ⟨q,iq,q₀,q₁,q₂,hq⟩ := moveMiddle S.ι d l
    (by rw [da,(MappingUniversal.mem a).1,comp_const]; exact (MappingUniversal.mem k).1)
    (by rw [da,(MappingUniversal.mem a).2,comp_const]; exact (MappingUniversal.mem k).2)
    (by unfold l; rw [← Category.assoc,k₁,da])
    (by unfold l; rw [← Category.assoc,ik,e,da]; simp only [Category.assoc])
  have qp (i : Fin 3) (h : q ≫ edgeRestriction A i = snd _ _ ≫ d ≫ edgeRestriction A i) :
      (q ≫ post g) ≫ edgeRestriction C i = snd _ _ ≫ (v ≫ side C 0) ≫ edgeRestriction C i := by
    rw [pv,postFace,postFace,h]; simp only [Category.assoc]
  obtain ⟨u,iu,u₀,u₁,u₂,u₃⟩ := correct S.ι v (q ≫ post g) m
    (by rw [← Category.assoc,hq,pv]) m₁
    (by rw [← Category.assoc,iq,pv]; simp only [Category.assoc])
    (by rw [im,f]) (qp 0 q₀) (qp 2 q₂)
    (by rw [hk.2.2,ha.2.2,Category.assoc]) (by rw [hk.1,ha.1,comp_const])
    (by rw [postFace,q₁,hk.2.1])
  refine ⟨u,MappingCore.atEnd 0 T ≫ q,iu,?_,?_,u₁,u₂.trans m₀,u₃,?_,?_,?_⟩
  · exact congrArg (MappingCore.atEnd 0 (S : SSet) ≫ ·) iq
  · rw [u₀,Category.assoc]
  · rw [Category.assoc,q₀]; rfl
  · rw [Category.assoc,q₁]; unfold l; rw [← Category.assoc,k₀]
  · rw [Category.assoc,q₂]; rfl

/-- A relative tetrahedron over g. Its edge 01 is the universal cocone.
The missing face 0 must come from A, even over the entire parameter space. -/
lemma universalHorn [A.Quasicategory] [C.Quasicategory] (hc : MotMappingPointwise.Universal 0 c)
    (S : T.Subcomplex) {r : Vertex A}
    (a : T ⟶ mappingSpace (foot c) r) (b : T ⟶ mappingSpace r x)
    (d : (S : SSet) ⟶ Tri A) (v : (S : SSet) ⟶ Tet C)
    (u w t : T ⟶ Tri C)
    (l : d ≫ edgeRestriction A 2 = S.ι ≫ a ≫ forgetEndpoints _ _)
    (m : d ≫ edgeRestriction A 0 = S.ι ≫ b ≫ forgetEndpoints _ _)
    (p₀ : v ≫ side C 0 = d ≫ post g) (p₁ : v ≫ side C 1 = S.ι ≫ u)
    (p₂ : v ≫ side C 2 = S.ι ≫ w) (p₃ : v ≫ side C 3 = S.ι ≫ t)
    (e₀ : u ≫ edgeRestriction C 0 = (b ≫ forgetEndpoints _ _) ≫ act g)
    (e₁ : t ≫ edgeRestriction C 0 = (a ≫ forgetEndpoints _ _) ≫ act g)
    (e₂ : u ≫ edgeRestriction C 2 = t ≫ edgeRestriction C 1)
    (e₃ : u ≫ edgeRestriction C 1 = w ≫ edgeRestriction C 1)
    (e₄ : t ≫ edgeRestriction C 2 = SSet.const (bar c))
    (z : T ⟶ fiberAt (SSet.const y) g x) (k : T ⟶ mappingSpace (foot c) x)
    (hw : Factor (c := c) z k w)
    (dk : d ≫ edgeRestriction A 1 = S.ι ≫ k ≫ forgetEndpoints _ _) :
    ∃ (V : T ⟶ Tet C) (D : T ⟶ Tri A), S.ι ≫ V = v ∧ S.ι ≫ D = d ∧
      V ≫ side C 0 = D ≫ post g ∧ V ≫ side C 1 = u ∧
      V ≫ side C 2 = w ∧ V ≫ side C 3 = t ∧
      D ≫ edgeRestriction A 0 = b ≫ forgetEndpoints _ _ ∧
      D ≫ edgeRestriction A 1 = k ≫ forgetEndpoints _ _ ∧
      D ≫ edgeRestriction A 2 = a ≫ forgetEndpoints _ _ := by
  obtain ⟨D,D₂,D₀,iD⟩ := liftSpine S.ι (a ≫ forgetEndpoints _ _) (b ≫ forgetEndpoints _ _) d
    (by rw [(MappingUniversal.mem a).2,(MappingUniversal.mem b).1]) l m
  obtain ⟨V,V₀,V₁,V₃,iV⟩ := liftMiddle S.ι v (D ≫ post g) u t
    (by rw [postFace,D₀,e₀]) (by rw [postFace,D₂,e₁]) e₂
    (by rw [← Category.assoc,iD,p₀]) p₁ p₃
  let q := restrictTo (x := foot c) (y := x) (D ≫ edgeRestriction A 1)
    (by rw [(faceEnds D).1,D₂,(MappingUniversal.mem a).1])
    (by rw [(faceEnds D).2.1,D₀,(MappingUniversal.mem b).2])
  have e : D ≫ edgeRestriction A 1 = q ≫ forgetEndpoints _ _ := rfl
  have hv : Factor (c := c) z q (V ≫ side C 2) := by
    have h₂ : (V ≫ side C 2) ≫ edgeRestriction C 2 =
        (V ≫ side C 3) ≫ edgeRestriction C 2 := overlapSide V 2 3 (by decide)
    have h₀ : (V ≫ side C 0) ≫ edgeRestriction C 1 =
        (V ≫ side C 2) ≫ edgeRestriction C 0 := overlapSide V 0 2 (by decide)
    have h₁ : (V ≫ side C 1) ≫ edgeRestriction C 1 =
        (V ≫ side C 2) ≫ edgeRestriction C 1 := overlapSide V 1 2 (by decide)
    exact ⟨by rw [h₂,V₃,e₄],by rw [← h₀,V₀,postFace,e],by rw [← h₁,V₁,e₃,hw.2.2]⟩
  obtain ⟨V',D',iv,id',p,s,o,n,h,l',r'⟩ := adjust hc S z V D V₀ q k w e hv hw
    (mapExt (by rw [Category.assoc,Category.assoc,← e,← Category.assoc S.ι D,iD,dk]))
    (by rw [← Category.assoc,iV,p₂])
  exact ⟨V',D',iv.trans iV,id'.trans iD,p,s.trans V₁,o,n.trans V₃,h.trans D₀,l',r'.trans D₂⟩
end Source
namespace Cylinder
open Transport Pointwise.Prism
open MotMappingPointwise.Family (turn)
abbrev slab := (I ⊗ Δ[2] : SSet.{u})
def chart (a : I ⊗ T ⟶ Tri C) : slab ⟶ Mapping T C :=
  curry ((β_ _ _).hom ≫ ((β_ _ _).hom ▷ T) ≫ (α_ _ _ _).hom ≫ uncurry a)

lemma chartSurj (b : slab ⟶ Mapping T C) : ∃ a, chart a = b := by
  refine ⟨curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (β_ _ _).hom ≫ uncurry b),?_⟩
  rw [chart,uncurry_curry]
  change curry (𝟙 _ ≫ uncurry b) = b
  rw [Category.id_comp,curry_uncurry]

lemma chartInj {a b : I ⊗ T ⟶ Tri C} (e : chart a = chart b) : a = b := by
  unfold chart at e
  exact uncurry_injective ((cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp (curry_injective e))))

def part (v : I ⊗ T ⟶ Tri C) (i : Fin 3) : T ⟶ Tet C := turn (piece i ≫ chart v)

lemma partEq (v : I ⊗ T ⟶ Tri C) (i : Fin 3) :
    turn (part v i) = piece i ≫ chart v := turnTurn _

lemma partPre (v : I ⊗ T ⟶ Tri C) (i : Fin 3) (j : U ⟶ T) :
    part ((I ◁ j) ≫ v) i = j ≫ part v i := by
  apply turnInj
  rw [partEq,turnPre,partEq,Category.assoc]
  congr 1

lemma turnFlip {n} (x : (Mapping T C) _⦋n⦌) :
    turn (Pointwise.flip T C n x) = SSet.yonedaEquiv.symm x := turnTurn _

lemma assemble (a b d : T ⟶ Tet C)
    (e : a ≫ side C 1 = b ≫ side C 1) (l : b ≫ side C 2 = d ≫ side C 2) :
    ∃ v : I ⊗ T ⟶ Tri C, part v 0 = a ∧ part v 1 = b ∧ part v 2 = d := by
  let f := (Pointwise.flip T C 3).symm
  let u := ![f a,f b,f d]
  have h : Compatible u := by
    constructor
    · change (Mapping T C).δ 1 (f a) = (Mapping T C).δ 1 (f b)
      unfold f; rw [sideFlip,sideFlip,e]
    · change (Mapping T C).δ 2 (f b) = (Mapping T C).δ 2 (f d)
      unfold f; rw [sideFlip,sideFlip,l]
  obtain ⟨v,hv⟩ := chartSurj (Prism.glue u h)
  have he (i) : part v i = Pointwise.flip T C 3 (u i) := by
    apply turnInj
    rw [partEq,hv,glue_piece,turnFlip]
  exact ⟨v,(he 0).trans (Equiv.apply_symm_apply _ _),(he 1).trans (Equiv.apply_symm_apply _ _),
    (he 2).trans (Equiv.apply_symm_apply _ _)⟩

lemma partExt {v w : I ⊗ T ⟶ Tri C} (e : ∀ i, part v i = part w i) : v = w := by
  apply chartInj
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨i,h⟩ := fits_some z
  have g : (piece i).app m (stdSimplex.objEquiv.symm (total z)) = z := by
    have aux : ∀ (i : Fin 3) (b : Fin 3) (a : Fin 2) (t : Fin 4), t.val = a.val + b.val →
        (a = 0 → b ≤ i) ∧ (a = 1 → i ≤ b) →
        (time (n := 2) i).toOrderHom t = a ∧ i.predAbove t = b := by decide
    apply Prod.ext
    · apply stdSimplex.ext
      intro j
      exact (aux i _ _ ((total z).toOrderHom j) rfl (h j)).1
    · apply stdSimplex.ext
      intro j
      exact (aux i _ _ ((total z).toOrderHom j) rfl (h j)).2
  have r := congrArg turn (e i)
  rw [partEq,partEq] at r
  rw [← g]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app r m) _

lemma turnSide (v : I ⊗ T ⟶ Tri C) (i : Fin 3) (k : Fin 4) :
    turn (part v i ≫ side C k) = (stdSimplex.δ k ≫ piece i) ≫ chart v := by
  rw [Transport.side,face,turnFace,partEq,Category.assoc]

def half (a : I ⊗ T ⟶ Arr C) (i : Fin 2) := tri (curry a) i

lemma partHalf (v : I ⊗ T ⟶ Tri C) (i : Fin 3) (k : Fin 4) (j : Fin 3) (l : Fin 2)
    (h : stdSimplex.δ k ≫ piece.{u} i =
        piece l ≫ (β_ _ _).hom ≫ (I ◁ stdSimplex.δ j)) :
    part v i ≫ side C k = half (v ≫ edgeRestriction C j) l := by
  apply turnInj
  rw [turnSide,h]
  apply uncurry_injective
  rw [uncurry_natural_left,chart,uncurry_curry,turn,uncurry_curry,half,tri,uncurry_curry,
    Square.raw,uncurry_curry,edgeRestriction,uncurry_pre_app]
  rfl

lemma partStart (v : I ⊗ T ⟶ Tri C) :
    part v 2 ≫ side C 3 = MappingCore.atEnd 0 T ≫ v := by
  apply turnInj
  have e : stdSimplex.δ 3 ≫ piece.{u} (n := 2) 2 = MappingCore.atEnd 0 Δ[2] := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [turnSide,e]
  apply uncurry_injective
  rw [uncurry_natural_left,chart,uncurry_curry,turn,uncurry_curry,uncurry_natural_left]
  rfl

lemma partFinish (v : I ⊗ T ⟶ Tri C) :
    part v 0 ≫ side C 0 = MappingCore.atEnd 1 T ≫ v := by
  apply turnInj
  have e : stdSimplex.δ 0 ≫ piece.{u} (n := 2) 0 = MappingCore.atEnd 1 Δ[2] := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [turnSide,e]
  apply uncurry_injective
  rw [uncurry_natural_left,chart,uncurry_curry,turn,uncurry_curry,uncurry_natural_left]
  rfl

lemma part02 (v : I ⊗ T ⟶ Tri C) :
    part v 0 ≫ side C 2 = half (v ≫ edgeRestriction C 1) 1 := by
  apply partHalf
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma part03 (v : I ⊗ T ⟶ Tri C) :
    part v 0 ≫ side C 3 = half (v ≫ edgeRestriction C 2) 1 := by
  apply partHalf
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma part10 (v : I ⊗ T ⟶ Tri C) :
    part v 1 ≫ side C 0 = half (v ≫ edgeRestriction C 0) 1 := by
  apply partHalf
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma part13 (v : I ⊗ T ⟶ Tri C) :
    part v 1 ≫ side C 3 = half (v ≫ edgeRestriction C 2) 0 := by
  apply partHalf
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma part20 (v : I ⊗ T ⟶ Tri C) :
    part v 2 ≫ side C 0 = half (v ≫ edgeRestriction C 0) 0 := by
  apply partHalf
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma part21 (v : I ⊗ T ⟶ Tri C) :
    part v 2 ≫ side C 1 = half (v ≫ edgeRestriction C 1) 0 := by
  apply partHalf
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma joint1 (v : I ⊗ T ⟶ Tri C) :
    part v 0 ≫ side C 1 = part v 1 ≫ side C 1 := by
  apply turnInj
  rw [turnSide,turnSide]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma joint2 (v : I ⊗ T ⟶ Tri C) :
    part v 1 ≫ side C 2 = part v 2 ≫ side C 2 := by
  apply turnInj
  rw [turnSide,turnSide]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma liftOutside [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (a b d : T ⟶ Tri C)
    (ab : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 0)
    (ad : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (bd : b ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2)
    (u : v ≫ side C 0 = j ≫ a) (m : v ≫ side C 2 = j ≫ b)
    (n : v ≫ side C 3 = j ≫ d) :
    ∃ z : T ⟶ Tet C, z ≫ side C 0 = a ∧ z ≫ side C 2 = b ∧ z ≫ side C 3 = d ∧ j ≫ z = v := by
  obtain ⟨z,l,r,s,t⟩ := lift31 ((pre j).app C) ((Pointwise.flip U C 3).symm v)
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm b)
    ((Pointwise.flip T C 2).symm d) (by rw [face_flip,face_flip,ab])
    (by rw [face_flip,face_flip,ad]) (by rw [face_flip,face_flip,bd])
    (by rw [pre_flip,sideFlip,u]) (by rw [pre_flip,sideFlip,m]) (by rw [pre_flip,sideFlip,n])
  refine ⟨Pointwise.flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,l]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,r]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,s]
  · rw [← flip_pre,t,Equiv.apply_symm_apply]

lemma halfPre (a : I ⊗ T ⟶ Arr C) (i : Fin 2) (j : U ⟶ T) :
    half ((I ◁ j) ≫ a) i = j ≫ half a i := by
  rw [half,curry_natural_left,triPre]; rfl

lemma halfPost (a : I ⊗ T ⟶ Arr C) (i : Fin 2) (g : C ⟶ D) :
    half (a ≫ act g) i = half a i ≫ post g := by
  rw [half,act,curry_natural_right,triPost]; rfl

lemma halfStart (a : I ⊗ T ⟶ Arr C) :
    half a 0 ≫ edgeRestriction C 2 = MappingCore.atEnd 0 T ≫ a := by
  rw [half,bottom,src,← end_uncurry,uncurry_curry]

lemma halfFinish (a : I ⊗ T ⟶ Arr C) :
    half a 1 ≫ edgeRestriction C 0 = MappingCore.atEnd 1 T ≫ a := by
  rw [half,top,tgt,← end_uncurry,uncurry_curry]

lemma halfLeft (a : I ⊗ T ⟶ Arr C) :
    half a 1 ≫ edgeRestriction C 2 = curry (a ≫ src C) := by
  rw [half,left,act,curry_natural_right]

lemma halfRight (a : I ⊗ T ⟶ Arr C) :
    half a 0 ≫ edgeRestriction C 0 = curry (a ≫ tgt C) := by
  rw [half,right,act,curry_natural_right]

lemma halfSeam (a : I ⊗ T ⟶ Arr C) :
    half a 0 ≫ edgeRestriction C 1 = half a 1 ≫ edgeRestriction C 1 := seam _

lemma halfExt {a b : I ⊗ T ⟶ Arr C} (l : half a 0 = half b 0) (r : half a 1 = half b 1) :
    a = b := curry_injective (Square.ext l r)
end Cylinder
namespace Cylinder
open Transport
variable {A : SSet.{u}} {y : Vertex C} {g : A ⟶ C}
  {c : Vertex (paths (SSet.const y) g)} {x r : Vertex A}

lemma along (a : I ⊗ T ⟶ Arr C) (i : Fin 2) :
    curry (a ≫ evalAt C 1 i) = curry a ≫ act (evalAt C 1 i) := curry_natural_right _ _

lemma alongEnd (a : I ⊗ T ⟶ C) (i : Fin 2) :
    curry a ≫ evalAt C 1 i = MappingCore.atEnd i T ≫ a := by
  rw [← end_uncurry,uncurry_curry]

lemma alongPre (a : I ⊗ T ⟶ C) (j : U ⟶ T) :
    curry ((I ◁ j) ≫ a) = j ≫ curry a := curry_natural_left _ _

lemma alongPost (a : I ⊗ T ⟶ C) (g : C ⟶ D) :
    curry (a ≫ g) = curry a ≫ act g := curry_natural_right _ _

set_option maxHeartbeats 800000 in
lemma prism [A.Quasicategory] [C.Quasicategory] (hc : MotMappingPointwise.Universal 0 c)
    (S : T.Subcomplex)
    (X Y : I ⊗ T ⟶ A) (f h : T ⟶ Arr A)
    (xs : MappingCore.atEnd 0 T ≫ X = SSet.const (foot c))
    (xt : MappingCore.atEnd 1 T ≫ X = SSet.const r)
    (yt : MappingCore.atEnd 1 T ≫ Y = SSet.const x)
    (fs : f ≫ src A = SSet.const (foot c))
    (ft : f ≫ tgt A = MappingCore.atEnd 0 T ≫ Y)
    (hs : h ≫ src A = SSet.const r) (ht : h ≫ tgt A = SSet.const x)
    (u w : I ⊗ T ⟶ Arr C)
    (us : u ≫ src C = SSet.const y) (ut : u ≫ tgt C = X ≫ g)
    (ws : w ≫ src C = SSet.const y) (wt : w ≫ tgt C = Y ≫ g)
    (a b : T ⟶ Tri C)
    (a₂ : a ≫ edgeRestriction C 2 = MappingCore.atEnd 0 T ≫ u)
    (ac : a ≫ edgeRestriction C 2 = SSet.const (bar c))
    (a₁ : a ≫ edgeRestriction C 1 = MappingCore.atEnd 0 T ≫ w)
    (a₀ : a ≫ edgeRestriction C 0 = f ≫ act g)
    (b₂ : b ≫ edgeRestriction C 2 = MappingCore.atEnd 1 T ≫ u)
    (b₁ : b ≫ edgeRestriction C 1 = MappingCore.atEnd 1 T ≫ w)
    (b₀ : b ≫ edgeRestriction C 0 = h ≫ act g)
    (d : I ⊗ (S : SSet) ⟶ Arr A) (v : I ⊗ (S : SSet) ⟶ Tri C)
    (ds : d ≫ src A = (I ◁ S.ι) ≫ X) (dt : d ≫ tgt A = (I ◁ S.ι) ≫ Y)
    (df : MappingCore.atEnd 0 _ ≫ d = S.ι ≫ f)
    (dh : MappingCore.atEnd 1 _ ≫ d = S.ι ≫ h)
    (va : MappingCore.atEnd 0 _ ≫ v = S.ι ≫ a)
    (vb : MappingCore.atEnd 1 _ ≫ v = S.ι ≫ b)
    (vu : v ≫ edgeRestriction C 2 = (I ◁ S.ι) ≫ u)
    (vw : v ≫ edgeRestriction C 1 = (I ◁ S.ι) ≫ w)
    (vd : v ≫ edgeRestriction C 0 = d ≫ act g) :
    ∃ (D : I ⊗ T ⟶ Arr A) (V : I ⊗ T ⟶ Tri C),
      D ≫ src A = X ∧ D ≫ tgt A = Y ∧
      MappingCore.atEnd 0 T ≫ D = f ∧ MappingCore.atEnd 1 T ≫ D = h ∧
      MappingCore.atEnd 0 T ≫ V = a ∧ MappingCore.atEnd 1 T ≫ V = b ∧
      V ≫ edgeRestriction C 2 = u ∧ V ≫ edgeRestriction C 1 = w ∧
      V ≫ edgeRestriction C 0 = D ≫ act g ∧
      (I ◁ S.ι) ≫ D = d ∧ (I ◁ S.ι) ≫ V = v := by
  obtain ⟨P,P₀,P₂,P₃,iP⟩ := liftOutside S.ι (part v 0) b (half w 1) (half u 1)
    (by rw [b₁,halfFinish]) (by rw [b₂,halfFinish]) (by rw [halfLeft,halfLeft,us,ws])
    (by rw [partFinish,vb]) (by rw [part02,vw,halfPre]) (by rw [part03,vu,halfPre])
  obtain ⟨q,q₂,q₀,iq⟩ := liftSpine S.ι f (curry Y) (half d 0)
    (by rw [ft,src,alongEnd]) (by rw [halfStart,df]) (by rw [halfRight,dt,alongPre])
  obtain ⟨R,R₀,R₁,R₃,iR⟩ := liftMiddle S.ι (part v 2) (q ≫ post g) (half w 0) a
    (by rw [postFace,q₀,halfRight,wt,alongPost])
    (by rw [postFace,q₂,a₀]) (by rw [halfStart,a₁])
    (by rw [part20,vd,halfPost,← Category.assoc,iq])
    (by rw [part21,vw,halfPre]) (by rw [partStart,va])
  let X' := restrictTo (x := foot c) (y := r) (curry X)
    (by rw [src,alongEnd,xs]) (by rw [tgt,alongEnd,xt])
  let h' := restrictTo h hs ht
  let k := restrictTo (x := foot c) (y := x) (q ≫ edgeRestriction A 1)
    (by rw [(faceEnds q).1,q₂,fs]) (by rw [(faceEnds q).2.1,q₀,tgt,alongEnd,yt])
  have meet (Z : T ⟶ Tet C) : (Z ≫ side C 1) ≫ edgeRestriction C 1 =
      (Z ≫ side C 2) ≫ edgeRestriction C 1 := overlapSide Z 1 2 (by decide)
  let z : T ⟶ fiberAt (SSet.const y) g x := restrictTo ((half w 0) ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,halfStart,Category.assoc,ws,comp_const,constVertex])
    (by rw [(faceEnds _).2.1,halfRight,wt,tgt,alongEnd,← Category.assoc,yt,const_comp])
  have fac : Source.Factor (c := c) z k (R ≫ side C 2) := by
    have t : (R ≫ side C 2) ≫ edgeRestriction C 2 =
        (R ≫ side C 3) ≫ edgeRestriction C 2 := overlapSide R 2 3 (by decide)
    have l : (R ≫ side C 0) ≫ edgeRestriction C 1 =
        (R ≫ side C 2) ≫ edgeRestriction C 0 := overlapSide R 0 2 (by decide)
    refine ⟨by rw [t,R₃,ac],?_,?_⟩
    · rw [← l,R₀,postFace]; rfl
    · rw [← meet,R₁]; rfl
  obtain ⟨M,B,iM,iB,M₀,M₁,M₂,M₃,B₀,B₁,B₂⟩ := Source.universalHorn hc S X' h'
    (half d 1) (part v 1) (P ≫ side C 1) (R ≫ side C 2) (half u 0)
    (by rw [halfLeft,ds,alongPre]; rfl) (by rw [halfFinish,dh]; rfl)
    (by rw [part10,vd,halfPost]) (by rw [← Category.assoc,iP,joint1])
    (by rw [← Category.assoc,iR,joint2]) (by rw [part13,vu,halfPre])
    (by
      have hx : (P ≫ side C 0) ≫ edgeRestriction C 0 = (P ≫ side C 1) ≫ edgeRestriction C 0 :=
        overlapSide P 0 1 (by decide)
      rw [← hx,P₀,b₀]; rfl)
    (by rw [halfRight,ut,alongPost]; rfl)
    (by
      have hx : (P ≫ side C 1) ≫ edgeRestriction C 2 = (P ≫ side C 3) ≫ edgeRestriction C 1 :=
        overlapSide P 1 3 (by decide)
      rw [hx,P₃,halfSeam])
    (by rw [meet P,P₂,← meet R,R₁,halfSeam])
    (by rw [halfStart,← a₂,ac]) z k fac
    (by rw [← halfSeam,← iq,Category.assoc]; rfl)
  obtain ⟨D,L,H⟩ := Square.glue q B B₁.symm
  obtain ⟨V,A₀,A₁,A₂⟩ := assemble P M R M₁.symm M₂
  have L' : half (uncurry D) 0 = q := by rw [half,curry_uncurry,L]
  have H' : half (uncurry D) 1 = B := by rw [half,curry_uncurry,H]
  refine ⟨uncurry D,V,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply curry_injective; rw [← halfLeft,H',B₂]; rfl
  · apply curry_injective; rw [← halfRight,L',q₀]
  · rw [← halfStart,L',q₂]
  · rw [← halfFinish,H',B₀]; rfl
  · rw [← partStart,A₂,R₃]
  · rw [← partFinish,A₀,P₀]
  · apply halfExt
    · rw [← part13,A₁,M₃]
    · rw [← part03,A₀,P₃]
  · apply halfExt
    · rw [← part21,A₂,R₁]
    · rw [← part02,A₀,P₂]
  · apply halfExt
    · rw [← part20,A₂,R₀,halfPost,L']
    · rw [← part10,A₁,M₀,halfPost,H']
  · apply halfExt
    · rw [halfPre,L',iq]
    · rw [halfPre,H',iB]
  · apply partExt
    intro i
    rw [partPre]
    fin_cases i
    · erw [A₀,iP]; rfl
    · erw [A₁,iM]; rfl
    · erw [A₂,iR]; rfl
end Cylinder
namespace Transport
open MotMappingPointwise.Family (turn)
abbrev rim := (∂Δ[2] : SSet.{u})
abbrev bind (C : SSet.{u}) := (pre ∂Δ[2].ι).app C
abbrev cutEdge (C : SSet.{u}) (i : Fin 3) := (pre (SSet.boundary.ι i)).app C
lemma bindFace (a : T ⟶ Tri C) (i : Fin 3) :
    (a ≫ bind C) ≫ cutEdge C i = a ≫ edgeRestriction C i := by
  apply turnInj
  rw [bind,cutEdge,turnFace,turnFace,← Category.assoc,SSet.boundary.ι_ι,edgeRestriction,turnFace]; rfl

lemma rimExt {a b : T ⟶ Mapping rim C}
    (e : ∀ i, a ≫ cutEdge C i = b ≫ cutEdge C i) : a = b := by
  apply turnInj
  apply SSet.boundary.hom_ext
  intro i
  rw [← turnFace,← turnFace,e]

lemma makeRim (u w d : T ⟶ Arr C) (s : u ≫ src C = w ≫ src C)
    (t : w ≫ tgt C = d ≫ tgt C) (k : u ≫ tgt C = d ≫ src C) :
    ∃ b : T ⟶ Mapping rim C, ∀ i, b ≫ cutEdge C i = ![d,w,u] i := by
  let F := ![d,w,u]
  have h : ∀ (i j : Fin 3) (e : i < j), F i ≫ face C (j.pred (Fin.ne_zero_of_lt e)) =
      F j ≫ face C (i.castPred (Fin.ne_last_of_lt e)) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact endFace d w 0 0 t.symm
    · exact endFace d u 1 0 k.symm
    · exact endFace w u 1 1 s.symm
  obtain ⟨a,ha⟩ := boundaryDesc (fun i => turn (F i)) (by
    intro i j e
    rw [← turnFace,← turnFace,h i j e])
  refine ⟨turn a,fun i => turnInj ?_⟩
  rw [cutEdge,turnFace,turnTurn,ha]

lemma bindIff (u w d : T ⟶ Arr C) (b : T ⟶ Mapping rim C)
    (hb : ∀ i, b ≫ cutEdge C i = ![d,w,u] i)
    (j : U ⟶ T) (a : U ⟶ Tri C) :
    a ≫ bind C = j ≫ b ↔ a ≫ edgeRestriction C 2 = j ≫ u ∧
      a ≫ edgeRestriction C 1 = j ≫ w ∧ a ≫ edgeRestriction C 0 = j ≫ d := by
  have e (i) : (a ≫ bind C) ≫ cutEdge C i = (j ≫ b) ≫ cutEdge C i ↔
      a ≫ edgeRestriction C i = j ≫ ![d,w,u] i := by rw [bindFace,Category.assoc,hb]
  constructor
  · intro l
    have m (i) := (e i).mp (by rw [l])
    exact ⟨m 2,m 1,m 0⟩
  · rintro ⟨l,r,k⟩
    apply rimExt; intro i; apply (e i).mpr
    fin_cases i
    · exact k
    · exact r
    · exact l

lemma liftRim [C.Quasicategory] (u w d : E ⟶ Arr C) (s : u ≫ src C = w ≫ src C)
    (t : w ≫ tgt C = d ≫ tgt C) (k : u ≫ tgt C = d ≫ src C)
    (S : E.Subcomplex) (a : (S : SSet) ⟶ Tri C)
    (H : E ⟶ Arr E) (start : H ≫ src E = 𝟙 E)
    (q : E ⟶ (S : SSet)) (finish : H ≫ tgt E = q ≫ S.ι)
    (m : I ⊗ (S : SSet) ⟶ Tri C)
    (mu : m ≫ edgeRestriction C 2 = (I ◁ S.ι) ≫ uncurry H ≫ u)
    (mw : m ≫ edgeRestriction C 1 = (I ◁ S.ι) ≫ uncurry H ≫ w)
    (md : m ≫ edgeRestriction C 0 = (I ◁ S.ι) ≫ uncurry H ≫ d)
    (ms : MappingCore.atEnd 0 _ ≫ m = a)
    (mt : MappingCore.atEnd 1 _ ≫ m = S.ι ≫ q ≫ a)
    (all : ∀ x : Vertex E, x ∈ S.obj _)
    (last : ∀ (n : ℕ) (x : E _⦋n+1⦌), x ∉ S.obj _ →
      let y := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))
      (curry m).app _ ⟨y,all y⟩ = frozen Δ[1] ((q ≫ a).app _ y)) :
    ∃ z : E ⟶ Tri C, z ≫ edgeRestriction C 2 = u ∧ z ≫ edgeRestriction C 1 = w ∧
      z ≫ edgeRestriction C 0 = d ∧ S.ι ≫ z = a := by
  obtain ⟨b,hb⟩ := makeRim u w d s t k
  have em := (bindIff u w d b hb ((I ◁ S.ι) ≫ uncurry H) m).mpr (by
    simp only [Category.assoc]; exact ⟨mu,mw,md⟩)
  have ea : a ≫ bind C = S.ι ≫ b := by
    rw [← ms,Category.assoc,em,Category.assoc,← Category.assoc,
      show MappingCore.atEnd 0 _ ≫ (I ◁ S.ι) = S.ι ≫ MappingCore.atEnd 0 _ from rfl,
      Category.assoc,← Category.assoc (MappingCore.atEnd 0 _),end_uncurry,
      show H ≫ evalAt E 1 0 = 𝟙 E from start,Category.id_comp]
  obtain ⟨z,l,r,_⟩ := extend (bind C) S (curry m) (H ≫ act b) (q ≫ a)
    (by apply uncurry_injective
        rw [act,uncurry_natural_right,uncurry_curry,em,uncurry_natural_left,act,
          uncurry_natural_right,Category.assoc])
    (by rw [tgt,Cylinder.alongEnd,mt])
    (by rw [tgt,ev,show H ≫ evalAt E 1 1 = _ from finish,Category.assoc,Category.assoc,ea]) all last
  have h : (z ≫ src _) ≫ bind C = 𝟙 E ≫ b := by
    rw [src,← ev,l,ev]; exact congrArg (· ≫ b) start
  obtain ⟨l',m',r'⟩ := (bindIff _ _ _ b hb _ _).mp h
  simp only [Category.id_comp] at l' m' r'
  exact ⟨_,l',m',r',by rw [← Category.assoc,r,src,Cylinder.alongEnd,ms]⟩
end Transport

namespace Cylinder
open Action
open MotMappingPointwise.Family (inter twice)
open MotMappingPointwise.Border (swap)
variable {K : SSet.{u}}

lemma flipPre (v : T ⟶ Tri (Mapping K C)) (j : U ⟶ T) :
    flipTri (j ≫ v) = (K ◁ j) ≫ flipTri v := by
  apply uncurry_injective
  rw [flipTri,uncurry_curry,uncurry_natural_left,uncurry_natural_left,uncurry_natural_left,
    flipTri,uncurry_curry]
  rfl

lemma interEnd (K T : SSet.{u}) (i : Fin 2) :
    (K ◁ MappingCore.atEnd i T) ≫ inter K I T = MappingCore.atEnd i (K ⊗ T) := rfl

lemma interPre (K : SSet.{u}) (j : U ⟶ T) :
    (K ◁ (I ◁ j)) ≫ inter K I T = inter K I U ≫ (I ◁ (K ◁ j)) := rfl

lemma swapFreeze (a : T ⟶ Arr (Mapping K C)) (p : Vertex C)
    (h : swap a ≫ src C = SSet.const p) : a ≫ src _ = SSet.const (frozen K p) := by
  apply uncurry_injective
  rw [src,← swapEnd,frozenEq]; exact h

lemma swapTo (a : T ⟶ Arr (Mapping K C)) (X : T ⟶ C)
    (h : swap a ≫ tgt C = snd K T ≫ X) : a ≫ tgt _ = X ≫ diagonal K C := by
  apply uncurry_injective
  rw [tgt,← swapEnd,diagonal,uncurry_natural_left,uncurry_curry]
  exact h

lemma swapUnit (p x : Vertex C) (T : SSet.{u}) :
    swap (SSet.const (X := T) (unitPoint p x)) = fst _ _ ≫ forgetEndpoints p x := by
  rw [unitConst,swapLeft,unitFormula,whiskerLeft_fst_assoc]

lemma specialize [C.Quasicategory] (p x r z : Vertex C)
    (hc : ∀ b, Contractible (mappingSpace (pointedColimit p x) b))
    (S : T.Subcomplex)
    (X Y : I ⊗ T ⟶ C) (f h : T ⟶ Arr C)
    (xs : MappingCore.atEnd 0 T ≫ X = SSet.const x)
    (xt : MappingCore.atEnd 1 T ≫ X = SSet.const r)
    (yt : MappingCore.atEnd 1 T ≫ Y = SSet.const z)
    (fs : f ≫ src C = SSet.const x)
    (ft : f ≫ tgt C = MappingCore.atEnd 0 T ≫ Y)
    (hs : h ≫ src C = SSet.const r) (ht : h ≫ tgt C = SSet.const z)
    (u w : mappingSpace p x ⊗ (I ⊗ T) ⟶ Arr C)
    (us : u ≫ src C = SSet.const p) (ut : u ≫ tgt C = snd _ _ ≫ X)
    (ws : w ≫ src C = SSet.const p) (wt : w ≫ tgt C = snd _ _ ≫ Y)
    (a b : mappingSpace p x ⊗ T ⟶ Tri C)
    (a₂ : a ≫ edgeRestriction C 2 = (mappingSpace p x ◁ MappingCore.atEnd 0 T) ≫ u)
    (ac : a ≫ edgeRestriction C 2 = fst _ _ ≫ forgetEndpoints p x)
    (a₁ : a ≫ edgeRestriction C 1 = (mappingSpace p x ◁ MappingCore.atEnd 0 T) ≫ w)
    (a₀ : a ≫ edgeRestriction C 0 = snd _ _ ≫ f)
    (b₂ : b ≫ edgeRestriction C 2 = (mappingSpace p x ◁ MappingCore.atEnd 1 T) ≫ u)
    (b₁ : b ≫ edgeRestriction C 1 = (mappingSpace p x ◁ MappingCore.atEnd 1 T) ≫ w)
    (b₀ : b ≫ edgeRestriction C 0 = snd _ _ ≫ h)
    (d : I ⊗ (S : SSet) ⟶ Arr C) (v : mappingSpace p x ⊗ (I ⊗ (S : SSet)) ⟶ Tri C)
    (ds : d ≫ src C = (I ◁ S.ι) ≫ X) (dt : d ≫ tgt C = (I ◁ S.ι) ≫ Y)
    (df : MappingCore.atEnd 0 _ ≫ d = S.ι ≫ f)
    (dh : MappingCore.atEnd 1 _ ≫ d = S.ι ≫ h)
    (va : (mappingSpace p x ◁ MappingCore.atEnd 0 _) ≫ v = (mappingSpace p x ◁ S.ι) ≫ a)
    (vb : (mappingSpace p x ◁ MappingCore.atEnd 1 _) ≫ v = (mappingSpace p x ◁ S.ι) ≫ b)
    (vu : v ≫ edgeRestriction C 2 = (mappingSpace p x ◁ (I ◁ S.ι)) ≫ u)
    (vw : v ≫ edgeRestriction C 1 = (mappingSpace p x ◁ (I ◁ S.ι)) ≫ w)
    (vd : v ≫ edgeRestriction C 0 = snd _ _ ≫ d) :
    ∃ (D : I ⊗ T ⟶ Arr C) (V : mappingSpace p x ⊗ (I ⊗ T) ⟶ Tri C),
      D ≫ src C = X ∧ D ≫ tgt C = Y ∧
      MappingCore.atEnd 0 T ≫ D = f ∧ MappingCore.atEnd 1 T ≫ D = h ∧
      (mappingSpace p x ◁ MappingCore.atEnd 0 T) ≫ V = a ∧
      (mappingSpace p x ◁ MappingCore.atEnd 1 T) ≫ V = b ∧
      V ≫ edgeRestriction C 2 = u ∧ V ≫ edgeRestriction C 1 = w ∧
      V ≫ edgeRestriction C 0 = snd _ _ ≫ D ∧
      (I ◁ S.ι) ≫ D = d ∧ (mappingSpace p x ◁ (I ◁ S.ι)) ≫ V = v := by
  obtain ⟨U',eU⟩ := swapSurj u
  obtain ⟨W',eW⟩ := swapSurj w
  obtain ⟨A',eA⟩ := flipSurj a
  obtain ⟨B',eB⟩ := flipSurj b
  obtain ⟨V',eV⟩ := flipSurj v
  obtain ⟨D,V,s,t,l,m,i,j,k,n,o,q,r'⟩ := prism (c := pointedColimit p x) hc S X Y f h
    xs xt yt fs ft hs ht U' W'
    (swapFreeze _ _ (by rw [eU,us])) (swapTo _ _ (by rw [eU,ut]))
    (swapFreeze _ _ (by rw [eW,ws])) (swapTo _ _ (by rw [eW,wt])) A' B'
    (swapInj (by rw [← flipFace,eA,a₂,swapLeft,eU]))
    (swapInj (by change _ = swap (SSet.const (unitPoint p x)); rw [← flipFace,eA,ac,swapUnit]))
    (swapInj (by rw [← flipFace,eA,a₁,swapLeft,eW]))
    (swapInj (by rw [← flipFace,eA,a₀,swapDiagonal]))
    (swapInj (by rw [← flipFace,eB,b₂,swapLeft,eU]))
    (swapInj (by rw [← flipFace,eB,b₁,swapLeft,eW]))
    (swapInj (by rw [← flipFace,eB,b₀,swapDiagonal]))
    d V' ds dt df dh
    (flipInj (by rw [flipPre,flipPre,eV,eA,va]))
    (flipInj (by rw [flipPre,flipPre,eV,eB,vb]))
    (swapInj (by rw [← flipFace,eV,vu,swapLeft,eU]))
    (swapInj (by rw [← flipFace,eV,vw,swapLeft,eW]))
    (swapInj (by rw [← flipFace,eV,vd,swapDiagonal]))
  exact ⟨D,flipTri V,s,t,l,m,by rw [← flipPre,i,eA],by rw [← flipPre,j,eB],
    by rw [flipFace,k,eU],by rw [flipFace,n,eW],by rw [flipFace,o,swapDiagonal],q,
    by rw [← flipPre,r',eV]⟩
end Cylinder
namespace Data
variable {p : Vertex C} {n m : SimplexCategoryᵒᵖ} {A B K : SSet.{u}}

def left (p : Vertex C) : (output p : SSet) ⟶ C where
  app _ := ↾fun z => z.val.x
  naturality _ _ _ := rfl

def right (p : Vertex C) : (output p : SSet) ⟶ C where
  app _ := ↾fun z => z.val.y
  naturality _ _ _ := rfl

def arrow (p : Vertex C) : (decorated p : SSet) ⟶ Arr C :=
  (decorated p).ι ≫ fst _ _

lemma endsArrow (a : T ⟶ (decorated p : SSet)) :
    (a ≫ arrow p) ≫ src C = a ≫ project p ≫ left p ∧
    (a ≫ arrow p) ≫ tgt C = a ≫ project p ≫ right p := by
  constructor
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
    intro z; exact (a.app m z).property.1.1
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
    intro z; exact (a.app m z).property.1.2.1

abbrev fam (a : T ⟶ (decorated p : SSet)) : T ⟶ families p (Tri C) :=
  a ≫ (decorated p).ι ≫ snd _ _

abbrev result (b : T ⟶ (output p : SSet)) := b ≫ (output p).ι

def axis (p : Vertex C) (K : SSet.{u}) : families p K ⟶ C where
  app _ := ↾fun z => z.x
  naturality _ _ _ := rfl

lemma valueEq {f g : T ⟶ C} (e : f = g) (x : T.obj n) : f.app _ x = g.app _ x := by subst g; rfl

lemma here (a : T ⟶ families p K) (u : T ⟶ Arr C)
    (s : u ≫ src C = SSet.const p) (t : u ≫ tgt C = a ≫ axis p K) (z : T.obj n) :
    Input p (a.app _ z).x (𝟙 n) (u.app _ z) := by
  constructor
  · exact valueEq s z
  · rw [C.map_id]; exact valueEq t z

def run (a : T ⟶ families p K) (u : T ⟶ Arr C)
    (s : u ≫ src C = SSet.const p) (t : u ≫ tgt C = a ≫ axis p K) : T ⟶ K where
  app _ := ↾fun z => (a.app _ z).get (𝟙 _) _ (here a u s t z)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro z
    let w := (Arr C).map f (u.app _ z)
    have k : Input p (a.app _ (T.map f z)).x (𝟙 m) w := by
      unfold w; rw [← NatTrans.naturality_apply]; exact here a u s t _
    have e : a.app _ (T.map f z) = (a.app _ z).res f := NatTrans.naturality_apply a f z
    have l : Input p ((a.app _ z).res f).x (𝟙 m) w := by rw [← e]; exact k
    have h : Input p (a.app _ z).x (𝟙 n ≫ f) w :=
      ⟨l.1,by simpa [Family.res] using l.2⟩
    have aux : ∀ w' (d : Input p (a.app _ (T.map f z)).x (𝟙 m) w'), w' = w →
        (a.app _ (T.map f z)).get _ _ d = (a.app _ (T.map f z)).get _ _ k := by
      rintro _ _ rfl; rfl
    refine (aux _ (here a u s t _) (NatTrans.naturality_apply u f z)).trans ?_
    refine (Family.eq_get e _ w k l).trans ?_
    refine Eq.trans ?_ ((a.app _ z).nat (𝟙 n) _ (here a u s t z) f h)
    dsimp [Family.res]
    simp; rfl

lemma runPre (a : T ⟶ families p K) (u : T ⟶ Arr C) s t (j : U ⟶ T) s' t' :
    j ≫ run a u s t = run (j ≫ a) (j ≫ u) s' t' := rfl

lemma runOut (b : T ⟶ (output p : SSet)) (u : T ⟶ Arr C) s t :
    run (result b) u s t ≫ src C = SSet.const p ∧
    run (result b) u s t ≫ tgt C = b ≫ right p := by
  constructor
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact ((b.app _ z).property _ _ (here _ _ s t z)).1
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    have h := ((b.app _ z).property _ _ (here _ _ s t z)).2
    rw [C.map_id] at h; exact h

lemma runTri (a : T ⟶ (decorated p : SSet)) (u : T ⟶ Arr C) s t :
    run (fam a) u s t ≫ edgeRestriction C 2 = u ∧
    run (fam a) u s t ≫ edgeRestriction C 1 = run (result (a ≫ project p)) u s t ∧
    run (fam a) u s t ≫ edgeRestriction C 0 = a ≫ arrow p := by
  refine ⟨?_,rfl,?_⟩
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact ((a.app _ z).property.1.2.2 _ _ (here _ _ s t z)).1
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    have h := ((a.app _ z).property.1.2.2 _ _ (here _ _ s t z)).2
    rw [(Arr C).map_id] at h; exact h

abbrev El (b : T ⟶ (output p : SSet)) := paths (SSet.const p) (b ≫ left p)
abbrev π (b : T ⟶ (output p : SSet)) : El b ⟶ T := base _ _
abbrev input (b : T ⟶ (output p : SSet)) : El b ⟶ Arr C := leg _ _

lemma inputEnds (b : T ⟶ (output p : SSet)) :
    input b ≫ src C = SSet.const p ∧ input b ≫ tgt C = π b ≫ b ≫ left p := by
  have e := endsOf (𝟙 (El b))
  rw [Category.id_comp,Category.id_comp,SSet.comp_const] at e
  exact e

def out (b : T ⟶ (output p : SSet)) : El b ⟶ Arr C :=
  run (result (π b ≫ b)) (input b) (inputEnds b).1 (inputEnds b).2

lemma outEnds (b : T ⟶ (output p : SSet)) :
    out b ≫ src C = SSet.const p ∧ out b ≫ tgt C = π b ≫ b ≫ right p :=
  runOut (π b ≫ b) _ _ _

abbrev R (b : T ⟶ (output p : SSet)) (S : T.Subcomplex) := S.preimage (π b)
def res (b : T ⟶ (output p : SSet)) (S : T.Subcomplex) : (R b S : SSet) ⟶ (S : SSet) where
  app _ := ↾fun z => ⟨z.val.val.1,z.property⟩
  naturality _ _ _ := rfl

lemma resEq (b : T ⟶ (output p : SSet)) (S : T.Subcomplex) :
    res b S ≫ S.ι = (R b S).ι ≫ π b := rfl

lemma runSame {a a' : T ⟶ families p K} {u : T ⟶ Arr C} {s t t'} (e : a = a') :
    run a u s t = run a' u s t' := by subst a'; rfl

variable (b : T ⟶ (output p : SSet)) (S : T.Subcomplex) (a : (S : SSet) ⟶ (decorated p : SSet))
    (e : a ≫ project p = S.ι ≫ b)
include e in
lemma read :
    ∃ v : (R b S : SSet) ⟶ Tri C,
      v ≫ edgeRestriction C 2 = (R b S).ι ≫ input b ∧
      v ≫ edgeRestriction C 1 = (R b S).ι ≫ out b ∧
      v ≫ edgeRestriction C 0 = res b S ≫ a ≫ arrow p ∧
      ∀ {m} (z : (R b S : SSet).obj m) h,
        v.app _ z = (a.app _ ⟨z.val.val.1,z.property⟩).val.2.get (𝟙 m) z.val.val.2 h := by
  let u := (R b S).ι ≫ input b
  have s : u ≫ src C = SSet.const p := by unfold u; rw [Category.assoc,(inputEnds b).1,comp_const]
  have t : u ≫ tgt C = fam (res b S ≫ a) ≫ axis p _ := by
    change u ≫ tgt C = res b S ≫ (a ≫ project p) ≫ left p
    unfold u
    rw [e,Category.assoc,(inputEnds b).2,Category.assoc S.ι,← Category.assoc (res b S),resEq,Category.assoc]
  obtain ⟨l,m,r⟩ := runTri (res b S ≫ a) u s t
  refine ⟨_,l,m.trans ?_,r,fun _ _ => rfl⟩
  have k : u ≫ tgt C = ((R b S).ι ≫ result (π b ≫ b)) ≫ axis p _ := by
    unfold u; rw [Category.assoc,(inputEnds b).2]; rfl
  refine (runSame (t' := k) ?_).trans rfl
  unfold result
  rw [Category.assoc (res b S) a,e,← Category.assoc (res b S),resEq]; simp only [Category.assoc]

def elem (z : T.obj n) (f : n ⟶ m) (w : (Arr C).obj m)
    (h : Input p (b.app _ z).val.x f w) : (El b).obj m :=
  ⟨(T.map f z,w),by
    apply Prod.ext h.1.symm
    change (b ≫ left p).app _ (T.map f z) = (tgt C).app _ w
    rw [NatTrans.naturality_apply,h.2]; rfl⟩

lemma outElem (z : T.obj n) (f : n ⟶ m) (w : (Arr C).obj m)
    (h : Input p (b.app _ z).val.x f w) :
    (out b).app _ (elem b z f w h) = (b.app _ z).val.get f w h := by
  have e : (b.app _ (T.map f z)).val = (b.app _ z).val.res f :=
    congrArg Subtype.val (NatTrans.naturality_apply b f z)
  have k : Input p ((b.app _ z).val.res f).x (𝟙 m) w :=
    ⟨h.1,by rw [C.map_id]; exact h.2⟩
  refine (Family.eq_get e _ w (here (result (π b ≫ b)) (input b) (inputEnds b).1 (inputEnds b).2 (elem b z f w h)) k).trans ?_
  dsimp [Family.res]; simp

def build (v : El b ⟶ Tri C) : T ⟶ families p (Tri C) where
  app n := ↾fun z => {
    x := (b.app _ z).val.x
    y := (b.app _ z).val.y
    get f w h := v.app _ (elem b z f w h)
    nat := by
      intro m f w h l g k
      erw [← NatTrans.naturality_apply v g]
      apply congrArg (v.app _)
      exact Subtype.ext (Prod.ext (by simp [elem]; rfl) rfl) }
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Family.ext ?_ ?_ ?_
    · exact NatTrans.naturality_apply (b ≫ left p) f z
    · exact NatTrans.naturality_apply (b ≫ right p) f z
    intro l g w h k
    apply congrArg (v.app _)
    exact Subtype.ext (Prod.ext (by simp [elem]; rfl) rfl)

lemma recover (d : T ⟶ Arr C) (v : El b ⟶ Tri C)
    (s : d ≫ src C = b ≫ left p) (t : d ≫ tgt C = b ≫ right p)
    (l : v ≫ edgeRestriction C 2 = input b)
    (m : v ≫ edgeRestriction C 1 = out b)
    (r : v ≫ edgeRestriction C 0 = π b ≫ d) :
    ∃ z : T ⟶ (decorated p : SSet), z ≫ project p = b ∧ z ≫ arrow p = d ∧ fam z = build b v := by
  have eq (n) (x : T.obj n) : (edgeFam 1 p).app _ ((build b v).app _ x) = (b.app _ x).val := by
    refine Family.ext rfl rfl ?_
    intro j f w h k
    exact (valueEq m (elem b x f w k)).trans (outElem b x f w k)
  have hv (n) (x : T.obj n) : Valid (d.app _ x) ((build b v).app _ x) := by
    refine ⟨valueEq s x,
      valueEq t x,?_⟩
    intro j f w h
    exact ⟨valueEq l (elem b x f w h),
      (valueEq r (elem b x f w h)).trans
        (NatTrans.naturality_apply d f x)⟩
  let z : T ⟶ (decorated p : SSet) := {
    app n := ↾fun x => ⟨(d.app _ x,(build b v).app _ x),hv n x,
      show (edgeFam 1 p).app _ ((build b v).app _ x) ∈ (output p).obj n by
        rw [eq]; exact (b.app _ x).property⟩
    naturality := by
      intro n j f
      apply ConcreteCategory.hom_ext; intro x
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact NatTrans.naturality_apply d f x
      · exact NatTrans.naturality_apply (build b v) f x }
  refine ⟨z,?_,rfl,rfl⟩
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
  exact Subtype.ext (eq n x)

include e in
lemma agree (z : T ⟶ (decorated p : SSet)) (v : El b ⟶ Tri C)
    (d : S.ι ≫ z ≫ arrow p = a ≫ arrow p)
    (k : fam z = build b v)
    (l : ∀ {m} (u : (R b S : SSet).obj m) h,
      v.app _ u.val = (a.app _ ⟨u.val.val.1,u.property⟩).val.2.get (𝟙 m) u.val.val.2 h) :
    S.ι ≫ z = a := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
  apply Subtype.ext
  refine Prod.ext (valueEq d x) ?_
  change (fam z).app _ x.val = (fam a).app _ x
  rw [k]
  have eq : (b.app _ x.val).val = (edgeFam 1 p).app _ ((fam a).app _ x) :=
    congrArg Subtype.val (valueEq e.symm x)
  have hx := congrArg Family.x eq
  have hy := congrArg Family.y eq
  refine Family.ext hx hy ?_
  intro m f w u r
  let q : (R b S : SSet).obj m := ⟨elem b x.val f w u,S.map f x.property⟩
  have E : (fam a).app _ ((S : SSet).map f x) = ((fam a).app _ x).res f :=
    NatTrans.naturality_apply (fam a) f x
  have i : Input p (((fam a).app _ x).res f).x (𝟙 m) w := ⟨r.1,by rw [C.map_id]; exact r.2⟩
  have j : Input p ((fam a).app _ ((S : SSet).map f x)).x (𝟙 m) w := by rw [E]; exact i
  refine (l q j).trans ((Family.eq_get E _ w j i).trans ?_)
  dsimp [Family.res]; simp

def Lift : Prop :=
  ∀ (v : (R b S : SSet) ⟶ Tri C),
    v ≫ edgeRestriction C 2 = (R b S).ι ≫ input b →
    v ≫ edgeRestriction C 1 = (R b S).ι ≫ out b →
    v ≫ edgeRestriction C 0 = res b S ≫ a ≫ arrow p →
    ∃ (d : T ⟶ Arr C) (t : El b ⟶ Tri C),
      d ≫ src C = b ≫ left p ∧ d ≫ tgt C = b ≫ right p ∧
      S.ι ≫ d = a ≫ arrow p ∧
      t ≫ edgeRestriction C 2 = input b ∧ t ≫ edgeRestriction C 1 = out b ∧
      t ≫ edgeRestriction C 0 = π b ≫ d ∧ (R b S).ι ≫ t = v

include e in
lemma ofLift (l : Lift b S a) :
    ∃ z : T ⟶ (decorated p : SSet), z ≫ project p = b ∧ S.ι ≫ z = a := by
  obtain ⟨v,u,w,r,k⟩ := read b S a e
  obtain ⟨d,t,s,q,h,t₂,t₁,t₀,it⟩ := l v u w r
  obtain ⟨z,zp,zd,zt⟩ := recover b d t s q t₂ t₁ t₀
  exact ⟨z,zp,agree b S a e z t (by rw [zd,h]) zt
    (fun x m => (valueEq it x).trans (k x m))⟩
end Data
namespace Stage
open Data Mot.MappingCore
variable {p : Vertex C} {n m : SimplexCategoryᵒᵖ}

abbrev S (U : T.Subcomplex) := (∂Δ[1]).unionProd U
abbrev sub (U : T.Subcomplex) := Subcomplex.unionProd.ι₁ ∂Δ[1] U
def endAt (U : T.Subcomplex) (i : Fin 2) : T ⟶ (S U : SSet) :=
  MotKan.ins T i ≫ (β_ _ _).hom ≫ Subcomplex.unionProd.ι₂ ∂Δ[1] U

lemma subι (U : T.Subcomplex) : sub U ≫ (S U).ι = I ◁ U.ι := rfl
lemma endι (U : T.Subcomplex) (i : Fin 2) : endAt U i ≫ (S U).ι = atEnd i T := rfl
lemma subEnd (U : T.Subcomplex) (i : Fin 2) :
    atEnd i _ ≫ sub U = U.ι ≫ endAt U i := rfl
lemma endNat (i : Fin 2) (f : E ⟶ T) : atEnd i E ≫ (I ◁ f) = f ≫ atEnd i T := rfl

lemma test {U : T.Subcomplex} {a b : (S U : SSet) ⟶ C}
    (u : sub U ≫ a = sub U ≫ b) (s : endAt U 0 ≫ a = endAt U 0 ≫ b)
    (t : endAt U 1 ≫ a = endAt U 1 ≫ b) : a = b :=
  (Subcomplex.unionProd.isPushout ∂Δ[1] U).hom_ext u
    ((cancel_epi (β_ T bd).hom).mp (MotKan.both_ext s t))

lemma join (U : T.Subcomplex) (a : I ⊗ (U : SSet) ⟶ C) (x y : T ⟶ C)
    (l : atEnd 0 _ ≫ a = U.ι ≫ x) (r : atEnd 1 _ ≫ a = U.ι ≫ y) :
    ∃ b : (S U : SSet) ⟶ C, sub U ≫ b = a ∧ endAt U 0 ≫ b = x ∧ endAt U 1 ≫ b = y := by
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] U
  have e : (∂Δ[1].ι ▷ (U : SSet)) ≫ a = (bd ◁ U.ι) ≫ (β_ _ _).hom ≫ MotKan.both x y := by
    apply (cancel_epi (β_ (U : SSet) bd).hom).mp
    exact MotKan.both_ext l r
  let b := q.desc _ _ e
  have k : Subcomplex.unionProd.ι₂ ∂Δ[1] U ≫ b = (β_ _ _).hom ≫ MotKan.both x y := q.inr_desc _ _ _
  refine ⟨b,q.inl_desc _ _ _,?_,?_⟩ <;> unfold endAt <;> rw [Category.assoc,Category.assoc,k] <;> rfl

def high (n : SimplexCategoryᵒᵖ) (i : Fin 2) : I.{u}.obj n :=
  (SSet.const (X := 𝟙_ SSet) (stdSimplex.const 1 i _)).app n PUnit.unit

lemma highMap (i : Fin 2) (f : n ⟶ m) : I.map f (high n i) = high m i := by
  apply stdSimplex.ext; intro j; rfl

lemma highMem (i : Fin 2) : high.{u} n i ∈ (∂Δ[1]).obj n :=
  ((MotKan.ins (𝟙_ SSet.{u}) i).app n PUnit.unit).2.property

lemma onRim (x : I.obj n) (h : x ∈ (∂Δ[1]).obj _) : x = high n 0 ∨ x = high n 1 := by
  have aux : x = high n (MotKan.side ⟨x,h⟩) := by
    apply stdSimplex.ext; intro j; exact MotKan.side_eq ⟨x,h⟩ j
  rw [aux]
  generalize MotKan.side _ = i
  fin_cases i
  · exact .inl rfl
  · exact .inr rfl

def advance (T : SSet.{u}) : I ⊗ (I ⊗ T) ⟶ I ⊗ T :=
  CartesianMonoidalCategory.lift ((α_ I I T).inv ≫ fst _ _ ≫ expand 1) (snd _ _ ≫ snd _ _)

lemma advance0 (T : SSet.{u}) : atEnd 0 _ ≫ advance T = 𝟙 _ := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  refine Prod.ext ?_ rfl
  apply stdSimplex.ext; intro j; rfl
lemma advance1 (T : SSet.{u}) : atEnd 1 _ ≫ advance T = snd _ _ ≫ atEnd 1 T := rfl
lemma advSub (j : E ⟶ T) : (I ◁ (I ◁ j)) ≫ advance T = advance E ≫ (I ◁ j) := rfl
lemma advStart (T : SSet.{u}) : (I ◁ atEnd 0 T) ≫ advance T = 𝟙 _ := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  refine Prod.ext ?_ rfl
  apply stdSimplex.ext; intro j
  change (if stdSimplex.asOrderHom z.1 j = 0 then (0 : Fin 2) else Fin.last 1) = _
  change _ = stdSimplex.asOrderHom z.1 j
  exact (show ∀ i : Fin 2, (if i = 0 then 0 else Fin.last 1) = i from by decide) _

lemma advFinish (T : SSet.{u}) : (I ◁ atEnd 1 T) ≫ advance T = snd _ _ ≫ atEnd 1 T := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  refine Prod.ext ?_ rfl
  apply stdSimplex.ext; intro j
  change (if stdSimplex.asOrderHom z.1 j = 0 then (1 : Fin 2) else Fin.last 1) = 1
  split <;> rfl

variable (b : I ⊗ T ⟶ (output p : SSet))
abbrev time (z : (El b).obj n) := z.val.1.1
abbrev param (z : (El b).obj n) := z.val.1.2
abbrev Last (b : I ⊗ T ⟶ (output p : SSet)) : (El b).Subcomplex where
  obj n := {z | time b z = high n 1}
  map f := by
    intro z h
    change I.map f (time b z) = _
    rw [show time b z = _ from h,highMap]

lemma lastBase : (Last b).ι ≫ π b = (Last b).ι ≫ π b ≫ snd _ _ ≫ atEnd 1 T := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  exact Prod.ext z.property rfl

abbrev sweep : El b ⟶ Arr (I ⊗ T) := π b ≫ curry (advance T)
lemma sweepStart : sweep b ≫ src _ = π b := by
  rw [sweep,Category.assoc,src,Cylinder.alongEnd,advance0,Category.comp_id]
lemma sweepFinish : sweep b ≫ tgt _ = π b ≫ snd _ _ ≫ atEnd 1 T := by
  rw [sweep,Category.assoc,tgt,Cylinder.alongEnd,advance1]
lemma sweepLast : (Last b).ι ≫ sweep b = still ((Last b).ι ≫ π b) := by
  unfold sweep
  rw [← Category.assoc,lastBase]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry]
  change (I ◁ ((Last b).ι ≫ π b ≫ snd _ _)) ≫ (I ◁ atEnd 1 T) ≫ advance T = _
  rw [advFinish]; rfl

structure Flow where
  H : El b ⟶ Arr (El b)
  start : H ≫ src _ = 𝟙 _
  over : H ≫ act (π b) = sweep b
  fixed : (Last b).ι ≫ H = still (Last b).ι

lemma flow [C.Quasicategory] : Nonempty (Flow b) := by
  let j := (Last b).ι
  let q := b ≫ left p
  let w := still (j ≫ input b)
  have l : w ≫ act (src C) = j ≫ sweep b ≫ act (SSet.const p) := by
    unfold w j
    rw [stillPost,Category.assoc,(inputEnds b).1,← Category.assoc,sweepLast,stillPost,comp_const,comp_const]
  have r : w ≫ act (tgt C) = j ≫ sweep b ≫ act q := by
    unfold w j q
    rw [stillPost,Category.assoc,(inputEnds b).2,← Category.assoc _ (sweep b),sweepLast,stillPost,Category.assoc]
  obtain ⟨z,s,t,k,e⟩ := fillCol j (sweep b) p q (input b) w
    (by rw [src,ev,comp_const]; exact (inputEnds b).1)
    (by rw [src,ev,show sweep b ≫ evalAt _ 1 0 = _ from sweepStart b]; exact (inputEnds b).2)
    (stillEnd _ 0) l r
  obtain ⟨H,a,d⟩ := bundle (f := SSet.const p) (g := q) (sweep b) z s t
  change H ≫ act (π b) = _ at a
  change H ≫ act (input b) = _ at d
  refine ⟨H,?_,a,?_⟩
  · apply over_ext
    · change (H ≫ src _) ≫ π b = 𝟙 _ ≫ π b
      rw [src,← ev,a,Category.id_comp]; exact sweepStart b
    · change (H ≫ src _) ≫ input b = 𝟙 _ ≫ input b
      rw [src,← ev,d,Category.id_comp]; exact k
  · apply arrExt
    · change (_ ≫ H) ≫ act (π b) = _ ≫ act (π b)
      rw [Category.assoc,a,sweepLast,stillPost]
    · change (_ ≫ H) ≫ act (input b) = _ ≫ act (input b)
      rw [Category.assoc,d,stillPost]; exact e

variable {b} (F : Flow b)
lemma Flow.base (F : Flow b) :
    uncurry F.H ≫ π b = (I ◁ π b) ≫ advance T := by
  rw [← uncurry_natural_right]
  change uncurry (F.H ≫ act (π b)) = _
  rw [F.over,sweep,uncurry_natural_left,uncurry_curry]
lemma Flow.finish (F : Flow b) :
    (F.H ≫ tgt _) ≫ π b = π b ≫ snd _ _ ≫ atEnd 1 T := by
  rw [tgt,← ev,F.over]; exact sweepFinish b
lemma Flow.beg (F : Flow b) : atEnd 0 _ ≫ uncurry F.H = 𝟙 _ := by
  rw [end_uncurry]; exact F.start

variable (U : T.Subcomplex)
abbrev region (b : I ⊗ T ⟶ (output p : SSet)) (U : T.Subcomplex) := R b (S U)
def into {A B : SSet.{u}} (P : B.Subcomplex) (f : A ⟶ B) (h : ∀ {m} (z : A.obj m), f.app _ z ∈ P.obj _) : A ⟶ (P : SSet) where
  app m := ↾fun z => ⟨f.app _ z,h z⟩
  naturality n m i := by
    apply ConcreteCategory.hom_ext; intro z
    apply Subtype.ext; exact NatTrans.naturality_apply f i z

def Flow.finishIn (F : Flow b) (U : T.Subcomplex) : El b ⟶ (region b U : SSet) :=
  into _ (F.H ≫ tgt _) (by
    intro m z
    change ((F.H ≫ tgt _) ≫ π b).app _ z ∈ (S U).obj _
    rw [F.finish]
    exact (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr (highMem 1)))

lemma Flow.exit (F : Flow b) (U : T.Subcomplex) :
    F.finishIn U ≫ (region b U).ι = F.H ≫ tgt _ := rfl
lemma Flow.exitBase (F : Flow b) (U : T.Subcomplex) :
    F.finishIn U ≫ res b (S U) = π b ≫ snd _ _ ≫ endAt U 1 := by
  apply (cancel_mono (S U).ι).mp
  rw [Category.assoc,resEq,← Category.assoc,F.exit,F.finish,Category.assoc,Category.assoc,endι]

abbrev Stable (b : I ⊗ T ⟶ (output p : SSet)) (U : T.Subcomplex) : (El b).Subcomplex :=
  Last b ⊔ U.preimage (π b ≫ snd _ _)

def rest (b : I ⊗ T ⟶ (output p : SSet)) (U : T.Subcomplex) :
    (Stable b U : SSet) ⟶ (region b U : SSet) :=
  into _ (Stable b U).ι (by
    intro n z
    apply (Subcomplex.mem_unionProd_iff ∂Δ[1] U z.val.val.1).mpr
    rcases z.property with h|h
    · right; change time b z.val ∈ _
      rw [show time b z.val = high n 1 from h]; exact highMem _
    · exact .inl h)

lemma restι : rest b U ≫ (region b U).ι = (Stable b U).ι := rfl

def Flow.travel (F : Flow b) (U : T.Subcomplex) : I ⊗ (Stable b U : SSet) ⟶ (region b U : SSet) :=
  into _ ((I ◁ (Stable b U).ι) ≫ uncurry F.H) (by
    intro n z
    change (((I ◁ (Stable b U).ι) ≫ uncurry F.H) ≫ π b).app _ z ∈ (S U).obj _
    rw [Category.assoc,F.base]
    apply (Subcomplex.mem_unionProd_iff ∂Δ[1] U _).mpr
    rcases z.2.property with h|h
    · right
      change (expand 1).app _ (z.1,time b z.2.val) ∈ _
      rw [show time b z.2.val = high n 1 from h]
      have e : (expand 1).app _ (z.1,high n 1) = high n 1 := by
        apply stdSimplex.ext; intro j
        change (if stdSimplex.asOrderHom z.1 j = 0 then (1 : Fin 2) else Fin.last 1) = 1
        split <;> rfl
      rw [e]; exact highMem _
    · exact .inl h)

lemma Flow.travelι (F : Flow b) :
    F.travel U ≫ (region b U).ι = (I ◁ (Stable b U).ι) ≫ uncurry F.H := rfl

lemma Flow.depart (F : Flow b) :
    atEnd 0 _ ≫ F.travel U = rest b U := by
  apply (cancel_mono (region b U).ι).mp
  rw [Category.assoc,F.travelι,← Category.assoc,endNat,Category.assoc,F.beg,Category.comp_id,restι]

lemma Flow.arrive (F : Flow b) :
    atEnd 1 _ ≫ F.travel U = (Stable b U).ι ≫ F.finishIn U := by
  apply (cancel_mono (region b U).ι).mp
  rw [Category.assoc,F.travelι,← Category.assoc,endNat,Category.assoc,end_uncurry,Category.assoc _ (F.finishIn U),F.exit]

variable {x : Vertex C} (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x)

def startMap (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x) : mappingSpace p x ⊗ T ⟶ El b :=
  pack (snd _ _ ≫ atEnd 0 T) (fst _ _ ≫ forgetEndpoints p x)
    (by rw [(MappingUniversal.mem (fst _ _)).1,comp_const])
    (by rw [Category.assoc (snd _ _),xs,comp_const]; exact (MappingUniversal.mem (fst _ _)).2)

include xs
lemma startBase : startMap xs ≫ π b = snd _ _ ≫ atEnd 0 T := rfl
lemma startLeg : startMap xs ≫ input b = fst _ _ ≫ forgetEndpoints p x := rfl

def enter (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x) (U : T.Subcomplex) :
    mappingSpace p x ⊗ T ⟶ (region b U : SSet) :=
  into _ (startMap xs) (by intro m z; exact
    (Subcomplex.mem_unionProd_iff ∂Δ[1] U _).mpr (.inr (highMem 0)))
lemma enterι : enter xs U ≫ (region b U).ι = startMap xs := rfl
lemma enterRes : enter xs U ≫ res b (S U) = snd _ _ ≫ endAt U 0 := by
  apply (cancel_mono (S U).ι).mp
  rw [Category.assoc,resEq,← Category.assoc,enterι,startBase,Category.assoc,endι]

def shared (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x) (U : T.Subcomplex) :
    mappingSpace p x ⊗ (U : SSet) ⟶ (Stable b U : SSet) :=
  into _ ((mappingSpace p x ◁ U.ι) ≫ startMap xs) (by intro m z; exact .inr z.2.property)
lemma sharedι : shared xs U ≫ (Stable b U).ι = (mappingSpace p x ◁ U.ι) ≫ startMap xs := rfl
lemma sharedRest : shared xs U ≫ rest b U = (mappingSpace p x ◁ U.ι) ≫ enter xs U := rfl

def trace (F : Flow b) (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x) :
    mappingSpace p x ⊗ (I ⊗ T) ⟶ El b :=
  MotMappingPointwise.Family.inter _ _ _ ≫ (I ◁ startMap xs) ≫ uncurry F.H

lemma traceBase (F : Flow b) : trace F xs ≫ π b = snd _ _ := by
  unfold trace
  rw [Category.assoc,Category.assoc,F.base]
  change (snd _ _ ≫ (I ◁ atEnd 0 T)) ≫ advance T = _
  rw [Category.assoc,advStart,Category.comp_id]

lemma traceEnd (F : Flow b) (i : Fin 2) :
    (mappingSpace p x ◁ atEnd i T) ≫ trace F xs = startMap xs ≫ F.H ≫ evalAt _ 1 i := by
  rw [trace,← Category.assoc,Cylinder.interEnd,← Category.assoc,endNat,Category.assoc,end_uncurry]

lemma traceStart (F : Flow b) : (mappingSpace p x ◁ atEnd 0 T) ≫ trace F xs = startMap xs := by
  rw [traceEnd,show F.H ≫ evalAt _ 1 0 = 𝟙 _ from F.start,Category.comp_id]

def traceU (F : Flow b) (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x) (U : T.Subcomplex) :
    mappingSpace p x ⊗ (I ⊗ (U : SSet)) ⟶ (region b U : SSet) :=
  MotMappingPointwise.Family.inter _ _ _ ≫ (I ◁ shared xs U) ≫ F.travel U

lemma traceUι (F : Flow b) : traceU F xs U ≫ (region b U).ι =
    (mappingSpace p x ◁ (I ◁ U.ι)) ≫ trace F xs := rfl
lemma traceURes (F : Flow b) : traceU F xs U ≫ res b (S U) = snd _ _ ≫ sub U := by
  apply (cancel_mono (S U).ι).mp
  rw [Category.assoc,resEq,← Category.assoc,traceUι,Category.assoc,traceBase,
    Category.assoc,subι,whiskerLeft_snd]
end Stage

namespace Stage
open Data Mot.MappingCore
variable {p : Vertex C} {n m : SimplexCategoryᵒᵖ} {A B : SSet.{u}}

lemma pastePair (i : A ⟶ E) (j : B ⟶ E)
    (ia : ∀ m, Function.Injective (i.app m)) (ib : ∀ m, Function.Injective (j.app m))
    (cover : ∀ {m} (z : E.obj m), (∃ x, i.app _ x = z) ∨ ∃ y, j.app _ y = z)
    (a : A ⟶ D) (b : B ⟶ D)
    (agree : ∀ {m} (x : A.obj m) (y : B.obj m), i.app _ x = j.app _ y → a.app _ x = b.app _ y) :
    ∃ d : E ⟶ D, i ≫ d = a ∧ j ≫ d = b := by
  have aux (m) (z : E.obj m) : ∃ t : D.obj m, (∀ x, i.app _ x = z → t = a.app _ x) ∧
      (∀ y, j.app _ y = z → t = b.app _ y) := by
    rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,fun x' e => congrArg (a.app _) (ia _ e.symm),fun y e => agree x y e.symm⟩
    · exact ⟨_,fun x e => (agree x y e).symm,fun y' e => congrArg (b.app _) (ib _ e.symm)⟩
  choose f h using aux
  refine ⟨{app := fun m => ↾(f m), naturality := ?_},?_,?_⟩
  · intro n m g
    apply ConcreteCategory.hom_ext; intro z
    change f m (E.map g z) = D.map g (f n z)
    rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [(h n _).1 x rfl,← NatTrans.naturality_apply a]
      exact (h m _).1 _ (NatTrans.naturality_apply i g x)
    · rw [(h n _).2 y rfl,← NatTrans.naturality_apply b]
      exact (h m _).2 _ (NatTrans.naturality_apply j g y)
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; exact (h m _).1 x rfl
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; exact (h m _).2 y rfl

variable {b : I ⊗ T ⟶ (output p : SSet)} {x : Vertex C}
    (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x) (U : T.Subcomplex)
include xs

lemma cover (z : (region b U : SSet).obj m) :
    (∃ q, (enter xs U).app _ q = z) ∨ ∃ y, (rest b U).app _ y = z := by
  rcases (Subcomplex.mem_unionProd_iff ∂Δ[1] U z.val.val.1).mp z.property with h|h
  · exact .inr ⟨⟨z.val,.inr h⟩,rfl⟩
  rcases onRim z.val.val.1.1 h with l|l
  · left
    have e : (atEnd 0 T).app _ z.val.val.1.2 = z.val.val.1 := Prod.ext l.symm rfl
    have firstEq := congrArg Prod.fst z.val.property
    let a : (mappingSpace p x).obj m :=
      ⟨(PUnit.unit,z.val.val.2),Prod.ext firstEq (by
        have r := valueEq xs z.val.val.1.2
        change (b ≫ Data.left p).app _ ((atEnd 0 T).app _ z.val.val.1.2) = _ at r
        rw [e] at r
        exact r.symm.trans (congrArg Prod.snd z.val.property))⟩
    exact ⟨(a,z.val.val.1.2),Subtype.ext (Subtype.ext (Prod.ext e rfl))⟩
  · exact .inr ⟨⟨z.val,.inl l⟩,rfl⟩

lemma joint {a d : (region b U : SSet) ⟶ D}
    (l : enter xs U ≫ a = enter xs U ≫ d) (r : rest b U ≫ a = rest b U ≫ d) : a = d := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  rcases cover xs U z with ⟨q,rfl⟩|⟨y,rfl⟩
  · exact valueEq l q
  · exact valueEq r y

lemma jointI {a d : I ⊗ (region b U : SSet) ⟶ D}
    (l : (I ◁ enter xs U) ≫ a = (I ◁ enter xs U) ≫ d)
    (r : (I ◁ rest b U) ≫ a = (I ◁ rest b U) ≫ d) : a = d := by
  apply curry_injective
  apply joint xs U <;> rw [← curry_natural_left,← curry_natural_left]
  · rw [l]
  · rw [r]

lemma glue (a : mappingSpace p x ⊗ T ⟶ D) (d : (Stable b U : SSet) ⟶ D)
    (e : (mappingSpace p x ◁ U.ι) ≫ a = shared xs U ≫ d) :
    ∃ z : (region b U : SSet) ⟶ D, enter xs U ≫ z = a ∧ rest b U ≫ z = d := by
  apply pastePair _ _ _ _ (cover xs U)
  · intro m q y h
    have g : (startMap xs).app m q = y.val := congrArg Subtype.val h
    have t : q.2 ∈ U.obj _ := by
      rcases y.property with l|l
      · change time b y.val = high m 1 at l
        rw [← g] at l
        have k := congrArg (fun z => stdSimplex.asOrderHom z 0) l
        exact False.elim ((show (0 : Fin 2) ≠ 1 from by decide) k)
      · change param b y.val ∈ U.obj _ at l
        rw [← g] at l; exact l
    let q' : (mappingSpace p x ⊗ (U : SSet)).obj m := (q.1,⟨q.2,t⟩)
    exact (valueEq e q').trans (congrArg (d.app _) (Subtype.ext g))
  · intro m q y h
    have k : (startMap xs).app m q = (startMap xs).app m y := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (Prod.ext rfl
      (congrArg (fun t => t.val.2) k))) (congrArg (fun t => t.val.1.2) k)
  · intro m q y h; have k := congrArg Subtype.val h; exact Subtype.ext k

open MotMappingPointwise.Family (inter twice)
open Cylinder (interEnd interPre)

lemma glueI (a : mappingSpace p x ⊗ (I ⊗ T) ⟶ D) (d : I ⊗ (Stable b U : SSet) ⟶ D)
    (e : (mappingSpace p x ◁ (I ◁ U.ι)) ≫ a =
      inter _ _ _ ≫ (I ◁ shared xs U) ≫ d) :
    ∃ z : I ⊗ (region b U : SSet) ⟶ D, inter _ _ _ ≫ (I ◁ enter xs U) ≫ z = a ∧
      (I ◁ rest b U) ≫ z = d := by
  obtain ⟨z,l,r⟩ := glue xs U (curry (inter I _ _ ≫ a)) (curry d) (by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry,
      ← Category.assoc,show (I ◁ (mappingSpace p x ◁ U.ι)) ≫ inter I _ _ =
        inter I _ _ ≫ (mappingSpace p x ◁ (I ◁ U.ι)) from rfl,
      Category.assoc,e,← Category.assoc,twice,Category.id_comp])
  refine ⟨uncurry z,?_,?_⟩
  · rw [← uncurry_natural_left,l,uncurry_curry,← Category.assoc,twice,Category.id_comp]
  · rw [← uncurry_natural_left,r,uncurry_curry]

lemma jointSwap {a d : I ⊗ (region b U : SSet) ⟶ D}
    (l : inter _ _ _ ≫ (I ◁ enter xs U) ≫ a = inter _ _ _ ≫ (I ◁ enter xs U) ≫ d)
    (r : (I ◁ rest b U) ≫ a = (I ◁ rest b U) ≫ d) : a = d := by
  apply jointI xs U _ r
  have h := congrArg (inter I (mappingSpace p x) T ≫ ·) l
  rwa [← Category.assoc,twice,Category.id_comp,← Category.assoc,twice,Category.id_comp] at h

omit xs in
lemma vertices (z : Vertex (El b)) : z ∈ (region b U).obj _ := by
  apply (Subcomplex.mem_unionProd_iff ∂Δ[1] U z.val.1).mpr
  right; rw [boundary_obj_eq_univ 0 1]; trivial

omit xs in
lemma lastStable (n : ℕ) (z : (El b) _⦋n+1⦌) (h : z ∉ (region b U).obj _) :
    (SSet.yonedaEquiv.symm z).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _)) ∈ (Last b).obj _ := by
  have sur : Function.Surjective (stdSimplex.asOrderHom z.val.1.1) := by
    by_contra e
    exact h ((Subcomplex.mem_unionProd_iff ∂Δ[1] U z.val.1).mpr (.inr e))
  obtain ⟨i,e⟩ := sur 1
  apply stdSimplex.ext
  intro j
  have : j = 0 := by omega
  subst j
  exact le_antisymm (Fin.le_last _) (e ▸ (stdSimplex.asOrderHom z.val.1.1).monotone (Fin.le_last i))

omit xs in
lemma fixedEnd (F : Flow b) (a : (region b U : SSet) ⟶ D)
    (m : I ⊗ (region b U : SSet) ⟶ D)
    (mr : (I ◁ rest b U) ≫ m = F.travel U ≫ a)
    (z : Vertex (El b)) (h : z ∈ (Last b).obj _) :
    (curry m).app _ ⟨z,vertices U z⟩ = frozen Δ[1] ((F.finishIn U ≫ a).app _ z) := by
  let j : (Last b : SSet) ⟶ (Stable b U : SSet) := into _ (Last b).ι (fun z => .inl z.property)
  have k : j ≫ (Stable b U).ι = (Last b).ι := rfl
  have e : (I ◁ j) ≫ F.travel U = snd _ _ ≫ (Last b).ι ≫ F.finishIn U := by
    apply (cancel_mono (region b U).ι).mp
    rw [Category.assoc,F.travelι,← Category.assoc,← MonoidalCategory.whiskerLeft_comp,k,
      ← uncurry_natural_left,F.fixed,still,uncurry_curry,Category.assoc (snd _ _),
      Category.assoc (Last b).ι,F.exit,← Category.assoc (Last b).ι,F.fixed,tgt,stillEnd]
  have q : (j ≫ rest b U) ≫ curry m = still ((Last b).ι ≫ F.finishIn U ≫ a) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,MonoidalCategory.whiskerLeft_comp,Category.assoc,mr,
      ← Category.assoc,e,still,uncurry_curry]; simp only [Category.assoc]
  exact (valueEq q (⟨z,h⟩ : Vertex (Last b : SSet))).trans (stillVertex _ _)

lemma lift [C.Quasicategory] (F : Flow b)
    (u w d : El b ⟶ Arr C) (s : u ≫ src C = w ≫ src C)
    (t : w ≫ tgt C = d ≫ tgt C) (k : u ≫ tgt C = d ≫ src C)
    (a : (region b U : SSet) ⟶ Tri C)
    (a₂ : a ≫ edgeRestriction C 2 = (region b U).ι ≫ u)
    (a₁ : a ≫ edgeRestriction C 1 = (region b U).ι ≫ w)
    (a₀ : a ≫ edgeRestriction C 0 = (region b U).ι ≫ d)
    (v : mappingSpace p x ⊗ (I ⊗ T) ⟶ Tri C)
    (v₂ : v ≫ edgeRestriction C 2 = trace F xs ≫ u)
    (v₁ : v ≫ edgeRestriction C 1 = trace F xs ≫ w)
    (v₀ : v ≫ edgeRestriction C 0 = trace F xs ≫ d)
    (vS : (mappingSpace p x ◁ (I ◁ U.ι)) ≫ v = traceU F xs U ≫ a)
    (vL : (mappingSpace p x ◁ atEnd 0 T) ≫ v = enter xs U ≫ a)
    (vR : (mappingSpace p x ◁ atEnd 1 T) ≫ v = startMap xs ≫ F.finishIn U ≫ a) :
    ∃ z : El b ⟶ Tri C, z ≫ edgeRestriction C 2 = u ∧ z ≫ edgeRestriction C 1 = w ∧
      z ≫ edgeRestriction C 0 = d ∧ (region b U).ι ≫ z = a := by
  obtain ⟨m,ml,mr⟩ := glueI xs U v (F.travel U ≫ a) (by
    rw [vS,traceU,Category.assoc,Category.assoc])
  have face (i : Fin 3) (f : El b ⟶ Arr C)
      (ha : a ≫ edgeRestriction C i = (region b U).ι ≫ f)
      (hv : v ≫ edgeRestriction C i = trace F xs ≫ f) :
      m ≫ edgeRestriction C i = (I ◁ (region b U).ι) ≫ uncurry F.H ≫ f := by
    apply jointSwap xs U
    · rw [← Category.assoc,← Category.assoc,Category.assoc _ _ m,ml,hv,trace,
        ← Category.assoc (I ◁ enter xs U),← MonoidalCategory.whiskerLeft_comp,enterι]
      simp only [Category.assoc]
    · rw [← Category.assoc,mr,Category.assoc,ha,← Category.assoc,F.travelι,
        ← Category.assoc (I ◁ rest b U),← MonoidalCategory.whiskerLeft_comp,restι,Category.assoc]
  have mL (i : Fin 2) : enter xs U ≫ atEnd i _ ≫ m = (mappingSpace p x ◁ atEnd i T) ≫ v := by
    rw [← ml,← Category.assoc (mappingSpace p x ◁ atEnd i T),interEnd,← Category.assoc (atEnd i _),endNat,Category.assoc]
  have mR (i : Fin 2) : rest b U ≫ atEnd i _ ≫ m = (atEnd i _ ≫ F.travel U) ≫ a := by
    rw [← Category.assoc,← endNat,Category.assoc,mr,Category.assoc]
  apply Transport.liftRim u w d s t k (region b U) a F.H F.start (F.finishIn U) (F.exit U).symm m
    (face 2 _ a₂ v₂) (face 1 _ a₁ v₁) (face 0 _ a₀ v₀) _ _ (vertices U)
  · intro n z h; exact fixedEnd U F a m mr _ (lastStable U n z h)
  · apply joint xs U
    · rw [mL,vL]
    · rw [mR,F.depart]
  · apply joint xs U
    · rw [mL,vR,← Category.assoc (enter xs U),enterι]
    · rw [mR,F.arrive,← Category.assoc (rest b U),restι,Category.assoc]
end Stage
namespace Stage
open Data Mot.MappingCore
variable {p : Vertex C} {b : I ⊗ T ⟶ (output p : SSet)} {x : Vertex C}
    (xs : atEnd 0 T ≫ b ≫ Data.left p = SSet.const x) (U : T.Subcomplex)
include xs

lemma traceExit (F : Flow b) :
    (mappingSpace p x ◁ atEnd 1 T) ≫ trace F xs =
      startMap xs ≫ F.finishIn U ≫ (region b U).ι := by
  rw [traceEnd,F.exit]

lemma traceUStart (F : Flow b) :
    (mappingSpace p x ◁ atEnd 0 _) ≫ traceU F xs U = (mappingSpace p x ◁ U.ι) ≫ enter xs U := by
  apply (cancel_mono (region b U).ι).mp
  rw [Category.assoc,traceUι,Category.assoc _ (enter xs U),enterι,← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp,endNat,MonoidalCategory.whiskerLeft_comp,
    Category.assoc,traceStart]

lemma traceUFinish (F : Flow b) :
    (mappingSpace p x ◁ atEnd 1 _) ≫ traceU F xs U =
      (mappingSpace p x ◁ U.ι) ≫ startMap xs ≫ F.finishIn U := by
  apply (cancel_mono (region b U).ι).mp
  rw [Category.assoc,traceUι,← Category.assoc,← MonoidalCategory.whiskerLeft_comp,endNat,
    MonoidalCategory.whiskerLeft_comp,Category.assoc,traceEnd,
    Category.assoc _ (startMap xs ≫ _),Category.assoc,F.exit]

lemma exitRes (F : Flow b) :
    (startMap xs ≫ F.finishIn U) ≫ res b (S U) = snd _ _ ≫ endAt U 1 := by
  rw [Category.assoc,F.exitBase,← Category.assoc,startBase,Category.assoc]
  rfl

set_option maxHeartbeats 800000 in
lemma solve [C.Quasicategory] (r z : Vertex C)
    (hc : ∀ q, Contractible (mappingSpace (Action.pointedColimit p x) q))
    (xt : atEnd 1 T ≫ b ≫ Data.left p = SSet.const r)
    (yt : atEnd 1 T ≫ b ≫ Data.right p = SSet.const z)
    (a : (S U : SSet) ⟶ (decorated p : SSet)) (ha : a ≫ project p = (S U).ι ≫ b) :
    Data.Lift b (S U) a := by
  intro v vu vw vd
  obtain ⟨F⟩ := flow b
  let d := a ≫ arrow p
  have ds : d ≫ src C = (S U).ι ≫ b ≫ Data.left p := by
    unfold d; rw [(endsArrow a).1,← Category.assoc,ha,Category.assoc]
  have dt : d ≫ tgt C = (S U).ι ≫ b ≫ Data.right p := by
    unfold d; rw [(endsArrow a).2,← Category.assoc,ha,Category.assoc]
  let L := enter xs U
  let M := startMap xs ≫ F.finishIn U
  let N := traceU F xs U
  let W := trace F xs
  have Lι : L ≫ (region b U).ι = (mappingSpace p x ◁ atEnd 0 T) ≫ W := by
    unfold L W; rw [traceStart,enterι]
  have Mι : M ≫ (region b U).ι = (mappingSpace p x ◁ atEnd 1 T) ≫ W :=
    (traceExit xs U F).symm
  have Nι : N ≫ (region b U).ι = (mappingSpace p x ◁ (I ◁ U.ι)) ≫ W := traceUι U xs F
  have onSide {J : SSet.{u}} (i : J ⟶ (region b U : SSet))
      (j : J ⟶ mappingSpace p x ⊗ (I ⊗ T)) (h : i ≫ (region b U).ι = j ≫ W) :
      (i ≫ v) ≫ edgeRestriction C 2 = j ≫ W ≫ input b ∧
      (i ≫ v) ≫ edgeRestriction C 1 = j ≫ W ≫ out b := by
    constructor
    · rw [Category.assoc,vu,← Category.assoc,h,Category.assoc]
    · rw [Category.assoc,vw,← Category.assoc,h,Category.assoc]
  have onArrow {J : SSet.{u}} (i : mappingSpace p x ⊗ J ⟶ (region b U : SSet))
      (j : J ⟶ (S U : SSet)) (h : i ≫ res b (S U) = snd _ _ ≫ j) :
      (i ≫ v) ≫ edgeRestriction C 0 = snd _ _ ≫ j ≫ d := by
    rw [Category.assoc,vd,← Category.assoc,h,Category.assoc]
  obtain ⟨D,V,s,t,l,m,i,j,k,n,o,q,g⟩ := Cylinder.specialize p x r z hc U
    (b ≫ Data.left p) (b ≫ Data.right p) (endAt U 0 ≫ d) (endAt U 1 ≫ d)
    xs xt yt (by rw [Category.assoc,ds,← Category.assoc,endι,xs])
    (by rw [Category.assoc,dt,← Category.assoc,endι])
    (by rw [Category.assoc,ds,← Category.assoc,endι,xt])
    (by rw [Category.assoc,dt,← Category.assoc,endι,yt])
    (W ≫ input b) (W ≫ out b)
    (by rw [Category.assoc,(inputEnds b).1,comp_const])
    (by unfold W; rw [Category.assoc,(inputEnds b).2,← Category.assoc,traceBase])
    (by rw [Category.assoc,(outEnds b).1,comp_const])
    (by unfold W; rw [Category.assoc,(outEnds b).2,← Category.assoc,traceBase])
    (L ≫ v) (M ≫ v) (onSide L _ Lι).1
    (by unfold L; rw [Category.assoc,vu,← Category.assoc,enterι,startLeg])
    (onSide L _ Lι).2 (onArrow L _ (enterRes U xs))
    (onSide M _ Mι).1 (onSide M _ Mι).2 (onArrow M _ (exitRes xs U F))
    (sub U ≫ d) (N ≫ v)
    (by rw [Category.assoc,ds,← Category.assoc,subι])
    (by rw [Category.assoc,dt,← Category.assoc,subι])
    (by rw [← Category.assoc,subEnd,Category.assoc])
    (by rw [← Category.assoc,subEnd,Category.assoc])
    (by unfold N; rw [← Category.assoc,traceUStart,Category.assoc])
    (by unfold N; rw [← Category.assoc,traceUFinish,Category.assoc])
    (onSide N _ Nι).1 (onSide N _ Nι).2 (onArrow N _ (traceURes U xs F))
  have hD : (S U).ι ≫ D = d := by
    apply test
    · rw [← Category.assoc,subι,q]
    · rw [← Category.assoc,endι,l]
    · rw [← Category.assoc,endι,m]
  have h₀ : v ≫ edgeRestriction C 0 = (region b U).ι ≫ π b ≫ D := by
    rw [← Category.assoc (region b U).ι,← resEq,Category.assoc,hD]; exact vd
  obtain ⟨Z,Z₂,Z₁,Z₀,Zv⟩ := Stage.lift xs U F (input b) (out b) (π b ≫ D)
    ((inputEnds b).1.trans (outEnds b).1.symm)
    (by rw [Category.assoc,t,(outEnds b).2])
    (by rw [Category.assoc,s,(inputEnds b).2])
    v vu vw h₀ V k n (by rw [← Category.assoc,traceBase,o]) g i j
  exact ⟨D,Z,s,t,hD,Z₂,Z₁,Z₀,Zv⟩
end Stage

open Mot.MappingCore
open Stage

/-- Relative edge lifting for the classifier. The initial point comparison
controls the prism over the source, and the flow extends it over all elements. -/
theorem projectLocal (p : Vertex Spaces.{u}) (hp : Diagram.objectSpace p = 𝟙_ SSet)
    (x y : Vertex (decorated p : SSet)) : Local (project p) x y := by
  intro T U a b s t l r h
  let X := (project p).app _ x
  let Y := (project p).app _ y
  have bs : atEnd 0 T ≫ uncurry b = SSet.const X := by rw [end_uncurry]; exact l
  have bt : atEnd 1 T ≫ uncurry b = SSet.const Y := by rw [end_uncurry]; exact r
  obtain ⟨q,qa,qx,qy⟩ := Stage.join U (uncurry a) (SSet.const x) (SSet.const y)
    (by rw [end_uncurry,comp_const]; exact s) (by rw [end_uncurry,comp_const]; exact t)
  have e : q ≫ project p = (Stage.S U).ι ≫ uncurry b := by
    apply Stage.test
    · rw [← Category.assoc,qa,← Category.assoc,subι,← uncurry_natural_left,← uncurry_natural_right]
      exact congrArg uncurry h
    · rw [← Category.assoc,qx,← Category.assoc,endι,bs,const_comp]
    · rw [← Category.assoc,qy,← Category.assoc,endι,bt,const_comp]
  have := MotMapping.spaces.{u}.1
  have hx : atEnd 0 T ≫ uncurry b ≫ Data.left p = SSet.const X.val.x := by
    rw [← Category.assoc,bs,const_comp]; rfl
  have hy : atEnd 1 T ≫ uncurry b ≫ Data.left p = SSet.const Y.val.x := by
    rw [← Category.assoc,bt,const_comp]; rfl
  have hz : atEnd 1 T ≫ uncurry b ≫ Data.right p = SSet.const Y.val.y := by
    rw [← Category.assoc,bt,const_comp]; rfl
  obtain ⟨z,zp,zq⟩ := Data.ofLift (uncurry b) (Stage.S U) q e
    (Stage.solve hx U _ _ (Action.initialPoint p hp X.val.x) hy hz q e)
  refine ⟨curry z,?_,?_,?_,?_⟩
  · rw [src,Cylinder.alongEnd,← endι U,Category.assoc,zq,qx]
  · rw [tgt,Cylinder.alongEnd,← endι U,Category.assoc,zq,qy]
  · rw [← curry_natural_left,← subι,Category.assoc,zq,qa,curry_uncurry]
  · rw [← Cylinder.alongPost,zp,curry_uncurry]

end GeoVolumeTwo.MotYoneda.Pointed.Classifier
