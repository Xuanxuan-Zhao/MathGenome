import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredBoundaryExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredTails
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotFilteredLimits.Boundary
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet MotMappingPointwise Border
open Pointwise (flip)
variable {A B C D T U : SSet.{u}}

/-- Compose over a specified base triangle, keeping a prescribed composite on U. -/
lemma relCompose [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (j : U ⟶ T) [Mono j] (a b : T ⟶ Arr C) (v : U ⟶ Tri C) (w : T ⟶ Tri D)
    (h : a ≫ tgt C = b ≫ src C)
    (va : v ≫ edgeRestriction _ 2 = j ≫ a) (vb : v ≫ edgeRestriction _ 0 = j ≫ b)
    (wa : w ≫ edgeRestriction _ 2 = a ≫ act p) (wb : w ≫ edgeRestriction _ 0 = b ≫ act p)
    (vw : v ≫ (ihom Δ[2]).map p = j ≫ w) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction _ 2 = a ∧ z ≫ edgeRestriction _ 0 = b ∧
      j ≫ z = v ∧ z ≫ (ihom Δ[2]).map p = w := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let π : Mapping T C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping U C := q.fst
  let g : q.pt ⟶ Mapping T D := q.snd
  have hπ : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have l : π ≫ f = (pre j).app C := q.π_fst
  have r : π ≫ g = (ihom T).map p := q.π_snd
  let x := (flip U C 2).symm v
  let y := (flip T D 2).symm w
  have comm : yonedaEquiv.symm x ≫ (ihom U).map p = yonedaEquiv.symm y ≫ (pre j).app D := by
    apply yonedaEquiv.injective
    unfold x y
    rw [yonedaEquiv_comp,yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      ← flip_map,pre_flip,vw]
  let d := q.isPullback.lift _ _ comm
  have df : d ≫ f = yonedaEquiv.symm x := q.isPullback.lift_fst _ _ _
  have dg : d ≫ g = yonedaEquiv.symm y := q.isPullback.lift_snd _ _ _
  have side (i : Fin 3) (e : T ⟶ Arr C) (u : v ≫ edgeRestriction _ i = j ≫ e)
      (t : w ≫ edgeRestriction _ i = e ≫ act p) :
      π.app _ ((flip T C 1).symm e) = q.pt.δ i (yonedaEquiv d) := by
    apply yonedaEquiv.symm.injective
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [← yonedaEquiv_symm_comp,Category.assoc,l,yonedaEquiv_symm_comp,yonedaEquiv_symm_comp,δ_naturality_apply,
        ← SSet.yonedaEquiv_comp,df,Equiv.apply_symm_apply,pre_flip]
      unfold x
      rw [face_flip,u]
    · change _ ≫ g = _ ≫ g
      rw [← yonedaEquiv_symm_comp,Category.assoc,r,yonedaEquiv_symm_comp,yonedaEquiv_symm_comp,δ_naturality_apply,
        ← SSet.yonedaEquiv_comp,dg,Equiv.apply_symm_apply,← flip_map]
      unfold y
      rw [face_flip,t]
  obtain ⟨z,zb,za,zd⟩ := lift21 π (yonedaEquiv d) _ _
    ((endpoint_iff a b 0 1).mpr h).symm (side 0 b vb wb) (side 2 a va wa)
  refine ⟨flip T C 2 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,za]
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,zb]
  · rw [← flip_pre,← l,NatTrans.comp_app,types_comp_apply,zd,← SSet.yonedaEquiv_comp,df,
      Equiv.apply_symm_apply]; exact Equiv.apply_symm_apply _ _
  · apply (Pointwise.flip _ _ 2).symm.injective
    rw [flip_map,Equiv.symm_apply_apply,← r,NatTrans.comp_app,types_comp_apply,zd,
      ← SSet.yonedaEquiv_comp,dg,Equiv.apply_symm_apply]

open SSet.HomotopyCategory Pointwise.Dec

private lemma leftInvIso {E : Type*} [Category* E] {x y : E} {f : x ⟶ y} {g : y ⟶ x} (k : f ≫ g = 𝟙 _) (h : IsIso g) : IsIso f := by
  rw [IsIso.eq_inv_of_inv_hom_id k]
  infer_instance

/-- Lifting last 2-horns suffices to reflect equivalences. Lift a left inverse,
then do the same for that inverse. -/
lemma reflectGood [D.Quasicategory] (p : C ⟶ D) (l : Over p (n := 0) 2)
    {e : C _⦋1⦌} (h : Good (p.app _ e)) : Good e := by
  have split {x y : Vertex C} (a : Edge x y) (ha : Good (p.app _ a.edge)) :
      ∃ d : Edge y x, homMk d ≫ homMk a = 𝟙 _ := by
    obtain ⟨R,_,u,v,_⟩ := makeInverse ha
    let b := C.σ 0 (C.δ 0 a.edge)
    let s : Fin 3 → C _⦋1⦌ := ![a.edge,b,a.edge]
    obtain ⟨t,w,_⟩ := l s (D.δ 0 R) (by
      intro j k hj hk r
      fin_cases j <;> fin_cases k <;> first | contradiction | exact (δ_comp_σ_self_apply 0 _).symm)
      (by
        intro j hj
        fin_cases j
        · exact u.symm
        · change p.app _ (C.σ 0 (C.δ 0 a.edge)) = D.δ 1 (D.δ 0 R)
          rw [σ_naturality_apply,δ_naturality_apply,v]
        · contradiction)
    have t0 : C.δ 0 t = a.edge := w 0 (by decide)
    have t1 : C.δ 1 t = C.σ 0 y := by rw [← a.tgt_eq]; exact w 1 (by decide)
    let d := Edge.mk (C.δ 2 t) (x₀ := y) (x₁ := x)
      ((δ_comp_δ_apply (i := 1) (j := 1) (by decide) t).trans (by
        change C.δ 1 (C.δ 1 t) = y; rw [t1]; exact δ_comp_σ_succ_apply 0 _))
      ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).trans (by
        change C.δ 1 (C.δ 0 t) = x; rw [t0,a.src_eq]))
    refine ⟨d,?_⟩
    rw [← homMk_id]
    exact homMk_comp_homMk (Edge.CompStruct.mk t rfl t0 t1)
  obtain ⟨d,k⟩ := split (Edge.mk' e) h
  have hd : Good (p.app _ d.edge) := by
    change Good (d.map p).edge
    rw [good_iff,← mapHomotopyCategory_map_homMk]
    have hi : IsIso ((mapHomotopyCategory p).map (homMk (Edge.mk' e))) := by
      rw [mapHomotopyCategory_map_homMk]; exact (good_iff ((Edge.mk' e).map p)).mp h
    have he := congrArg (mapHomotopyCategory p).map k
    rw [Functor.map_comp,CategoryTheory.Functor.map_id] at he
    exact leftInvIso he hi
  obtain ⟨a,g⟩ := split d hd
  have w : homMk a = homMk (Edge.mk' e) := by
    rw [← Category.comp_id (homMk a),← k,← Category.assoc,g,Category.id_comp]
  exact ⟨homMk d,by rw [← w,g],k⟩

/-- Keep the final vertex fixed by passing to upper décalage. The outer
3-horn becomes a relative outer 2-horn over the last face and the base simplex. -/
lemma lift30 [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (y : D _⦋3⦌) (a b c : C _⦋2⦌)
    (ab : C.δ 1 a = C.δ 1 b) (ac : C.δ 2 a = C.δ 1 c)
    (bc : C.δ 2 b = C.δ 2 c) (h : Good (C.δ 2 c))
    (pa : p.app _ a = D.δ 1 y) (pb : p.app _ b = D.δ 2 y) (pc : p.app _ c = D.δ 3 y) :
    ∃ z : C _⦋3⦌, C.δ 1 z = a ∧ C.δ 2 z = b ∧ C.δ 3 z = c ∧ p.app _ z = y := by
  let t : (fiberProduct p (drop D)) _⦋2⦌ := ⟨(c,y),pc⟩
  have hb : Good (C := dec C) b := reflectGood (drop C) (dropOver (by decide))
    (show Good (C.δ 2 b) by rw [bc]; exact h)
  obtain ⟨z,u,v,w⟩ := relativeTwo (relative p) b a hb ((face C 1 a).trans (ab.trans (face C 1 b).symm)) t
    (Subtype.ext (Prod.ext bc.symm ((face D 2 y).trans pb.symm)))
    (Subtype.ext (Prod.ext ac.symm ((face D 1 y).trans pa.symm)))
  exact ⟨z,(face C 1 z).symm.trans v,(face C 2 z).symm.trans u,
    congrArg (fun r => r.val.1) w,congrArg (fun r => r.val.2) w⟩

open Square Pointwise.Prism
abbrev Tet (C : SSet.{u}) := Mapping Δ[3] C
abbrev face3 (C : SSet.{u}) (i : Fin 4) : Tet C ⟶ Tri C :=
  (pre (stdSimplex.δ i)).app C

lemma flip3 (x : T ⟶ Tet C) (i : Fin 4) :
    (Mapping T C).δ i ((flip T C 3).symm x) = (flip T C 2).symm (x ≫ face3 C i) := by
  apply (Pointwise.flip _ _ 2).injective
  rw [flip_face,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma horn0 [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (a1 a2 a3 : T ⟶ Tri C)
    (h12 : a1 ≫ edgeRestriction C 1 = a2 ≫ edgeRestriction C 1)
    (h13 : a1 ≫ edgeRestriction C 2 = a3 ≫ edgeRestriction C 1)
    (h23 : a2 ≫ edgeRestriction C 2 = a3 ≫ edgeRestriction C 2)
    (hg : Good ((flip T C 1).symm (a3 ≫ edgeRestriction C 2)))
    (e1 : j ≫ a1 = v ≫ face3 C 1)
    (e2 : j ≫ a2 = v ≫ face3 C 2)
    (e3 : j ≫ a3 = v ≫ face3 C 3)
    : ∃ z : T ⟶ Tet C, z ≫ face3 C 1 = a1 ∧ z ≫ face3 C 2 = a2 ∧ z ≫ face3 C 3 = a3 ∧ j ≫ z = v := by
  obtain ⟨z,z1,z2,z3,w⟩ := lift30 ((pre j).app C) ((flip U C 3).symm v)
    ((flip T C 2).symm a1)
    ((flip T C 2).symm a2)
    ((flip T C 2).symm a3)
    (by rw [face_flip,face_flip,h12])
    (by rw [face_flip,face_flip,h13])
    (by rw [face_flip,face_flip,h23])
    (by rw [face_flip]; exact hg)
    (by rw [pre_flip,flip3,e1])
    (by rw [pre_flip,flip3,e2])
    (by rw [pre_flip,flip3,e3])
  refine ⟨flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z1]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z2]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z3]
  · rw [← flip_pre,w,Equiv.apply_symm_apply]

lemma horn1 [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (a0 a2 a3 : T ⟶ Tri C)
    (h02 : a0 ≫ edgeRestriction C 1 = a2 ≫ edgeRestriction C 0)
    (h03 : a0 ≫ edgeRestriction C 2 = a3 ≫ edgeRestriction C 0)
    (h23 : a2 ≫ edgeRestriction C 2 = a3 ≫ edgeRestriction C 2)
    (e0 : j ≫ a0 = v ≫ face3 C 0)
    (e2 : j ≫ a2 = v ≫ face3 C 2)
    (e3 : j ≫ a3 = v ≫ face3 C 3)
    : ∃ z : T ⟶ Tet C, z ≫ face3 C 0 = a0 ∧ z ≫ face3 C 2 = a2 ∧ z ≫ face3 C 3 = a3 ∧ j ≫ z = v := by
  obtain ⟨z,z0,z2,z3,w⟩ := lift31 ((pre j).app C) ((flip U C 3).symm v)
    ((flip T C 2).symm a0)
    ((flip T C 2).symm a2)
    ((flip T C 2).symm a3)
    (by rw [face_flip,face_flip,h02])
    (by rw [face_flip,face_flip,h03])
    (by rw [face_flip,face_flip,h23])
    (by rw [pre_flip,flip3,e0])
    (by rw [pre_flip,flip3,e2])
    (by rw [pre_flip,flip3,e3])
  refine ⟨flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z0]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z2]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z3]
  · rw [← flip_pre,w,Equiv.apply_symm_apply]

lemma horn2 [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (a0 a1 a3 : T ⟶ Tri C)
    (h01 : a0 ≫ edgeRestriction C 0 = a1 ≫ edgeRestriction C 0)
    (h03 : a0 ≫ edgeRestriction C 2 = a3 ≫ edgeRestriction C 0)
    (h13 : a1 ≫ edgeRestriction C 2 = a3 ≫ edgeRestriction C 1)
    (e0 : j ≫ a0 = v ≫ face3 C 0)
    (e1 : j ≫ a1 = v ≫ face3 C 1)
    (e3 : j ≫ a3 = v ≫ face3 C 3)
    : ∃ z : T ⟶ Tet C, z ≫ face3 C 0 = a0 ∧ z ≫ face3 C 1 = a1 ∧ z ≫ face3 C 3 = a3 ∧ j ≫ z = v := by
  obtain ⟨z,z0,z1,z3,w⟩ := lift32 ((pre j).app C) ((flip U C 3).symm v)
    ((flip T C 2).symm a0)
    ((flip T C 2).symm a1)
    ((flip T C 2).symm a3)
    (by rw [face_flip,face_flip,h01])
    (by rw [face_flip,face_flip,h03])
    (by rw [face_flip,face_flip,h13])
    (by rw [pre_flip,flip3,e0])
    (by rw [pre_flip,flip3,e1])
    (by rw [pre_flip,flip3,e3])
  refine ⟨flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z0]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z1]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [← flip3,Equiv.symm_apply_apply,z3]
  · rw [← flip_pre,w,Equiv.apply_symm_apply]

lemma dd01 (z : T ⟶ Tet C) :
    (z ≫ face3 C 1) ≫ edgeRestriction C 0 = (z ≫ face3 C 0) ≫ edgeRestriction C 0 := by
  apply (Pointwise.flip _ _ 1).symm.injective
  rw [← face_flip,← face_flip,← flip3,← flip3]
  exact δ_comp_δ_apply (i := 0) (j := 0) (by decide) _

lemma dd02 (z : T ⟶ Tet C) :
    (z ≫ face3 C 2) ≫ edgeRestriction C 0 = (z ≫ face3 C 0) ≫ edgeRestriction C 1 := by
  apply (Pointwise.flip _ _ 1).symm.injective
  rw [← face_flip,← face_flip,← flip3,← flip3]
  exact δ_comp_δ_apply (i := 0) (j := 1) (by decide) _

lemma dd03 (z : T ⟶ Tet C) :
    (z ≫ face3 C 3) ≫ edgeRestriction C 0 = (z ≫ face3 C 0) ≫ edgeRestriction C 2 := by
  apply (Pointwise.flip _ _ 1).symm.injective
  rw [← face_flip,← face_flip,← flip3,← flip3]
  exact δ_comp_δ_apply (i := 0) (j := 2) (by decide) _

lemma dd12 (z : T ⟶ Tet C) :
    (z ≫ face3 C 2) ≫ edgeRestriction C 1 = (z ≫ face3 C 1) ≫ edgeRestriction C 1 := by
  apply (Pointwise.flip _ _ 1).symm.injective
  rw [← face_flip,← face_flip,← flip3,← flip3]
  exact δ_comp_δ_apply (i := 1) (j := 1) (by decide) _

lemma dd13 (z : T ⟶ Tet C) :
    (z ≫ face3 C 3) ≫ edgeRestriction C 1 = (z ≫ face3 C 1) ≫ edgeRestriction C 2 := by
  apply (Pointwise.flip _ _ 1).symm.injective
  rw [← face_flip,← face_flip,← flip3,← flip3]
  exact δ_comp_δ_apply (i := 1) (j := 2) (by decide) _

lemma dd23 (z : T ⟶ Tet C) :
    (z ≫ face3 C 3) ≫ edgeRestriction C 2 = (z ≫ face3 C 2) ≫ edgeRestriction C 2 := by
  apply (Pointwise.flip _ _ 1).symm.injective
  rw [← face_flip,← face_flip,← flip3,← flip3]
  exact δ_comp_δ_apply (i := 2) (j := 2) (by decide) _

def cell (x : T ⟶ Tri (Arr C)) (i : Fin 3) : T ⟶ Tet C :=
  curry ((piece i ▷ T) ≫ (α_ Δ[1] Δ[2] T).hom ≫ uncurry (uncurry x))

lemma cellFace (x : T ⟶ Tri (Arr C)) (i : Fin 3) (k : Fin 4) :
    uncurry (cell x i ≫ face3 C k) =
      ((stdSimplex.δ k ≫ piece i) ▷ T) ≫ (α_ Δ[1] Δ[2] T).hom ≫ uncurry (uncurry x) := by
  rw [cell,face3,uncurry_pre_app,uncurry_curry,← Category.assoc]
  rfl

lemma cellSide (x : T ⟶ Tri (Arr C)) (i : Fin 3) (k : Fin 4) (l : Fin 3) (r : Fin 2)
    (h : stdSimplex.δ k ≫ piece.{u} i = piece r ≫ (Δ[1] ◁ stdSimplex.δ l)) :
    cell x i ≫ face3 C k = tri (x ≫ edgeRestriction _ l) r := by
  apply uncurry_injective
  rw [cellFace,h,tri,uncurry_curry,raw,edgeRestriction,uncurry_pre_app,uncurry_natural_left]
  rfl

lemma cellJoin (x : T ⟶ Tri (Arr C)) (i k : Fin 3) (l : Fin 4)
    (h : stdSimplex.δ l ≫ piece.{u} i = stdSimplex.δ l ≫ piece k) :
    cell x i ≫ face3 C l = cell x k ≫ face3 C l := by
  apply uncurry_injective
  rw [cellFace,cellFace,h]

lemma cellEnd (x : T ⟶ Tri (Arr C)) (i : Fin 3) (k : Fin 4) (l : Fin 2)
    (h : stdSimplex.δ k ≫ piece.{u} i = atEnd l Δ[2]) :
    cell x i ≫ face3 C k = x ≫ (ihom Δ[2]).map (evalAt C 1 l) := by
  apply uncurry_injective
  rw [cellFace,h,uncurry_natural_right,← end_uncurry]
  rfl

local macro "prism_eq" : tactic => `(tactic|
  (apply SSet.yonedaEquiv.injective
   apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide))

/-- Relative version of the prism argument in HTT 2.4.7.10 for a 2-horn.
The end triangles are l and r. Fill the first tetrahedron over r, choose
the shared triangle with liftLeft, then fill both remaining tetrahedra
using the equivalence at the source. Only the missing square is needed. -/
lemma transportSquare [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (e g : T ⟶ Arr (Arr C)) (l r : T ⟶ Tri C) (v : U ⟶ Tri (Arr C))
    (s : e ≫ src _ = g ≫ src _)
    (h : Good ((flip T C 1).symm (e ≫ act (src C))))
    (l2 : l ≫ edgeRestriction _ 2 = e ≫ act (src C))
    (l1 : l ≫ edgeRestriction _ 1 = g ≫ act (src C))
    (r2 : r ≫ edgeRestriction _ 2 = e ≫ act (tgt C))
    (r1 : r ≫ edgeRestriction _ 1 = g ≫ act (tgt C))
    (ve : v ≫ edgeRestriction _ 2 = j ≫ e)
    (vg : v ≫ edgeRestriction _ 1 = j ≫ g)
    (vl : v ≫ (ihom Δ[2]).map (src C) = j ≫ l)
    (vr : v ≫ (ihom Δ[2]).map (tgt C) = j ≫ r) :
    ∃ w : T ⟶ Arr (Arr C), w ≫ src _ = e ≫ tgt _ ∧ w ≫ tgt _ = g ≫ tgt _ ∧
      w ≫ act (src C) = l ≫ edgeRestriction _ 0 ∧
      w ≫ act (tgt C) = r ≫ edgeRestriction _ 0 ∧ j ≫ w = v ≫ edgeRestriction _ 0 := by
  have side (i : Fin 3) (k : Fin 4) (m : Fin 3) (n : Fin 2) (a : T ⟶ Arr (Arr C))
      (u : v ≫ edgeRestriction _ m = j ≫ a)
      (d : stdSimplex.δ k ≫ piece.{u} i = piece n ≫ (Δ[1] ◁ stdSimplex.δ m)) :
      j ≫ tri a n = cell v i ≫ face3 C k := by rw [cellSide v i k m n d,u,triPre]
  obtain ⟨a,a0,a2,a3,ja⟩ := horn1 j (cell v 0) r (tri g 0) (tri e 0)
    (by rw [r1,right]) (by rw [r2,right]) (by rw [bottom,bottom,s])
    (vr.symm.trans (cellEnd v 0 0 1 (by prism_eq)).symm)
    (side 0 2 1 0 g vg (by prism_eq)) (side 0 3 2 0 e ve (by prism_eq))
  have k1 : j ≫ (a ≫ face3 C 1) = cell v 1 ≫ face3 C 1 := by
    rw [← Category.assoc,ja,cellJoin v 0 1 1 (by prism_eq)]
  have k3 := side 1 3 2 1 e ve (by prism_eq)
  have ea : (a ≫ face3 C 1) ≫ edgeRestriction C 2 = tri e 1 ≫ edgeRestriction C 1 := by
    rw [← dd13,a3,seam]
  obtain ⟨b,b2,b1,jb⟩ := liftLeft j (e ≫ act (src C))
    ((a ≫ face3 C 1) ≫ edgeRestriction C 1) (cell v 1 ≫ face3 C 2)
    (by rw [(faceEnds _).1,ea,(faceEnds _).1,left]) h
    (by rw [← dd23,← k3,Category.assoc,left])
    (by rw [dd12,← k1,Category.assoc])
  obtain ⟨d,d1,d2,d3,jd⟩ := horn0 j (cell v 1) (a ≫ face3 C 1) b (tri e 1)
    b1.symm ea (by rw [b2,left]) (by rw [left]; exact h) k1 jb k3
  obtain ⟨f,f1,f2,f3,jf⟩ := horn0 j (cell v 2) (tri g 1) b l
    (by rw [b1,← dd12,a2,seam]) (by rw [left,l1]) (by rw [b2,l2])
    (by rw [l2]; exact h) (side 2 1 1 1 g vg (by prism_eq))
    (by rw [jb,cellJoin v 1 2 2 (by prism_eq)])
    (vl.symm.trans (cellEnd v 2 3 0 (by prism_eq)).symm)
  obtain ⟨w,w0,w1⟩ := Square.glue (d ≫ face3 C 0) (f ≫ face3 C 0)
    (by rw [← dd02,← dd02,d2,f2])
  refine ⟨w,by rw [← bottom,w0,← dd03,d3,top],by rw [← top,w1,← dd01,f1,top],
    by rw [← left,w1,← dd03,f3],by rw [← right,w0,← dd01,d1,dd01,a0],?_⟩
  apply Square.ext
  · rw [triPre,w0,← Category.assoc,jd,cellSide v 1 0 0 0 (by prism_eq)]
  · rw [triPre,w1,← Category.assoc,jf,cellSide v 2 0 0 1 (by prism_eq)]

abbrev triMap (p : C ⟶ D) := (ihom Δ[2]).map p

lemma triEdge (z : T ⟶ Tri C) (p : C ⟶ D) (i : Fin 3) :
    (z ≫ triMap p) ≫ edgeRestriction _ i = (z ≫ edgeRestriction _ i) ≫ act p := by
  apply uncurry_injective
  rw [triMap,edgeRestriction,uncurry_pre_app,uncurry_natural_right,act,
    uncurry_natural_right,edgeRestriction,uncurry_pre_app,Category.assoc]

lemma triComp (z : T ⟶ Tri C) (p : C ⟶ D) (q : D ⟶ A) :
    (z ≫ triMap p) ≫ triMap q = z ≫ triMap (p ≫ q) := by
  rw [Category.assoc,triMap,triMap,triMap,Functor.map_comp]

open Frame
lemma transportFrame [A.Quasicategory] [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (f : A ⟶ C) (e g : T ⟶ Arr (Frame 1 f)) (r : T ⟶ Tri C)
    (v : U ⟶ Tri (Frame 1 f))
    (s : e ≫ src _ = g ≫ src _)
    (h : Good ((flip T A 1).symm (e ≫ act tip)))
    (r2 : r ≫ edgeRestriction _ 2 = e ≫ act proj)
    (r1 : r ≫ edgeRestriction _ 1 = g ≫ act proj)
    (ve : v ≫ edgeRestriction _ 2 = j ≫ e)
    (vg : v ≫ edgeRestriction _ 1 = j ≫ g)
    (vr : v ≫ triMap proj = j ≫ r) :
    ∃ w : T ⟶ Arr (Frame 1 f), w ≫ src _ = e ≫ tgt _ ∧ w ≫ tgt _ = g ≫ tgt _ ∧
      w ≫ act proj = r ≫ edgeRestriction _ 0 ∧ j ≫ w = v ≫ edgeRestriction _ 0 := by
  obtain ⟨l,l2,l1,jl⟩ := liftLeft j (e ≫ act tip) (g ≫ act tip) (v ≫ triMap tip)
    (by rw [src,ev,ev,s]) h (by rw [triEdge,ve,Category.assoc])
    (by rw [triEdge,vg,Category.assoc])
  have hs : line (i := 1) (g := f) ≫ src C = tip ≫ f := (sides (𝟙 (Frame 1 f))).2.trans (by simp)
  have ht : line (i := 1) (g := f) ≫ tgt C = proj := (sides (𝟙 (Frame 1 f))).1.trans (by simp)
  obtain ⟨w,ws,wt,wl,wr,jw⟩ := transportSquare j (e ≫ act line) (g ≫ act line)
    (l ≫ triMap f) r (v ≫ triMap line)
    (by rw [src,ev,ev,s])
    (by rw [actComp,hs,← actComp,act,flip_map]; exact good_map _ h)
    (by rw [triEdge,l2,actComp,actComp,hs])
    (by rw [triEdge,l1,actComp,actComp,hs])
    (by rw [r2,actComp,ht]) (by rw [r1,actComp,ht])
    (by rw [triEdge,ve,Category.assoc]) (by rw [triEdge,vg,Category.assoc])
    (by rw [triComp,hs,← triComp,← jl,Category.assoc])
    (by rw [triComp,ht,vr])
  rw [triEdge] at wl
  obtain ⟨a,ap,atip,al⟩ := arrowMake 1 f _ _ w wr wl
  refine ⟨a,?_,?_,ap,?_⟩
  · apply Frame.ext
    · rw [src,tgt,← ev,← ev,ap,← r2]; exact (faceEnds r).2.2.symm
    · rw [src,tgt,← ev,← ev,atip,← l2]; exact (faceEnds l).2.2.symm
    · rw [src,tgt,← ev,← ev,al,ws]
  · apply Frame.ext
    · rw [tgt,← ev,← ev,ap,← r1]; exact (faceEnds r).2.1.symm
    · rw [tgt,← ev,← ev,atip,← l1]; exact (faceEnds l).2.1.symm
    · rw [tgt,← ev,← ev,al,wt]
  · apply Frame.arrowExt
    · rw [Category.assoc,ap,← Category.assoc,← vr,triEdge]
    · rw [Category.assoc,atip,← Category.assoc,jl,triEdge]
    · rw [Category.assoc,al,jw,triEdge]

lemma degStill (e : T ⟶ Arr C) (i : Fin 2) :
    deg i e ≫ edgeRestriction C (sideIndex i) = still (e ≫ evalAt C 1 i) := by
  have w : stdSimplex.δ (sideIndex i) ≫ stdSimplex.σ.{u} i =
      SSet.const (stdSimplex.const 1 i _) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  rw [degFace,w,still,uncurry_curry,← end_uncurry]
  rfl

/-- Insert the boundary arrow b before t. The triangle v records its
composite with the long edge. A tetrahedron over a degeneracy of the
base triangle reassociates this composite through the middle vertex. -/
lemma glueBoundary [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (t : T ⟶ Tri C) (b : T ⟶ Arr C) (v : T ⟶ Tri C)
    (v0 : v ≫ edgeRestriction _ 0 = t ≫ edgeRestriction _ 1)
    (v2 : v ≫ edgeRestriction _ 2 = b)
    (vp : v ≫ triMap p = deg 0 ((t ≫ edgeRestriction _ 1) ≫ act p)) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction _ 0 = t ≫ edgeRestriction _ 0 ∧
      z ≫ edgeRestriction _ 1 = v ≫ edgeRestriction _ 1 ∧
      z ≫ triMap p = t ≫ triMap p ∧
      (z ≫ edgeRestriction _ 2) ≫ src C = b ≫ src C := by
  let q := (ihom T).map p
  have : InnerFibration q := by infer_instance
  let x := (flip T D 2).symm (t ≫ triMap p)
  have k : b ≫ tgt C = (t ≫ edgeRestriction _ 2) ≫ src C := by
    rw [← v2,(faceEnds v).2.2,v0,(faceEnds t).1]
  have bp : b ≫ act p = deg 0 ((t ≫ edgeRestriction _ 2) ≫ act p) ≫ edgeRestriction D 2 := by
    rw [← v2,← triEdge,vp,show (2 : Fin 3) = sideIndex 0 from rfl,degStill,degStill,ev,ev,
      (faceEnds t).1]; rfl
  obtain ⟨a,a0,a2,pa⟩ := lift21 q ((flip T D 2).symm (deg 0 ((t ≫ edgeRestriction _ 2) ≫ act p)))
    ((flip T C 1).symm (t ≫ edgeRestriction _ 2)) ((flip T C 1).symm b)
    ((endpoint_iff b _ 0 1).mpr k).symm
    (by unfold q; rw [← flip_map,face_flip,degId 0 _ 0 (.inl rfl)])
    (by unfold q; rw [← flip_map,face_flip,bp])
  obtain ⟨d,d0,d2,d3,pd⟩ := lift31 q ((Mapping T D).σ 0 x)
    ((flip T C 2).symm t) ((flip T C 2).symm v) a
    (by rw [face_flip,face_flip,v0]) (by rw [face_flip,a0]) (by rw [face_flip,v2,a2])
    (by unfold q x; rw [← flip_map]; exact (δ_comp_σ_self_apply 0 _).symm)
    (by
      unfold q x
      rw [← flip_map,vp,flipDeg]
      exact (by rw [show (Mapping T D).δ 2 ((Mapping T D).σ 0 _) =
          (Mapping T D).σ 0 ((Mapping T D).δ 1 ((flip T D 2).symm (t ≫ triMap p))) from
            δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _,face_flip,triEdge]))
    (by
      unfold x
      rw [pa,flipDeg,show (Mapping T D).δ 3 ((Mapping T D).σ 0 _) =
          (Mapping T D).σ 0 ((Mapping T D).δ 2 ((flip T D 2).symm (t ≫ triMap p))) from
            δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) _,face_flip,triEdge])
  let z := flip T C 3 d
  have z0 : z ≫ face3 C 0 = t := by
    apply (Pointwise.flip _ _ 2).symm.injective
    unfold z; rw [← flip3,Equiv.symm_apply_apply,d0]
  have z2 : z ≫ face3 C 2 = v := by
    apply (Pointwise.flip _ _ 2).symm.injective
    unfold z; rw [← flip3,Equiv.symm_apply_apply,d2]
  refine ⟨z ≫ face3 C 1,by rw [dd01,z0],by rw [← dd12,z2],?_,?_⟩
  · apply (Pointwise.flip _ _ 2).symm.injective
    unfold z
    rw [flip_map,← flip3,Equiv.symm_apply_apply,δ_naturality_apply]
    change (Mapping T D).δ 1 (q.app _ d) = x
    rw [pd]; exact δ_comp_σ_succ_apply 0 _
  · rw [← (faceEnds _).1,← dd12,z2,(faceEnds v).1,v2]

/-- Extend the first leg using locality at the middle vertex. Relative
composition then extends the original long edge over the same base. -/
lemma viaLocal [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (U : T.Subcomplex) (t : T ⟶ Tri C) (v : (U : SSet) ⟶ Tri C)
    (x y : Vertex C) (h : Local p x y)
    (s : (v ≫ edgeRestriction _ 2) ≫ src C = SSet.const x)
    (m : (t ≫ edgeRestriction _ 2) ≫ tgt C = SSet.const y)
    (l : ((t ≫ edgeRestriction _ 2) ≫ act p) ≫ src D = SSet.const (p.app _ x))
    (v0 : v ≫ edgeRestriction _ 0 = U.ι ≫ t ≫ edgeRestriction _ 1)
    (vp : v ≫ triMap p = deg 0 (U.ι ≫ (t ≫ edgeRestriction _ 1) ≫ act p)) :
    ∃ a : T ⟶ Arr C, U.ι ≫ a = v ≫ edgeRestriction _ 1 ∧
      a ≫ src C = SSet.const x ∧ a ≫ tgt C = (t ≫ edgeRestriction _ 1) ≫ tgt C ∧
      a ≫ act p = (t ≫ edgeRestriction _ 1) ≫ act p := by
  obtain ⟨z,z0,z1,zp,zs⟩ := glueBoundary p (U.ι ≫ t) _ v (by rw [v0,Category.assoc]) rfl
    (by simp only [vp,Category.assoc])
  have ze : z ≫ edgeRestriction _ 0 = U.ι ≫ t ≫ edgeRestriction _ 0 := by rw [z0,Category.assoc]
  obtain ⟨b,bs,bt,jb,bp⟩ := h U (z ≫ edgeRestriction _ 2) ((t ≫ edgeRestriction _ 2) ≫ act p)
    (zs.trans s) (by rw [(faceEnds z).2.2,ze,Category.assoc,← (faceEnds t).2.2,m,comp_const])
    l (by rw [tgt,ev,m,const_comp])
    (by rw [← triEdge,zp,Category.assoc,← triEdge,Category.assoc,Category.assoc])
  obtain ⟨d,d2,d0,jd,dp⟩ := relCompose p U.ι b (t ≫ edgeRestriction _ 0) z (t ≫ triMap p)
    (by rw [bt,← m,(faceEnds t).2.2]) jb.symm ze
    (by rw [triEdge,bp]) (triEdge _ _ _) (by rw [zp,Category.assoc])
  exact ⟨d ≫ edgeRestriction _ 1,by rw [← Category.assoc,jd,z1],
    by rw [(faceEnds d).1,d2,bs],by rw [(faceEnds d).2.1,d0,(faceEnds t).2.1],
    by rw [← triEdge,dp,triEdge]⟩

variable {J K L : SSet.{u}}

abbrev Total (J C : SSet.{u}) := Frame 1 (diagonal J C)
abbrev obj (F : J ⟶ C) : cones F ⟶ C := base _ _
abbrev legsOf (F : J ⟶ C) : cones F ⟶ Arr (Mapping J C) := leg _ _

lemma fixedEq (F : J ⟶ C) : fixedDiagram F = SSet.const (Named F) := (constName C F).symm

def embed (F : J ⟶ C) : cones F ⟶ Total J C :=
  pack (f := snd _ _ ≫ diagonal J C) (g := fst _ _)
    (CartesianMonoidalCategory.lift (obj F ≫ fixedDiagram F) (obj F)) (legsOf F)
    (by rw [← Category.assoc,lift_snd]; exact (endsOf (𝟙 (Mot.cones F))).1)
    (by rw [lift_fst]; exact (endsOf (𝟙 (Mot.cones F))).2)

lemma embBase (F : J ⟶ C) : embed F ≫ proj = SSet.const (Named F) := by change obj F ≫ fixedDiagram F = _; rw [fixedEq,comp_const]

lemma embInj (F : J ⟶ C) {a b : T ⟶ cones F} (h : a ≫ embed F = b ≫ embed F) : a = b :=
  over_ext (congrArg (· ≫ tip) h) (congrArg (· ≫ line) h)

lemma unembed (F : J ⟶ C) (a : T ⟶ Total J C) (h : a ≫ proj = SSet.const (Named F)) :
    ∃ b : T ⟶ cones F, b ≫ embed F = a := by
  have l : (a ≫ line) ≫ src _ = (a ≫ tip) ≫ diagonal J C := (sides a).2
  have r : (a ≫ line) ≫ tgt _ = (a ≫ tip) ≫ fixedDiagram F := by
    rw [fixedEq,comp_const,← h]; exact (sides a).1
  refine ⟨(show T ⟶ Mot.cones F from pack _ _ l r),Frame.ext ?_ rfl rfl⟩
  rw [Category.assoc,embBase,comp_const,h]

lemma localLimit [C.Quasicategory] (F : J ⟶ C) (c : Vertex (cones F)) (h : IsLimit F c)
    (x : Vertex (Total J C)) : Local proj x ((embed F).app _ c) := by
  apply localOfUniversal
  have e : proj.app _ ((embed F).app _ c) = Named F := by
    change (embed F ≫ proj).app _ c = _
    rw [embBase,constVertex]
  have transfer (g k : C ⟶ Mapping J C) (u : Vertex (paths (diagonal J C) g))
      (v : Vertex (paths (diagonal J C) k)) (w : g = k) (r : u.val = v.val)
      (hu : Universal 1 u) : Universal 1 v := by
    subst k
    rwa [← Subtype.ext r]
  exact transfer (fixedDiagram F) (SSet.const (proj.app _ ((embed F).app _ c))) c
    (pin ((embed F).app _ c)) (by rw [e,fixedEq]) rfl h

/-- Apply a parameterized functor to a cone, retaining its varying base diagram. -/
def action (F : J ⟶ C) (p : C ⟶ Mapping K D) : cones F ⟶ Mapping K (Total J D) :=
  curry (Family.model (i := 1) (f := F ≫ p) (mapCone F p)).choose

lemma actionSpec (F : J ⟶ C) (p : C ⟶ Mapping K D) :
    Family.Models (i := 1) (f := F ≫ p) (mapCone F p) (uncurry (action F p)) := by
  rw [action,uncurry_curry]
  exact (Family.model _).choose_spec

lemma actionTip (F : J ⟶ C) (p : C ⟶ Mapping K D) :
    action F p ≫ (ihom K).map tip = obj F ≫ p := by
  apply uncurry_injective
  rw [uncurry_natural_right,(actionSpec F p).obj]
  rfl

lemma actionBase (F : J ⟶ C) (p : C ⟶ Mapping K D) :
    action F p ≫ (ihom K).map proj = SSet.const (Named (Family.turn (F ≫ p))) := by
  apply uncurry_injective
  rw [uncurry_natural_right,(actionSpec F p).base,constName,name,uncurry_natural_left,uncurry_curry]
  rfl

lemma actionLine (F : J ⟶ C) (p : C ⟶ Mapping K D) :
    uncurry (action F p) ≫ line = Family.crossLeg (legsOf F ≫ act ((ihom J).map p)) :=
  (actionSpec F p).line

lemma actionAt (F : J ⟶ C) (p : C ⟶ Mapping K D) (k : Vertex K) :
    action F p ≫ evaluate _ k = mapCone F (p ≫ evaluate _ k) ≫ embed _ := by
  apply Frame.ext
  · rw [← Family.atK,Category.assoc,(actionSpec F p).base,← Category.assoc,Family.insert,
      lift_fst,const_comp,Family.turnAt,Category.assoc,Category.assoc,embBase,comp_const]
  · rw [← Family.atK,Category.assoc,(actionSpec F p).obj,Family.atK]
    rfl

  · rw [← Family.atK,Category.assoc,actionLine,Family.atLeg,actComp,← CategoryTheory.Functor.map_comp]
    rfl

lemma actionVertex (F : J ⟶ C) (p : C ⟶ Mapping K D) (k : Vertex K) (q : C ⟶ D)
    (h : p ≫ evaluate D k = q) : action F p ≫ evaluate _ k = mapCone F q ≫ embed _ := by
  subst q; exact actionAt _ _ _

lemma actionRestrict (F : J ⟶ C) (p : C ⟶ Mapping K D) (i : L ⟶ K) :
    action F p ≫ (pre i).app _ = action F (p ≫ (pre i).app _) := by
  apply uncurry_injective
  rw [uncurry_pre_app]
  apply Frame.ext
  · rw [Category.assoc,(actionSpec F p).base,(actionSpec F _).base]
    apply uncurry_injective
    simp only [Family.turn,uncurry_natural_left,uncurry_curry,← Category.assoc F p]
    rfl
  · rw [Category.assoc,(actionSpec F p).obj,(actionSpec F _).obj]
    change (i ▷ _) ≫ uncurry (obj F ≫ p) = uncurry (obj F ≫ p ≫ (pre i).app D)
    rw [← Category.assoc,uncurry_pre_app]
  · rw [Category.assoc,actionLine,actionLine]
    apply uncurry_injective
    rw [Family.crossLeg,Family.crossLeg,uncurry_natural_left,uncurry_curry,uncurry_curry]
    apply uncurry_injective
    simp only [Family.cross,act,uncurry_natural_right]
    simp only [uncurry_natural_left,uncurry_curry]
    rfl

lemma actionPost (F : J ⟶ C) (p : C ⟶ A) (q : A ⟶ Mapping K D) :
    action F (p ≫ q) = mapCone F p ≫ action (F ≫ p) q := by
  apply uncurry_injective
  rw [uncurry_natural_left]
  apply Frame.ext
  · rw [(actionSpec F _).base,Category.assoc,(actionSpec _ q).base,Category.assoc F]; rfl
  · rw [(actionSpec F _).obj,Category.assoc,(actionSpec _ q).obj,← uncurry_natural_left]; rfl
  · rw [actionLine,Category.assoc,actionLine,← Family.legPre]
    congr 1

lemma actionEnd (F : J ⟶ C) (p : C ⟶ Mapping Δ[1] D) (i : Fin 2) (q : C ⟶ D)
    (h : p ≫ evalAt D 1 i = q) : action F p ≫ evalAt _ 1 i = mapCone F q ≫ embed _ :=
  actionVertex F p (stdSimplex.const 1 i _) q h

lemma actionStart (F : J ⟶ C) (p : C ⟶ Arr C) (h : p ≫ src C = 𝟙 _) :
    action F p ≫ src _ = embed F := by
  rw [src,actionEnd F p 0 _ h]
  apply Frame.ext
  · rw [Category.assoc,embBase,comp_const,embBase,Category.comp_id]
  · change obj F ≫ 𝟙 C = obj F
    rw [Category.comp_id]
  · change legsOf F ≫ act ((ihom J).map (𝟙 C)) = legsOf F
    rw [act,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id]

def naturalSquare (d : A ⟶ Arr C) (b : T ⟶ Arr A) :=
  curry (Border.swap (b ≫ act d))

lemma squareEnd (d : A ⟶ Arr C) (b : T ⟶ Arr A) (i : Fin 2) :
    naturalSquare d b ≫ evalAt _ 1 i = b ≫ act (d ≫ evalAt _ 1 i) := by
  apply uncurry_injective
  rw [naturalSquare,← end_uncurry,uncurry_curry,Border.swap,uncurry_natural_left,uncurry_curry,
    act,uncurry_natural_right,act,uncurry_natural_right,← end_uncurry]
  rw [uncurry_natural_left]
  rfl

lemma squareSide (d : A ⟶ Arr C) (b : T ⟶ Arr A) (i : Fin 2) :
    naturalSquare d b ≫ act (evalAt _ 1 i) = (b ≫ evalAt _ 1 i) ≫ d := by
  apply uncurry_injective
  rw [naturalSquare,act,uncurry_natural_right,uncurry_curry,swapEnd,ev]

lemma squareProj (d : A ⟶ Arr C) (b : T ⟶ Arr A) (p : C ⟶ D) (x : Vertex (Arr D))
    (h : d ≫ act p = SSet.const x) (i : Fin 2) :
    tri (naturalSquare d b) i ≫ triMap p = deg i (SSet.const x) := by
  apply uncurry_injective
  rw [triMap,uncurry_natural_right,tri,uncurry_curry,raw,naturalSquare,uncurry_curry,
    Category.assoc,Category.assoc,← uncurry_natural_right,← swapRight,actComp,h,
    deg,uncurry_curry]
  rw [Border.swap,uncurry_curry,act,uncurry_natural_right,comp_const,← SSet.comp_const (snd Δ[1] T) x,
      uncurry_natural_left]
  rfl

lemma middle (t : T ⟶ Tri C) :
    (t ≫ edgeRestriction _ 2) ≫ tgt _ = t ≫ evalAt _ 2 1 := by
  rw [tgt,← end_uncurry,edgeRestriction,uncurry_pre_app,← Category.assoc]
  have e : atEnd 1 T ≫ (stdSimplex.δ 2 ▷ T) = Family.insert
      (K := (Δ[2] : SSet.{u})) (stdSimplex.const 2 1 _) T := by
    rw [atEnd,Family.insert]
    ext n x
    · apply stdSimplex.ext; intro i; rfl
    · rfl
  erw [e,Family.atK]

/-- The two triangles of the naturality square play different roles.
The first gives the boundary composite into the final cone, extended by
viaLocal. The second prescribes its factorization through the image of a. -/
lemma extendAlong [C.Quasicategory] (F : J ⟶ C) (c a : Vertex (cones F))
    (Q : C ⟶ C) (δ : C ⟶ Arr C) (s : δ ≫ src _ = 𝟙 _) (r : δ ≫ tgt _ = Q)
    (U : T.Subcomplex) (b : (U : SSet) ⟶ Arr (cones F))
    (bs : b ≫ src _ = SSet.const a) (bt : b ≫ tgt _ = SSet.const c)
    (t : T ⟶ Tri (Total J C))
    (t1 : t ≫ edgeRestriction _ 1 = SSet.const c ≫ action F δ)
    (y : Vertex (Total J C)) (ty : t ≫ evalAt _ 2 1 = SSet.const y)
    (hy : Local proj ((embed F).app _ a) y)
    (ha : Good ((flip T C 1).symm (SSet.const a.val.1 ≫ δ))) :
    let q := mapCone F Q
    ∃ B : T ⟶ Arr (cones (F ≫ Q)), B ≫ src _ = SSet.const (q.app _ a) ∧
      B ≫ tgt _ = SSet.const (q.app _ c) ∧ U.ι ≫ B = b ≫ act q := by
  let p : Total J C ⟶ Mapping J C := proj
  let d := action F δ
  let w := naturalSquare d b
  let x := Named (Family.turn (F ≫ δ))
  let e : T ⟶ Arr (Total J C) := SSet.const a ≫ d
  have ds : d ≫ src _ = embed F := actionStart F δ s
  have dt : d ≫ tgt _ = mapCone F Q ≫ embed _ := actionEnd F δ 1 Q r
  have dp : d ≫ act p = SSet.const x := actionBase F δ
  have es : e ≫ src _ = SSet.const ((embed F).app _ a) := by
    unfold e; rw [Category.assoc,ds,const_comp]
  have ep : e ≫ act p = SSet.const x := by unfold e; rw [Category.assoc,dp,comp_const]
  have tp : (t ≫ edgeRestriction _ 1) ≫ act p = SSet.const x := by
    rw [t1,Category.assoc,actionBase,comp_const]
  have : InnerFibration p := Frame.inner _ _
  obtain ⟨g,jg,gs,gt,gp⟩ := viaLocal p U t (tri w 0) _ _ hy
    (by rw [bottom]; unfold w; rw [src,squareEnd,show d ≫ evalAt _ 1 0 = _ from ds,
        ev,bs,const_comp])
    (by rw [middle,ty])
    (by
      rw [src,ev,← (faceEnds t).1,t1,Category.assoc (SSet.const c),actionStart F δ s,
        Category.assoc,← const_comp,← const_comp,Category.assoc]
      unfold p; rw [embBase,comp_const,comp_const])
    (by rw [right]; unfold w; rw [tgt,squareSide,bt,t1,← Category.assoc,comp_const])
    (by rw [tp,comp_const]; exact squareProj d b p x dp 0)
  have eg : Good ((flip T C 1).symm (e ≫ act tip)) := by
    unfold e d
    rw [Category.assoc,actionTip,← Category.assoc,const_comp]
    exact ha
  obtain ⟨z,zs,zt,zp,jz⟩ := transportFrame U.ι (diagonal J C) e g (deg 1 (SSet.const x))
    (tri w 1) (es.trans gs.symm) eg
    ((degId 1 _ 2 (.inr rfl)).trans ep.symm)
    ((degId 1 _ 1 (.inl rfl)).trans (gp.trans tp).symm)
    (by rw [left]; unfold w e; rw [src,squareSide,bs,← Category.assoc,comp_const])
    ((seam w).symm.trans jg.symm) (squareProj d b p x dp 1)
  have e1 : e ≫ tgt _ = SSet.const a ≫ mapCone F Q ≫ embed _ := by
    unfold e; rw [Category.assoc,dt]
  have g1 : g ≫ tgt _ = SSet.const c ≫ mapCone F Q ≫ embed _ := by
    rw [gt,t1,Category.assoc]; exact congrArg (SSet.const c ≫ ·) dt
  have xp : SSet.const (X := T) x ≫ tgt _ = SSet.const (Named (F ≫ Q)) := by
    rw [← ep,tgt,ev,e1,Category.assoc,Category.assoc,embBase,comp_const,comp_const]
  have over : uncurry z ≫ proj = SSet.const (Named (F ≫ Q)) := by
    rw [← uncurry_natural_right]
    change uncurry (z ≫ act proj) = _
    rw [zp,show (0 : Fin 3) = sideIndex 1 from rfl,degStill,
      show SSet.const (X := T) x ≫ evalAt _ 1 1 = _ from xp,still,uncurry_curry,comp_const]
  obtain ⟨B,hB⟩ := unembed _ _ over
  have k : curry B ≫ act (embed _) = z := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,hB]
  refine ⟨curry B,embInj _ ?_,embInj _ ?_,uncurry_injective (embInj _ ?_)⟩
  · rw [src,← ev,k,zs,e1,← Category.assoc,const_comp]
  · rw [tgt,← ev,k,zt,g1,← Category.assoc,const_comp]
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    apply congrArg uncurry
    change (U.ι ≫ curry B) ≫ act (embed _) = (b ≫ act _) ≫ act (embed _)
    rw [Category.assoc,k,jz,top,actComp,← dt]; exact squareEnd _ _ _

def SingletonSpace (X : Space.{u}) := ∀ n, Nonempty (X.val.obj n) ∧ Subsingleton (X.val.obj n)

lemma pointSimplex {n : SimplexCategory} (x y : CoherentSimplex KanComplex.{u} false n)
    (h : x.ob = y.ob) (s : ∀ i, SingletonSpace (x.ob i)) : x = y := by
  cases x with
  | mk ob act inv nat unit comp =>
    cases y with
    | mk ob' act' inv' nat' unit' comp' =>
      change ob = ob' at h
      subst ob'
      apply CoherentSimplex.ext_act
      · rfl
      apply heq_of_eq
      funext i j m f a
      ext k z
      exact (s j k).2.elim _ _

def points {n : SimplexCategory} (X : Mot.Index n → Space.{u}) (s : ∀ i, SingletonSpace (X i)) :
    CoherentSimplex KanComplex.{u} false n where
  ob := X
  act _ j _ _ _ :=
    { app := fun n => ↾fun _ => (s j n).1.some
      naturality := by intro m l f; ext z; exact (s j l).2.elim _ _ }
  inv _ _ _ _ _ h := by contradiction
  natural _ j _ _ _ _ _ _ := by ext n z; exact (s j n).2.elim _ _
  unit i _ _ _ _ _ := (s i _).2.elim _ _
  comp _ _ i _ _ _ _ _ _ _ _ _ := (s i _).2.elim _ _

lemma pointSplit {x y : Vertex Spaces.{u}} (e : Edge x y)
    (s : SingletonSpace (x.ob 0)) (t : SingletonSpace (y.ob 0)) :
    ∃ d : Edge y x, homMk e ≫ homMk d = 𝟙 _ := by
  let X : Mot.Index ⦋2⦌ → Space.{u} := ![x.ob 0,y.ob 0,x.ob 0]
  have h : ∀ i, SingletonSpace (X i) := by
    intro i; change Fin 3 at i; fin_cases i
    · exact s
    · exact t
    · exact s
  apply splitTriangle e (points X h)
  · apply pointSimplex
    · funext i; change Fin 2 at i; fin_cases i
      · exact congrArg (fun z : Vertex Spaces.{u} => z.ob 0) e.src_eq.symm
      · exact congrArg (fun z : Vertex Spaces.{u} => z.ob 0) e.tgt_eq.symm
    · intro i; exact h ((SimplexCategory.δ 2).toOrderHom i)
  · apply pointSimplex
    · funext i; change Fin 2 at i; fin_cases i <;> rfl
    · intro i; exact h ((SimplexCategory.δ 1).toOrderHom i)

lemma pointGood (e : Spaces.{u} _⦋1⦌)
    (s : SingletonSpace ((Spaces.δ 1 e).ob 0)) (t : SingletonSpace ((Spaces.δ 0 e).ob 0)) :
    Good e := by
  obtain ⟨d,k⟩ := pointSplit (Edge.mk' e) s t
  obtain ⟨a,l⟩ := pointSplit d t s
  have w : homMk (Edge.mk' e) = homMk a := by
    rw [← Category.comp_id (homMk (Edge.mk' e)),← l,← Category.assoc,k,Category.id_comp]
  exact ⟨homMk d,k,by rw [w,l]⟩

open Tails MotMappingExistence.Crossing

lemma pointPower (I : Type u) [SemilatticeSup I] [Nonempty I] (X : Space.{u})
    (h : X.val = 𝟙_ SSet) : SingletonSpace (((power I).app _ (vertex X)).ob 0) := by
  intro n
  change Nonempty (Germ (fun _ : I => X.val.obj n)) ∧ Subsingleton (Germ (fun _ : I => X.val.obj n))
  rw [h]
  refine ⟨⟨Germ.const PUnit.unit⟩,⟨?_⟩⟩
  intro a b
  obtain ⟨a,rfl⟩ := Germ.surj a
  obtain ⟨b,rfl⟩ := Germ.surj b
  exact (Germ.eq _ _).mpr ⟨_ ⊔ _,le_sup_left,le_sup_right,fun _ _ _ _ => rfl⟩

lemma pointPath (I : Type u) [SemilatticeSup I] [Nonempty I] (X : Space.{u})
    (h : X.val = 𝟙_ SSet) (δ : Spaces.{u} ⟶ Arr Spaces.{u})
    (s : δ ≫ src _ = 𝟙 _) (t : δ ≫ tgt _ = power I) (T : SSet.{u+1}) :
    Good ((flip T Spaces 1).symm (SSet.const (vertex X) ≫ δ)) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  let e := SSet.const (X := pt) (vertex X) ≫ δ
  have l : e ≫ src _ = SSet.const (vertex X) := by unfold e; rw [Category.assoc,s,Category.comp_id]
  have r : e ≫ tgt _ = SSet.const ((power I).app _ (vertex X)) := by
    unfold e; rw [Category.assoc,t,const_comp]
  have g : Good (readSimplex e) := by
    apply pointGood
    · have w : Spaces.δ 1 (readSimplex e) = vertex X := readEnd e _ 0 l
      rw [w]
      change SingletonSpace X
      intro n
      rw [h]
      exact ⟨⟨PUnit.unit⟩,⟨fun _ _ => rfl⟩⟩
    · have w : Spaces.δ 0 (readSimplex e) = _ := readEnd e _ 1 r
      rw [w]
      exact pointPower I X h
  have k := readGood e g T
  unfold e at k
  rw [← Category.assoc,comp_const] at k
  exact k

theorem extend : extension.{u} := by
  intro κ reg I sup ne fil C K qc size D d hd P R δ s r W m l hr
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  let c := (mapCone D P).app _ d
  let y := (mapCone D R).app _ d
  change Tails.BoundaryAfter (power I) (D ≫ P) c
  intro a X ax hx n b bs bt
  let t : Δ[n] ⟶ Tri (Total K Spaces.{u}) := SSet.const d ≫ action D W
  have t1 : t ≫ edgeRestriction _ 1 = SSet.const c ≫ action (D ≫ P) δ := by
    unfold t c
    rw [Category.assoc,edgeRestriction,actionRestrict]
    change SSet.const d ≫ action D (W ≫ edgeRestriction _ 1) = _
    rw [l,actionPost,← Category.assoc,const_comp]
  have ty : t ≫ evalAt _ 2 1 = SSet.const ((embed _).app _ y) := by
    have e : action D W ≫ evalAt _ 2 1 = mapCone D R ≫ embed _ :=
      actionVertex D W (stdSimplex.const 2 1 _) R m
    unfold t y
    rw [Category.assoc,e,← Category.assoc,const_comp,const_comp]
  exact extendAlong _ c a (power I) δ s r (SSet.boundary n) b bs bt t t1 _ ty
    (localLimit _ y hr _) (by rw [ax]; exact pointPath I X hx δ s r _)

/-- Specialization to the shared reduced-power diagonal and boundary test. -/
theorem boundaryExtension {κ : Cardinal.{u}} [Fact κ.IsRegular] (I : Type u)
    [SemilatticeSup I] [Nonempty I] [IsCardinalFiltered I κ]
    {C K : SSet.{u+1}} [C.Quasicategory] (size : HasCardinalLT K.N κ)
    (D : K ⟶ C) (d : Vertex (cones D)) (hd : IsLimit D d)
    (P R : C ⟶ Spaces.{u}) (W : C ⟶ Mapping Δ[2] Spaces.{u})
    (m : W ≫ evalAt _ 2 1 = R) (l : W ≫ edgeRestriction _ 1 = P ≫ Tails.delta I)
    (hr : IsLimit (D ≫ R) ((mapCone D R).app _ d)) :
    Tails.BoundaryAfter (power I) (D ≫ P) ((mapCone D P).app _ d) :=
  extend I size D d hd P R (Tails.delta I) (deltaEndpoints I).1 (deltaEndpoints I).2 W m l hr

end GeoVolumeTwo.MotFilteredLimits.Boundary
