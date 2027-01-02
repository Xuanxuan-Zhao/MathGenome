import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedBottomImage
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles Projective
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.OrientedBottomImage
open ThomSpectra OrientedBasisSpec OrientedCapLayersSpec OrthogonalSpec
open OrientedCapLayers Words ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

section Construction
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} (S : StageSystem T) {E : H} (r : MonObj E)
  (x : Q.obj (W.g 1).F.obj ⟶ E)

open Cohomology
lemma factor :
    ∃ q : Y S 1 ⊗ G.S (-2) ⟶ Q.obj T.cell.F.obj,
      u S 1 ▷ G.S (-2) ≫ reduce T = q ≫ Q.map T.bottom := by
  obtain ⟨A,f,hf,hd⟩ := QuotientCell.comparison T 0
  obtain ⟨v,hv,hp⟩ := deform_stage S (f 0) (hf 0)
  obtain ⟨R⟩ := QuotientCell.free B (QuotientCell.cell 1)
  obtain ⟨q,hq⟩ := ((S.U 1).universal R.F.obj
    (R.gen.comp (A.fromCone.comp (coneInclusion (inc 0))))).exists
  let q' : stageF S 1 ⟶ R.F := ObjectProperty.homMk q
  obtain ⟨i,hi⟩ := cell_turn T R
  let k := (q' ▷ T.N.F) ≫ i.hom
  have he : v ▷ T.N.F ≫ projection T = k ≫ bottom T := by
    apply spans_ext (tensor_spans B (free_spans (cw_mem 1).1 (S.U 1)) (mark_spans (T := T)))
    rintro (p|⟨⟩)
    · have e : eval q' 0 (datum S p) = R.gen (A.fromCone (coneInclusion (inc 0) (.inl p))) :=
        hq (.inl p)
      unfold k
      erw [comp _ (projection T),comp _ (bottom T),comp _ i.hom,← tensorHom_id,← tensorHom_id,induced B v,induced B q',hp,e]
      change eval (projection T) 2 (pair B _ _ 0 2 (T.P.gen (.inl (f 0 p))) (mark T)) =
        eval (bottom T) 2 (eval i.hom 2 (pair B _ _ 0 2 _ (mark T)))
      rw [projected_eval]
      rcases hd p with ⟨h,j,hj⟩|⟨w,h,hw⟩
      · fin_cases j
        erw [h,R.gen.point_eq,pair_left,(eval i.hom 2).point_eq,(eval (bottom T) 2).point_eq]
        exact hj
      · erw [h,hi w]
        have e : (fun _ : Fin 1 => w 0) = w := by funext j; fin_cases j; rfl
        have hh := hw 0
        rw [e] at hh
        exact hh
    · have e := (S.U 1).gen.point_eq
      change (S.U 1).gen (.inr PUnit.unit) = _ at e
      erw [e,pair_left]
      exact (Words.eval (v ▷ T.N.F ≫ projection T) _).point_eq.trans (Words.eval (k ≫ bottom T) _).point_eq.symm
  refine ⟨(attach T _).hom ≫ D.map k,?_⟩
  unfold reduce
  rw [← Category.assoc _ (Functor.LaxMonoidal.μ D _ _)]
  change u S 1 ▷ G.S (-2) ≫ (attach T T.P.F).hom ≫ D.map (projection T) =
    ((attach T (stageF S 1)).hom ≫ D.map k) ≫ D.map (bottom T)
  rw [← hv,← Category.assoc,attach_nat,Category.assoc,← D.map_comp,he,D.map_comp,Category.assoc]

open Functor.OplaxMonoidal
lemma counit (T : Charts B G W) (hB : B.coherent) :
    delta T ≫ epsilon T ▷ X T ≫ (λ_ (X T)).hom = 𝟙 _ := by
  let a : T.P.F ⟶ 𝟙_ Co := ObjectProperty.homMk T.aug
  let b : T.P.F ⟶ T.P.F ⊗ T.P.F := ObjectProperty.homMk T.diag
  have eq : b ≫ a ▷ T.P.F ≫ (λ_ T.P.F).hom = 𝟙 _ := by
    obtain ⟨l,_,hl,h⟩ := hB.2.2 0
    obtain ⟨p,hp,hz,_⟩ := (hl 0).1
    have el : l = unit 0 := by
      rw [hp]
      congr 1
      cases p with
      | mk emb vec perp =>
        change vec = 0 at hz
        subst vec
        have e : emb = LinearIsometry.id := by ext x i; exact Fin.elim0 i
        subst emb
        rfl
    apply ObjectProperty.hom_ext
    apply (T.P.universal _ T.P.gen).unique _ (fun _ => rfl)
    rintro (p|⟨⟩)
    · change (show Map _ _ from (λ_ T.P.F.obj).hom).level 0
        ((show Map _ _ from T.aug ▷ T.P.F.obj).level 0
        ((show Map _ _ from T.diag).level 0 (T.P.gen (.inl p)))) = _
      rw [T.diagonal,← tensorHom_id,B.induced T.aug (𝟙 _) 0 0,T.collapse]
      exact (h T.P.F.obj _).1.trans (by rw [el,T.P.F.obj.property.identity]; rfl)
    · exact ((eval (b ≫ a ▷ T.P.F ≫ (λ_ T.P.F).hom) 0).comp T.P.gen).point_eq.trans
        T.P.gen.point_eq.symm
  change (D.map b ≫ δ D _ _) ≫ (D.map a ≫ η D) ▷ D.obj T.P.F ≫ _ = _
  erw [comp_whiskerRight,Category.assoc,Category.assoc,δ_natural_left_assoc,
    left_unitality_hom,← D.map_comp,← D.map_comp,eq,D.map_id]
  rfl

lemma cap_pair (hB : B.coherent) :
    capMap T r x ≫ E ◁ epsilon T ≫ (ρ_ E).hom =
    (α_ E (X T) (G.S (-2))).hom ≫ E ◁ (reduce T ≫ x) ≫ r.mul := by
  let f := reduce T ≫ x
  have key : (delta T ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫ X T ◁ f ≫ (β_ _ _).hom) ≫
      E ◁ epsilon T ≫ (ρ_ E).hom = f := by
    rw [Category.assoc,Category.assoc,Category.assoc,← BraidedCategory.braiding_naturality_left_assoc,
      braiding_tensorUnit_left,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      whisker_exchange_assoc,leftUnitor_naturality,← associator_naturality_left_assoc]
    have e := counit T hB
    rw [leftUnitor_tensor_hom_assoc, Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc,Category.assoc,e,id_whiskerRight,Category.id_comp]
  unfold capMap
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc,rightUnitor_naturality,← associator_inv_naturality_right_assoc,
    rightUnitor_tensor_hom_assoc,Iso.inv_hom_id_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun y => (α_ E (X T) (G.S (-2))).hom ≫ E ◁ y ≫ r.mul)
    (by simpa only [Category.assoc] using key)

lemma of_unit (hB : B.coherent) (hx : Normalized T r x)
    (b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (d i))
    (hs : Supported S b) (hb : DualPowers T r x b)
    (hu : Q.map T.bottom ≫ W.a 1 = Q.map T.eval ≫ η D ≫ W.m.one) :
    G.rep (d 0) _ (lower T (reduce T ≫ W.a 1) 0 (b 1)) =
      eqToHom (congrArg G.S (show d 0 = 0 by decide)) ≫
      G.zero.hom ≫ (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one) := by
  obtain ⟨z,hz⟩ := hs 1
  have hz' : G.rep _ _ (b 1) = G.rep (d 1) _ z ≫ E ◁ u S 1 :=
    (congrArg (G.rep (d 1) _) hz.symm).trans (G.natural _ _ z)
  obtain ⟨q,hq⟩ := factor S
  let t := (ρ_ E).inv ≫ E ◁ W.m.one
  have e : (E ◁ u S 1) ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫ E ◁ (reduce T ≫ W.a 1) =
      (E ◁ u S 1) ▷ G.S (-2) ≫ capMap T r x ≫ E ◁ epsilon T ≫ (ρ_ E).hom ≫ t := by
    rw [← Category.assoc (E ◁ epsilon T),← Category.assoc (capMap T r x),cap_pair r x hB]
    simp only [Category.assoc,associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,← MonoidalCategory.whiskerLeft_comp]
    rw [← Category.assoc _ (reduce T),hq,← Category.assoc _ (reduce T),hq]
    simp only [Category.assoc,hu,MonoidalCategory.whiskerLeft_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc E (Q.map T.bottom) x,
      ← Category.assoc _ r.mul, bottom_extension r x hx]
    simp [t]
  have k : G.rep _ _ (b 1) ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫ E ◁ (reduce T ≫ W.a 1) =
      G.rep _ _ (b 1) ▷ G.S (-2) ≫ capMap T r x ≫ E ◁ epsilon T ≫ (ρ_ E).hom ≫ t := by
    rw [hz',comp_whiskerRight,Category.assoc,Category.assoc,e]
  have a := hb.1 0
  rw [dite_eq_left rfl] at a
  have one : r.one ≫ t = (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one) := by
    unfold t
    rw [MonoidalCategory.tensorHom_def,← Category.assoc,← Category.assoc,rightUnitor_inv_naturality]
    simp [unitors_inv_equal]
  unfold lower
  rw [Equiv.apply_symm_apply,k]
  slice_lhs 2 4 => rw [hb.2.2 0]
  simp only [Category.assoc,eqToHom_trans_assoc]
  rw [← Category.assoc (E ◁ epsilon T),← Category.assoc (G.rep _ _ (b 0)),a]
  simp only [Category.assoc,eqToHom_trans_assoc]
  exact congrArg (fun y => eqToHom (congrArg G.S (show OrientedBasisSpec.d 0 = 0 by decide)) ≫ G.zero.hom ≫ y) one

open ThomHomologySpec IndexGeometry.TOP05.Sequential Topology
abbrev K := compactify (QuotientCell.Plane 0)
abbrev J2 := suspension (suspension K)
def yz (t u : I) : J2 := suspMk _ t (suspMk K u (OnePoint.some 0))
def vector (t u : I) : Frames.Std ℂ 1 := fun _ => ⟨chart t,chart u⟩

lemma coordinates :
    ∃ e : J2 ≃ₜ Sphere, e J2.point = Sphere.point ∧
      ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 →
      e (yz t u) = OnePoint.some (vector t u) := by
  obtain ⟨a,ha,h⟩ := complexLineFormula (QuotientCell.Plane 0)
  let b := (QuotientCell.split 0).symm.onePointCongr
  refine ⟨a.trans b,congrArg b ha,fun t u ht ht' hu hu' => ?_⟩
  refine (congrArg b (h t u ht ht' hu hu' 0)).trans ?_
  apply congrArg OnePoint.some
  funext i
  fin_cases i
  rfl

lemma coords_ext {Z : BasedSpace.{0}} {f g : BasedMap J2 Z}
    (h : ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → f (yz t u) = g (yz t u)) :
    f = g := by
  apply BasedMap.ext
  have base (z : J2) (e : z = J2.point) : f z = g z := by rw [e,f.point_eq,g.point_eq]
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨t,y⟩
  by_cases ht : t = 0 ∨ t = 1
  · exact base _ (suspMk_eq_point (ht.imp_right Or.inl))
  refine Quot.inductionOn y ?_
  rintro ⟨u,w⟩
  by_cases hu : u = 0 ∨ u = 1 ∨ w = K.point
  · exact base _ (suspMk_eq_point (Or.inr (Or.inr (suspMk_eq_point hu))))
  simp only [not_or] at ht hu
  change OnePoint (QuotientCell.Plane 0) at w
  induction w using OnePoint.rec with
  | infty => exact (hu.2.2 rfl).elim
  | coe w =>
    rw [Subsingleton.elim w 0]
    exact h t u ht.1 ht.2 hu.1 hu.2.1

open scoped Classical
def pick {Z : BasedSpace.{0}} (x : Z) : BasedMap K Z :=
  ⟨⟨fun a => if a = K.point then Z.point else x,by
    let : DiscreteTopology (OnePoint (QuotientCell.Plane 0)) := inferInstance
    exact continuous_of_discreteTopology (α := OnePoint (QuotientCell.Plane 0))⟩, by simp⟩

def rise (Z : U) (x : Z.obj.stage 0) : BasedMap J2 (Z.obj.stage 2) :=
  (Z.obj.structureMap 1).comp (suspMap ((Z.obj.structureMap 0).comp (suspMap (pick x))))

lemma rise_eval (Z : U) (x : Z.obj.stage 0) (t u : I) :
    rise Z x (yz t u) = Z.obj.structureMap 1 (suspMk _ t
      (Z.obj.structureMap 0 (suspMk _ u x))) := by
  change Z.obj.structureMap 1 (suspMk _ t (Z.obj.structureMap 0
    (suspMk _ u (pick x (OnePoint.some 0))))) = _
  rw [show pick x (OnePoint.some 0) = x from ite_eq_right (show (OnePoint.some 0 : K) ≠ K.point from OnePoint.coe_ne_infty _)]

lemma rise_nat {Z Z' : U} (f : Z ⟶ Z') (x : Z.obj.stage 0) :
    (f.hom.level 2).comp (rise Z x) = rise Z' (f.hom.level 0 x) := by
  apply coords_ext
  intro t u _ _ _ _
  change f.hom.level 2 (rise Z x _) = _
  rw [rise_eval,f.hom.commute,f.hom.commute,rise_eval]

def start (W : MU B) := ThomSpectra.transport (W.h 0).1.symm (W.R.η 0 (OnePoint.some 0))
def fiberMap (W : MU B) := (ThomSpectra.transport (W.h 1).1.symm).comp (W.R.η 1)

lemma twice {A B C A' B' C' : BasedSpace.{0}} (a : A = A') (b : B = B') (c : C = C')
    (f : BasedMap (suspension A) B) (g : BasedMap (suspension B) C)
    (f' : BasedMap (suspension A') B') (g' : BasedMap (suspension B') C')
    (hf : HEq f f') (hg : HEq g g') (t u : I) (x : A') :
    g (suspMk _ t (f (suspMk _ u (ThomSpectra.transport a.symm x)))) =
      ThomSpectra.transport c.symm (g' (suspMk _ t (f' (suspMk _ u x)))) := by
  subst A' B' C'
  cases hf
  cases hg
  rfl

lemma rise_start (W : MU B) (t u : I) (ht : t ≠ 0) (ht' : t ≠ 1) (hu : u ≠ 0) (hu' : u ≠ 1) :
    rise W.Y (start W) (yz t u) = fiberMap W (OnePoint.some (vector t u)) := by
  rw [rise_eval]
  refine (twice (W.h 0).1 (W.h 0).2.1 (W.h 1).1 _ _ _ _
    (W.h 0).2.2.1 (W.h 0).2.2.2 t u _).trans ?_
  change ThomSpectra.transport _ (W.maps 0 (suspMk _ t (suspMk _ u _))) = _
  rw [W.stage 0 t u ht ht' hu hu']
  change ThomSpectra.transport _ (W.R.act (Equiv.refl _) (W.R.mul 1 0
    (W.R.η 1 (OnePoint.some (vector t u))) (W.R.η 0 (OnePoint.some 0)))) = _
  rw [W.R.id,W.R.add,show Fin.append (vector t u) (0 : Fin 0 → ℂ) = vector t u by
    funext i; fin_cases i; rfl]
  rfl

lemma on_fiber (T : Charts B G W) :
    ((show Map _ _ from T.bottom).level 2).comp T.cell.gen =
      (genMap (W.g 1)).comp (fiberMap W) := by
  apply BasedMap.ext
  intro z
  change OnePoint (Frames.Std ℂ 1) at z
  induction z using OnePoint.rec with
  | infty =>
    exact (((show Map _ _ from T.bottom).level 2).comp T.cell.gen).point_eq.trans
      ((genMap (W.g 1)).comp (fiberMap W)).point_eq.symm
  | coe z =>
    obtain ⟨q,hq⟩ := RankOne.exists_affine (z 0)
    let p := LineSpaces.incl ℂ q
    refine (T.affine z p hq).trans ?_
    unfold OrientedBasisSpec.line
    rw [W.coord.fiber p _ hq,show (fun _ : Fin 1 => z 0) = z by funext i; fin_cases i; rfl]
    exact congrArg (point (W.g 1)) (ThomSpectra.transport_eval _ _).symm

open Reparametrize Enriched
open private total0 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

lemma familyContinuous (M : C) (n : ℕ) :
    Continuous (fun p : I × suspension (M.val.level n) => family M n p.1 p.2) := by
  have q : IsQuotientMap (fun p : I × M.val.level n => suspMk _ p.1 p.2) :=
    isQuotientMap_quot_mk
  exact q.continuous_lift_prod_right (family_cont M n)

def path (M : C) (x : M.val.level 0) (s : I) : BasedMap J2 (M.val.level 2) :=
  (family M 1 s).comp (suspMap ((family M 0 s).comp (suspMap (pick x))))

lemma pathContinuous (M : C) (x : M.val.level 0) :
    Continuous fun p : I × J2 => path M x p.1 p.2 := by
  have q : IsQuotientMap (fun p : I × suspension K => suspMk _ p.1 p.2) :=
    isQuotientMap_quot_mk
  apply q.continuous_lift_prod_right
  exact (familyContinuous M 1).comp
    (continuous_fst.prodMk ((continuous_suspMk _).comp (continuous_snd.fst.prodMk
    ((familyContinuous M 0).comp (continuous_fst.prodMk
      ((suspMap (pick x)).hom.continuous.comp continuous_snd.snd))))))

def pt0 (B : Presentation) := B.sphere 0 ⟨unit 0⟩

lemma path_end (T : Charts B G W) (t u : I) (ht : t ≠ 0) (ht' : t ≠ 1)
    (hu : u ≠ 0) (hu' : u ≠ 1) :
    path (𝟙_ C) (pt0 B) 1 (yz t u) =
      (show Map _ _ from T.eval).level 2 (T.cell.gen (OnePoint.some (vector t u))) := by
  obtain ⟨p,h0,h1,hp⟩ := T.positive (vector t u)
  change rise (shifted (𝟙_ C)) (pt0 B) (yz t u) = _
  rw [hp,rise_eval,shift_eq _ 1 t ht ht',shift_eq _ 0 u hu hu',pt0,
    B.action,compose_unit,B.action]
  apply congrArg (fun j : J 0 2 => B.sphere 2 ⟨j⟩)
  unfold compose
  apply congrArg OnePoint.some
  apply total0
  ext i
  fin_cases i
  · erw [h0]
    simp [OrthogonalSpec.standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,vector]
  · erw [h1]
    simp [OrthogonalSpec.standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,vector]

lemma isJ : IsObject J2 := Incidence.suspObj ⟨_,Incidence.suspObj (QuotientCell.cell 0)⟩
abbrev sourceSpace : Spaces.Objects.{0} := ⟨J2,isJ.1⟩
abbrev test := F sourceSpace 2
abbrev mark2 := generator sourceSpace 2
def ev (B : Presentation) : test ⟶ 𝟙_ C :=
  (freeEquiv (K := sourceSpace) (a := 2) (X := 𝟙_ C)).symm (rise (restrict _) (pt0 B))

lemma ev_gen (B : Presentation) (z : J2) :
    (show Map _ _ from ev B).level 2 (mark2 z) = rise (restrict _) (pt0 B) z :=
  congrArg (fun f : BasedMap J2 ((𝟙_ C).val.level 2) => f z)
    ((freeEquiv (K := sourceSpace) (a := 2) (X := 𝟙_ C)).apply_symm_apply _)

lemma ev_compare (T : Charts B G W) (e : J2 ≃ₜ Sphere) (_he : e J2.point = Sphere.point)
    (hc : ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 →
      e (yz t u) = OnePoint.some (vector t u))
    (i : test ≅ T.cell.F.obj) (hi : ∀ z, (show Map _ _ from i.hom).level 2 (mark2 z) =
      T.cell.gen (e z)) : Q.map (ev B) = Q.map (i.hom ≫ T.eval) := by
  let F := freeEquiv (K := sourceSpace) (a := 2) (X := 𝟙_ C)
  have endpt : path (𝟙_ C) (pt0 B) 1 = F (i.hom ≫ T.eval) := by
    apply coords_ext
    intro t u ht ht' hu hu'
    change _ = (show Map _ _ from T.eval).level 2
      ((show Map _ _ from i.hom).level 2 (mark2 _))
    rw [hi,hc t u ht ht' hu hu',path_end T t u ht ht' hu hu']
  apply freeHomotopy (K := sourceSpace) (a := 2)
  refine ⟨⟨⟨⟨_,pathContinuous (𝟙_ C) (pt0 B)⟩,?_,?_⟩,?_⟩⟩
  · intro z
    refine Eq.trans ?_ (ev_gen B z).symm
    change path (𝟙_ C) (pt0 B) 0 z = _
    unfold path rise
    rw [congrFun (family_zero (𝟙_ C)) 1,congrFun (family_zero (𝟙_ C)) 0]
    rfl
  · exact fun z => congrArg (fun f : BasedMap J2 ((𝟙_ C).val.level 2) => f z) endpt
  · rintro t z (rfl : z = J2.point)
    exact (path _ (pt0 B) t).point_eq.trans (F (ev B)).point_eq.symm

abbrev sample : U := ⟨⟨fun _ => J2,fun _ => BasedMap.const _ _⟩,fun _ => isJ.1⟩

lemma testGenerator (B : Presentation) :
    ∃ (g : Generator sample 2) (i : test ≅ g.F.obj),
      ∀ z, (show Map _ _ from i.hom).level 2 (mark2 z) = point g z := by
  obtain ⟨w,c,z,hz⟩ := isJ.2.some
  have hv : HasVertex J2 := by
    refine ⟨w,c,?_⟩
    ext a
    constructor
    · rintro ⟨y,rfl⟩
      rw [Subsingleton.elim y z]
      exact hz
    · rintro rfl
      exact ⟨z,hz⟩
  obtain ⟨g⟩ := generatorExists (E := sample) (n := 2) hv B.cof
  let P : Free 2 J2 := ⟨g.F,genMap g,g.orthFree⟩
  obtain ⟨i,hi⟩ := chart_iso sourceSpace P (Homeomorph.refl _) rfl
  exact ⟨g,i,hi⟩

lemma compareStage (W : MU B) (g : Generator sample 2) (i : test ≅ g.F.obj)
    (hi : ∀ z, (show Map _ _ from i.hom).level 2 (mark2 z) = point g z)
    (n : ℕ) (f : test ⟶ (W.g n).F.obj) (v : BasedMap J2 ((W.g n).P.obj.stage 2))
    (hf : ∀ z, (show Map _ _ from f).level 2 (mark2 z) = (W.g n).compare.hom.level 2 (v z))
    (a : g.P ⟶ W.Y)
    (ha : ∀ z, a.hom.level 2 (g.gen z) = (W.g n).includeLevel.hom.level 2 (v z)) :
    L.map g.compare ≫ (B.iso.app g.F.obj).inv ≫
      B.res.functor.map (Q.map (i.inv ≫ f) ≫ W.a n) ≫ W.e.hom = L.map a := by
  obtain ⟨k,hk,_⟩ := g.universal _ v
  have e : g.compare ≫ restriction.map (i.inv ≫ f) = k ≫ (W.g n).compare := by
    apply (g.universal _ (((W.g n).compare.hom.level 2).comp v)).unique
    · intro z
      change (show Map _ _ from i.inv ≫ f).level 2 (point g z) = _
      rw [← hi]
      have eq : i.hom ≫ i.inv ≫ f = f := i.hom_inv_id_assoc _
      exact (congrArg (fun l : test ⟶ (W.g n).F.obj =>
        (show Map _ _ from l).level 2 (mark2 z)) eq).trans (hf z)
    · exact fun z => congrArg ((W.g n).compare.hom.level 2) (hk z)
  have e' : k ≫ (W.g n).includeLevel = a := by
    apply (g.universal _ (((W.g n).includeLevel.hom.level 2).comp v)).unique
    · exact fun z => congrArg ((W.g n).includeLevel.hom.level 2) (hk z)
    · exact ha
  have nat := B.iso.inv.naturality (i.inv ≫ f)
  change L.map (restriction.map (i.inv ≫ f)) ≫ (B.iso.app _).inv =
    (B.iso.app _).inv ≫ B.res.functor.map (Q.map (i.inv ≫ f)) at nat
  rw [B.res.functor.map_comp,Category.assoc,← Category.assoc (B.iso.app _).inv,
    ← nat,Category.assoc,← Category.assoc,← L.map_comp,e,L.map_comp,Category.assoc,
    W.incl,← L.map_comp,e']

lemma unit_restriction (T : Charts B G W) :
    Q.map T.bottom ≫ W.a 1 = Q.map T.eval ≫ η D ≫ W.m.one := by
  obtain ⟨e,he,hc⟩ := coordinates
  obtain ⟨j,hj⟩ := chart_iso sourceSpace T.cell e he
  obtain ⟨g,i,hi⟩ := testGenerator B
  obtain ⟨v,hv,hm⟩ := W.unital
  have unit_eq : (show Map _ _ from v).level 0 (pt0 B) = point (W.g 0) (start W) := by
    unfold start
    rw [ThomSpectra.transport_eval]
    exact eq_of_heq hv
  obtain ⟨a,ha,_⟩ := g.universal W.Y (rise W.Y (start W))
  let l := j.hom ≫ T.bottom
  let k := ev B ≫ v
  have hl : ∀ z, (show Map _ _ from l).level 2 (mark2 z) =
      (W.g 1).compare.hom.level 2 ((W.g 1).gen (rise W.Y (start W) z)) := by
    have eq : ((show Map _ _ from l).level 2).comp mark2 =
        (genMap (W.g 1)).comp (rise W.Y (start W)) := by
      apply coords_ext
      intro t u ht ht' hu hu'
      change (show Map _ _ from T.bottom).level 2
        ((show Map _ _ from j.hom).level 2 (mark2 _)) = genMap _ (rise _ _ _)
      rw [hj,hc t u ht ht' hu hu',rise_start W t u ht ht' hu hu']
      exact congrArg (fun f : BasedMap Sphere ((W.g 1).F.obj.val.level 2) =>
        f (OnePoint.some (vector t u))) (on_fiber T)
    exact fun z => congrArg (fun f : BasedMap J2 ((W.g 1).F.obj.val.level 2) => f z) eq
  let y := (W.g 0).gen (start W)
  have hk : ∀ z, (show Map _ _ from k).level 2 (mark2 z) =
      (W.g 0).compare.hom.level 2 (rise (W.g 0).P y z) := by
    intro z
    change (show Map _ _ from v).level 2 ((show Map _ _ from ev B).level 2 (mark2 z)) = _
    rw [ev_gen]
    have p := rise_nat (restriction.map v) (pt0 B)
    change ((show Map _ _ from v).level 2).comp (rise (restrict _) (pt0 B)) =
      rise (restrict _) ((show Map _ _ from v).level 0 (pt0 B)) at p
    rw [unit_eq] at p
    exact congrArg (fun f : BasedMap J2 ((W.g 0).F.obj.val.level 2) => f z)
      (p.trans (rise_nat (W.g 0).compare y).symm)
  have hal : ∀ z, a.hom.level 2 (g.gen z) =
      (W.g 1).includeLevel.hom.level 2 ((W.g 1).gen (rise W.Y (start W) z)) :=
    fun z => (ha z).trans ((W.g 1).eval _).symm
  have hak : ∀ z, a.hom.level 2 (g.gen z) =
      (W.g 0).includeLevel.hom.level 2 (rise (W.g 0).P y z) := by
    have h := rise_nat (W.g 0).includeLevel y
    rw [show (W.g 0).includeLevel.hom.level 0 y = start W from (W.g 0).eval _] at h
    exact fun z => (ha z).trans (congrArg (fun f : BasedMap J2 (W.Y.obj.stage 2) => f z) h.symm)
  have eq : Q.map (i.inv ≫ l) ≫ W.a 1 = Q.map (i.inv ≫ k) ≫ W.a 0 := by
    let : L.IsLocalization stableEquivalences :=
      inferInstanceAs (stableEquivalences.{0}.Q.IsLocalization stableEquivalences)
    have : IsIso (L.map g.compare) := Localization.inverts L stableEquivalences _ g.weak
    apply B.res.functor.map_injective
    apply (cancel_mono W.e.hom).mp
    apply (cancel_epi (B.iso.app g.F.obj).inv).mp
    apply (cancel_epi (L.map g.compare)).mp
    exact (compareStage W g i hi 1 l ((W.g 1).gen.comp (rise W.Y (start W))) hl a hal).trans
      (compareStage W g i hi 0 k (rise (W.g 0).P y) hk a hak).symm
  unfold l k at eq
  rw [Q.map_comp,Q.map_comp i.inv,Category.assoc,Category.assoc,cancel_epi,
    Q.map_comp,Q.map_comp (ev B),ev_compare T e he hc j hj,Q.map_comp j.hom T.eval,
    Category.assoc,Category.assoc,Category.assoc,cancel_epi] at eq
  rw [eq,hm,Functor.Monoidal.η_ε_assoc]

end Construction

theorem calculation : OrientedBottomImageSpec.calculation := by
  intro _ _ _ _ _ _ _ B G W T hB S E r _ x hx b hs hb
  exact of_unit S r x hB hx b hs hb (unit_restriction T)

end IndexGeometry.TOP05.OrientedBottomImage
