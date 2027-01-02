import Mathlib.GroupTheory.Perm.Fin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductOperator

noncomputable section
namespace IndexGeometry.TOP05.Products
open ProductSpec ProductOperator Gluing BundleGroup
open BundleKSpec (K0 ofBundle)
open scoped TensorProduct
universe u
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z]
local notation "B" => PlaneBundle ℂ

def pb (f : C(X,Y)) := (BundleGroup.pull f).exists.choose
lemma pb_of (f : C(X,Y)) (E : B Y) : pb f (ofBundle E) = ofBundle (E.pullback f) :=
  (BundleGroup.pull f).exists.choose_spec E
lemma pb_comp (f : C(X,Y)) (g : C(Y,Z)) (x : K0 Z) :
    pb f (pb g x) = pb (g.comp f) x :=
  DFunLike.congr_fun ((BundleGroup.pull (g.comp f)).unique
    (composition f g (pb f) (pb g) (pb_of f) (pb_of g)) (pb_of _)) x

lemma byBundles {p : K0 X → Prop} (s : ∀ x y, p x → p y → p (x-y))
    (h : ∀ E, p (ofBundle E)) (x : K0 X) : p x := by
  obtain ⟨E,r,rfl⟩ := normal x
  exact s _ _ (h E) (h _)

lemma cross_exists : ∃ b : K0 X →+ K0 Y →+ K0 (X × Y),
    ∀ E F, b (ofBundle E) (ofBundle F) = ofBundle (box E F) := by
  have h (E : B X) := (@completion.{u,max 1 u} Y _ _ _).2.2.2
    (fun F => ofBundle (box E F)) (fun {F G} i =>
      box_eq (atomRep E) (atomRep E) (atomRep F) ⟨isoId i⟩) (right_value E)
  let a := fun E => (h E).exists.choose
  have ha (E F) : a E (ofBundle F) = ofBundle (box E F) := (h E).exists.choose_spec F
  have hi {E F : B X} (i : E.Iso F) : a E = a F := by
    apply (h E).unique (ha E)
    intro G
    rw [ha]
    exact box_eq (atomRep F) ⟨isoId (isoSymm i)⟩ (atomRep G) (atomRep G)
  have hs (E F : B X) : a (E.sum F) = a E + a F := by
    apply (h _).unique (ha _)
    intro G
    rw [AddMonoidHom.add_apply,ha,ha,left_value]
  obtain ⟨b,hb,_⟩ := (@completion.{u,max 1 u} X _ _ _).2.2.2 a hi hs
  exact ⟨b,fun E F => by rw [hb,ha]⟩

def cross : K0 X →+ K0 Y →+ K0 (X × Y) := cross_exists.choose
lemma cross_of (E : B X) (F : B Y) :
    cross (ofBundle E) (ofBundle F) = ofBundle (box E F) := cross_exists.choose_spec E F

def diag (X : Type u) [TopologicalSpace X] : C(X,X × X) :=
  ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
def times : Binary.{u} := fun X _ _ _ =>
  { toFun := fun x => (pb (diag X)).comp (cross x)
    map_zero' := by ext y; simp
    map_add' := by intros; ext y; simp }
lemma times_eq (x y : K0 X) : times X x y = pb (diag X) (cross x y) := rfl

lemma tensor_value (E F : B X) :
    times X (ofBundle E) (ofBundle F) = ofBundle (E.tensor F) := by
  rw [times_eq,cross_of,pb_of]
  apply value_of_continuous (E := (box E F).pullback (diag X)) (V := E.tensor F) (fun x => (coord E F (x,x)).symm.trans (E.tensorEquiv F x))
  intro T _ x hx v hv
  let p := fun t => (x t,x t)
  refine box_test (E := E) (G := F) (p := p) (hx.prodMk hx) hx
    (fun t => ((coord E F (p t)).symm.trans (E.tensorEquiv F (x t))).toLinearMap)
    ?_ v ((pulled (box E F) (diag X) x hx v).mp hv)
  intro a b ha hb
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply,pureBox,LinearEquiv.symm_apply_apply]
  exact tensor_cont E F x hx a b ha hb


lemma times_unit (E : B X) : times X (line X) (ofBundle E) = ofBundle E := by
  unfold line
  rw [tensor_value]
  symm
  let L := PlaneBundle.trivial ℂ X 1
  let a := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  apply value_of_continuous (E := E) (V := L.tensor E) (fun x => (TensorProduct.lid ℂ (E.Fiber x)).symm.trans
    ((TensorProduct.congr a.symm (LinearEquiv.refl ℂ (E.Fiber x))).trans
      (L.tensorEquiv E x)))
  intro T _ x hx v hv
  exact tensor_cont L E x hx (fun _ => a.symm 1) v
    ((trivialGood 1 x hx _).mpr continuous_const) hv

lemma cross_nat (f : C(X,Y)) {W : Type u} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    (g : C(Z,W)) (x : K0 Y) (y : K0 W) :
    cross (pb f x) (pb g y) = pb (f.prodMap g) (cross x y) := by
  induction x using byBundles with
  | s x y i j => simp only [map_sub,AddMonoidHom.sub_apply,i,j]
  | h E =>
    induction y using byBundles with
    | s x y i j => simp only [map_sub,i,j]
    | h F =>
      rw [pb_of,pb_of,cross_of,cross_of,pb_of]
      exact BundleK.ofBundle_iso (uniqueRep (atomRep _) (pullRep (boxPull E F f g))).some

lemma cross_assoc (x : K0 X) (y : K0 Y) (z : K0 Z) :
    cross (cross x y) z = pb (reassociate X Y Z) (cross x (cross y z)) := by
  induction x using byBundles with
  | s x y i j => simp only [map_sub,AddMonoidHom.sub_apply,i,j]
  | h E =>
    induction y using byBundles with
    | s x y i j => simp only [map_sub,AddMonoidHom.sub_apply,i,j]
    | h F =>
      induction z using byBundles with
      | s x y i j => simp only [map_sub,i,j]
      | h G => rw [cross_of,cross_of,cross_of,cross_of,pb_of,assoc_value]

lemma pb_id (x : K0 X) : pb (ContinuousMap.id X) x = x :=
  DFunLike.congr_fun ((BundleGroup.pull _).unique (pb_of _) identity) x

lemma tensorRing : TensorRing times.{u} := by
  refine ⟨tensor_value,?_,?_,?_,?_⟩
  · intro X _ _ _ x y
    induction x using byBundles with
    | s x y i j => simp only [map_sub,AddMonoidHom.sub_apply,i,j]
    | h E =>
      induction y using byBundles with
      | s x y i j => simp only [map_sub,AddMonoidHom.sub_apply,i,j]
      | h F =>
        have eq : ofBundle (box E F) = pb (swapMap X X) (ofBundle (box F E)) := by
          rw [pb_of]
          exact BundleK.ofBundle_iso (uniqueRep (atomRep _) (pullRep (flipId E F))).some
        rw [times_eq,times_eq,cross_of,cross_of,eq,pb_comp]
        rfl
  · intro X _ _ _ x y z
    simp only [times_eq]
    conv_lhs => enter [2, 2]; rw [← pb_id z]
    conv_rhs => enter [2, 1]; rw [← pb_id x]
    rw [cross_nat,cross_nat,cross_assoc,pb_comp,pb_comp,pb_comp]
    rfl
  · intro X _ _ _ x
    exact byBundles (p := fun v => times X (line X) v = v)
      (fun a b i j => by rw [map_sub,i,j]) times_unit x
  · intro X Y _ _ _ _ _ _ f p hp
    have ep := (BundleGroup.pull f).unique hp (pb_of f)
    subst p
    refine ⟨(pb_of _ _).trans (BundleK.ofBundle_iso (pullTrivial f 1)),?_⟩
    intro x y
    rw [times_eq,times_eq,cross_nat,pb_comp,pb_comp]
    rfl

theorem ring : ringType.{u} := ⟨times,tensorRing⟩
end

open JointGeometry.Spectra.Specs GluingSpec
open BundleKSpec (suspended reduced)
open scoped unitInterval

structure Model (P : Pair.{u}) (B : BasedSpace.{u}) (q : P.space → B) : Prop where
  cont : Continuous q
  base : ∀ x ∈ P.sub, q x = B.point
  onto : ∀ y : B, y = B.point ∨ ∃ x, q x = y
  lift : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(P.space,Y)) (y : Y),
    (∀ x ∈ P.sub, f x = y) → ∃ l : C(B,Y), (∀ x, l (q x) = f x) ∧ l B.point = y

lemma spaceModel (P : Pair.{u}) : Model P (space P) (collapse P.sub P.closed) :=
  ⟨(collapse _ _).continuous,fun x h => collapse_on P.closed ⟨x,h⟩,
   Classification.cover P.closed, fun f y h => Descent.liftPair P.closed f y (fun x => h x x.property)⟩

lemma modelEquiv {P : Pair.{u}} {B : BasedSpace.{u}} {q : P.space → B}
    (m : Model P B q) : ∃ h : (space P) ≃ₜ B,
      h (space P).point = B.point ∧ ∀ x, h (collapse P.sub P.closed x) = q x := by
  let a := spaceModel P
  obtain ⟨f,hf,ef⟩ := a.lift ⟨q,m.cont⟩ B.point m.base
  obtain ⟨g,hg,eg⟩ := m.lift (collapse P.sub P.closed) (space P).point a.base
  refine ⟨⟨⟨f,g,?_,?_⟩,f.continuous,g.continuous⟩,ef,hf⟩
  · intro x
    rcases a.onto x with rfl|⟨p,rfl⟩
    · exact (congrArg g ef).trans eg
    · exact (congrArg g (hf p)).trans (hg p)
  · intro x
    rcases m.onto x with rfl|⟨p,rfl⟩
    · exact (congrArg f eg).trans ef
    · exact (congrArg f (hg p)).trans (hf p)

lemma modelStep (P : Pair.{u}) (n : ℕ) {B : BasedSpace.{u}}
    {q : (cube P n).space → B} (m : Model (cube P n) B q) :
    Model (cube P (n+1)) (suspension B)
      (fun p => suspMk B (p.1 0) (q (Fin.tail p.1,p.2))) := by
  have tailC : Continuous (fun p : Cube (n+1) × P.space => (Fin.tail p.1,p.2)) :=
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd
  refine ⟨(continuous_suspMk B).comp (((continuous_apply 0).comp continuous_fst).prodMk
    (m.cont.comp tailC)),?_,?_,?_⟩
  · rintro ⟨v,x⟩ (⟨i,hi⟩|hx)
    · cases i using Fin.cases with
      | zero => exact suspMk_eq_point (hi.imp_right Or.inl)
      | succ i => exact suspMk_eq_point (.inr (.inr (m.base _ (.inl ⟨i,hi⟩))))
    · exact suspMk_eq_point (.inr (.inr (m.base _ (.inr hx))))
  · rintro ⟨t,y⟩
    rcases m.onto y with rfl|⟨⟨v,x⟩,rfl⟩
    · exact .inl (suspMk_eq_point (.inr (.inr rfl)))
    · exact .inr ⟨(Fin.cons t v,x),by simp; rfl⟩
  · intro Y _ f y hf
    let a : C((Cube n × P.space) × I,Y) :=
      ⟨fun p => f (Fin.cons p.2 p.1.1,p.1.2),f.continuous.comp
        ((continuous_pi fun i => by
          cases i using Fin.cases with
          | zero => simp; fun_prop
          | succ j => simp; fun_prop).prodMk continuous_fst.snd)⟩
    obtain ⟨l,hl,el⟩ := m.lift a.curry (ContinuousMap.const I y) (by
      rintro ⟨v,x⟩ h
      ext t
      apply hf (Fin.cons t v,x)
      rcases h with ⟨i,hi⟩|hx
      · exact .inl ⟨i.succ,by simpa using hi⟩
      · exact .inr hx)
    let b : C(I × B,Y) := ⟨fun p => l p.2 p.1,by fun_prop⟩
    have hb (t : I) (z : B) (h : t = 0 ∨ t = 1 ∨ z = B.point) : b (t,z) = y := by
      change l z t = y
      rcases m.onto z with rfl|⟨⟨v,x⟩,rfl⟩
      · rw [el]; rfl
      rcases h with h|h|h
      · rw [hl]; exact hf (Fin.cons t v,x) (.inl ⟨0,.inl h⟩)
      · rw [hl]; exact hf (Fin.cons t v,x) (.inl ⟨0,.inr h⟩)
      · rw [h,el]; rfl
    let L := suspDesc (Y := based Y y) b (fun p => hb p.1 p.2)
    refine ⟨L.hom,?_,L.point_eq⟩
    rintro ⟨v,x⟩
    change l (q (Fin.tail v,x)) (v 0) = f (v,x)
    rw [hl]
    change f (Fin.cons (v 0) (Fin.tail v),x) = _
    rw [Fin.cons_self_tail]

lemma modelCast {P : Pair.{u}} {A B : BasedSpace.{u}} (h : A = B) {q : P.space → B} (m : Model P B q) :
    Model P A (fun x => Eq.mpr (congrArg (fun W : BasedSpace.{u} => (W : Type u)) h) (q x)) := by
  subst A; exact m

lemma cubeModel (P : Pair.{u}) (n : ℕ) :
    Model (cube P n) (suspended n (space P))
      (fun p => insert (space P) n p.1 (collapse P.sub P.closed p.2)) := by
  induction n with
  | zero =>
    let a := spaceModel P
    refine ⟨a.cont.comp continuous_snd,?_,?_,?_⟩
    · rintro p (⟨i,_⟩|h)
      · exact Fin.elim0 i
      · exact a.base _ h
    · intro y
      exact (a.onto y).imp_right fun ⟨x,h⟩ => ⟨(0,x),h⟩
    · intro Y _ f y h
      obtain ⟨l,hl,e⟩ := a.lift ⟨fun x => f (0,x),f.continuous.comp
        (continuous_const.prodMk continuous_id)⟩ y (fun x hx => h _ (.inr hx))
      refine ⟨l,?_,e⟩
      rintro ⟨v,x⟩
      rw [Subsingleton.elim v 0]
      exact hl x
  | succ n ih =>
    simp only [insert]
    exact modelCast (A := suspended (n+1) (space P))
      (Function.iterate_succ_apply' suspension n (space P)) (modelStep P n ih)

section
variable {A B : BasedSpace.{u}} [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]

def reducedPull (f : C(A,B)) (h : f A.point = B.point) : reduced ℂ B →+ reduced ℂ A :=
  ((pb f).comp (BundleKSpec.evaluation ℂ B.point).ker.subtype).codRestrict _ (by
    intro z
    have he : BundleKSpec.rankAt ℂ A.point (pb f z.val) = BundleKSpec.rankAt ℂ B.point z.val := by
      obtain ⟨E,n,eq⟩ := normal z.val
      rw [eq,map_sub,pb_of,pb_of,map_sub,map_sub,rankBundle,rankBundle,rankBundle,rankBundle]
      change (E.rank (f A.point) : ℤ) - n = (E.rank B.point : ℤ) - n
      rw [h]
    change BundleKSpec.rankAt ℂ A.point (pb f z.val) • line Unit = 0
    rw [he]
    exact z.property)

def reducedEquiv (h : A ≃ₜ B) (e : h A.point = B.point) : reduced ℂ B ≃+ reduced ℂ A where
  toFun := reducedPull (A := A) (B := B) ⟨h,h.continuous⟩ e
  invFun := reducedPull (A := B) (B := A) ⟨h.symm,h.symm.continuous⟩ (h.symm_apply_eq.mpr e.symm)
  left_inv z := by
    apply Subtype.ext
    change pb (⟨h.symm,h.symm.continuous⟩ : C(B,A)) (pb (⟨h,h.continuous⟩ : C(A,B)) z.val) = _
    rw [pb_comp,show (⟨h,h.continuous⟩ : C(A,B)).comp ⟨h.symm,h.symm.continuous⟩ =
      ContinuousMap.id B from ContinuousMap.ext h.apply_symm_apply,pb_id]
  right_inv z := by
    apply Subtype.ext
    change pb (⟨h,h.continuous⟩ : C(A,B)) (pb (⟨h.symm,h.symm.continuous⟩ : C(B,A)) z.val) = _
    rw [pb_comp,show (⟨h.symm,h.symm.continuous⟩ : C(B,A)).comp ⟨h,h.continuous⟩ =
      ContinuousMap.id A from ContinuousMap.ext h.symm_apply_apply,pb_id]
  map_add' := map_add _
end

theorem comparison_exists (P : Pair.{u}) (n : ℕ) : ∃ e, Comparison P n e := by
  let C := cube P n
  let B := suspended n (space P)
  obtain ⟨h,he,hq⟩ := modelEquiv (cubeModel P n)
  let : CompactSpace (space C) := compactPair C.closed
  let : T2Space (space C) := hausdorffPair C.closed
  let : CompactSpace B := h.compactSpace
  let : T2Space B := h.t2Space
  let a := reducedEquiv (A := space C) (B := B) h he
  let e := a.toEquiv.trans (idx C).symm
  have ha (x : D P n) : idx C (e x) = a x := (idx C).apply_symm_apply _
  refine ⟨e,?_,h,pb (⟨h,h.continuous⟩ : C(space C,B)),he,fun v x => hq (v,x),pb_of _,?_⟩
  · intro x y
    apply (idx C).injective
    rw [idx_add,ha,ha,ha,map_add]
  · intro z t
    change e z = RelativeKSpec.mk t ↔ _
    rw [← (idx C).injective.eq_iff,ha,eq_comm]
    exact (gluing C.sub C.closed).choose_spec.choose_spec.2.2.2 t (a z)

def compareK : Compare.{u} := fun P n => (comparison_exists P n).choose
theorem comparison (P : Pair.{u}) (n : ℕ) : Comparison P n (compareK P n) :=
  (comparison_exists P n).choose_spec


abbrev R (P : Pair.{u}) := reduced ℂ (space P)

def res (P Q : Pair.{u}) (f : C(P.space,Q.space)) (h : Set.MapsTo f P.sub Q.sub) :
    R Q →+ R P :=
  AddMonoidHom.mk' (fun x => idx P (pullback P Q f h ((idx Q).symm x))) (by
    intro x y
    have a : (idx Q).symm (x+y) = RelativeKSpec.add ((idx Q).symm x) ((idx Q).symm y) := by
      apply (idx Q).injective
      rw [idx_add]; simp
    rw [a,pullback_add,idx_add])

lemma res_idx (P Q : Pair.{u}) f h x :
    res P Q f h (idx Q x) = idx P (pullback P Q f h x) := by
  change idx P (pullback P Q f h ((idx Q).symm (idx Q x))) = _
  rw [Equiv.symm_apply_apply]

lemma res_comp (P Q S : Pair.{u}) f g h l x :
    res P Q f h (res Q S g l x) = res P S (g.comp f) (l.comp h) x := by
  obtain ⟨a,rfl⟩ := (idx S).surjective x
  rw [res_idx,res_idx,res_idx,pull_comp]

lemma res_id (P : Pair.{u}) (x : R P) :
    res P P (ContinuousMap.id _) (fun _ h => h) x = x := by
  obtain ⟨a,rfl⟩ := (idx P).surjective x
  obtain ⟨a⟩ := a
  rw [res_idx]
  congr 1
  apply (pullback_iff P P _ _ a _).mpr
  exact ⟨a,⟨⟨fun _ => LinearEquiv.refl _ _,by intro T _ f v h; exact h,
    by intro T _ f v h; exact h⟩,⟨fun _ => LinearEquiv.refl _ _,by intro T _ f v h; exact h,
    by intro T _ f v h; exact h⟩,fun _ _ => rfl⟩,rfl⟩

lemma res_eq (P Q : Pair.{u}) {f g : C(P.space,Q.space)} {h l}
    (e : ∀ x, f x = g x) (x : R Q) : res P Q f h x = res P Q g l x := by
  cases ContinuousMap.ext e
  rfl

def boxK (P Q : Pair.{u}) (x : R P) (y : R Q) : R (prod P Q) :=
  idx _ (multiply P Q ((idx P).symm x) ((idx Q).symm y))

lemma boxK_idx (P Q : Pair.{u}) a b :
    boxK P Q (idx P a) (idx Q b) = idx _ (multiply P Q a b) := by simp [boxK]

lemma boxK_left (P Q : Pair.{u}) x y z :
    boxK P Q (x+y) z = boxK P Q x z + boxK P Q y z := by
  obtain ⟨a,rfl⟩ := (idx P).surjective x
  obtain ⟨b,rfl⟩ := (idx P).surjective y
  obtain ⟨c,rfl⟩ := (idx Q).surjective z
  rw [← idx_add,boxK_idx,boxK_idx,boxK_idx,bilinear_left multiply_computes distributes,idx_add]

lemma boxK_swap (P Q : Pair.{u}) x y :
    boxK P Q x y = res (prod P Q) (prod Q P) ⟨Prod.swap,continuous_swap⟩
      (fun _ i => Or.symm i) (boxK Q P y x) := by
  obtain ⟨a,rfl⟩ := (idx P).surjective x
  obtain ⟨b,rfl⟩ := (idx Q).surjective y
  rw [boxK_idx,boxK_idx,res_idx,symmetry multiply_computes P Q]

lemma boxK_right (P Q : Pair.{u}) x y z :
    boxK P Q x (y+z) = boxK P Q x y + boxK P Q x z := by
  rw [boxK_swap P Q,boxK_left,map_add,boxK_swap P Q x y,boxK_swap P Q x z]

lemma boxK_nat (P Q U V : Pair.{u}) f h g l x y :
    boxK P Q (res P U f h x) (res Q V g l y) =
    res (prod P Q) (prod U V) (f.prodMap g)
      (fun _ i => Or.imp (fun j => h j) (fun j => l j) i) (boxK U V x y) := by
  obtain ⟨a,rfl⟩ := (idx U).surjective x
  obtain ⟨b,rfl⟩ := (idx V).surjective y
  rw [res_idx,res_idx,boxK_idx,boxK_idx,res_idx,natural multiply_computes]

lemma boxK_assoc (P Q S : Pair.{u}) x y z :
    boxK (prod P Q) S (boxK P Q x y) z =
    res (prod (prod P Q) S) (prod P (prod Q S)) (assocMap P Q S) (assocMaps P Q S)
      (boxK P (prod Q S) x (boxK Q S y z)) := by
  obtain ⟨a,rfl⟩ := (idx P).surjective x
  obtain ⟨b,rfl⟩ := (idx Q).surjective y
  obtain ⟨c,rfl⟩ := (idx S).surjective z
  rw [boxK_idx,boxK_idx,boxK_idx,boxK_idx,res_idx,associative]
  rfl

def coordK (P : Pair.{u}) (n : ℕ) : D P n ≃+ R (cube P n) where
  toEquiv := (compareK P n).trans (idx _)
  map_add' x y := (congrArg (idx _) ((comparison P n).1 x y)).trans (idx_add _ _ _)

local notation "ex" => ext compareK pullback multiply
local notation "pr" => Products.pull compareK pullback
local notation "cu" => cup compareK pullback multiply

lemma ex_eq (P Q : Pair.{u}) m n x y :
    coordK _ _ (ex P Q m n x y) = sign m n • res _ _ (split P Q m n) (splits P Q m n)
      (boxK _ _ (coordK P m x) (coordK Q n y)) := by
  unfold Products.ext
  rw [map_zsmul]
  simp only [coordK,AddEquiv.coe_mk,Equiv.trans_apply,Equiv.apply_symm_apply,boxK_idx,res_idx]

lemma pr_eq (P Q : Pair.{u}) n f h x :
    coordK _ _ (pr P Q n f h x) = res (cube P n) (cube Q n)
      ((ContinuousMap.id (Cube n)).prodMap f) (fun _ i => Or.imp id (fun j => h j) i)
      (coordK Q n x) := by
  simp only [Products.pull,coordK,AddEquiv.coe_mk,Equiv.trans_apply,Equiv.apply_symm_apply,res_idx]

lemma ext_left (P Q : Pair.{u}) m n x y z :
    ex P Q m n (x+y) z = ex P Q m n x z + ex P Q m n y z := by
  apply (coordK _ _).injective
  rw [map_add,ex_eq,ex_eq,ex_eq,map_add,boxK_left,map_add,smul_add]

lemma ext_right (P Q : Pair.{u}) m n x y z :
    ex P Q m n x (y+z) = ex P Q m n x y + ex P Q m n x z := by
  apply (coordK _ _).injective
  rw [map_add,ex_eq,ex_eq,ex_eq,map_add,boxK_right,map_add,smul_add]

lemma ext_nat (P Q U V : Pair.{u}) m n f h g l x y :
    ex P Q m n (pr P U m f h x) (pr Q V n g l y) =
    pr (prod P Q) (prod U V) _ (f.prodMap g)
      (fun _ i => Or.imp (fun j => h j) (fun j => l j) i) (ex U V m n x y) := by
  apply (coordK _ _).injective
  rw [ex_eq,pr_eq,pr_eq,boxK_nat,res_comp,pr_eq,ex_eq,map_zsmul,res_comp]
  rfl


def reindex (P : Pair.{u}) {m n : ℕ} (h : m = n) :
    C((cube P n).space,(cube P m).space) :=
  ⟨fun p => (fun i => p.1 (Fin.cast h i),p.2),
    (continuous_pi fun _i => (continuous_apply _).comp continuous_fst).prodMk continuous_snd⟩

lemma reindex_sub (P : Pair.{u}) {m n : ℕ} (h : m = n) :
    Set.MapsTo (reindex P h) (cube P n).sub (cube P m).sub := by
  subst n
  exact fun _ a => a

lemma cast_eq (P : Pair.{u}) {m n : ℕ} (h : m = n) x :
    coordK P n (degCast P h x) =
      res (cube P n) (cube P m) (reindex P h) (reindex_sub P h) (coordK P m x) := by
  subst n
  exact (res_id _ _).symm

lemma sign_assoc (m n k : ℕ) : sign (m+n) k * sign m n = sign m (n+k) * sign n k := by
  unfold sign
  rw [← pow_add,← pow_add, Nat.add_mul,Nat.mul_add]
  congr 1
  omega

lemma boxK_l (P Q U : Pair.{u}) (s : ℤ) f h x y :
    boxK P Q (s • res P U f h x) y =
    s • res (prod P Q) (prod U Q) (f.prodMap (ContinuousMap.id _))
      (fun _ i => Or.imp (fun j => h j) id i) (boxK U Q x y) := by
  have z := map_zsmul (AddMonoidHom.mk' (fun w => boxK P Q w y)
    (fun a b => boxK_left P Q a b y)) s (res P U f h x)
  exact z.trans (congrArg (s • ·) (by
    have e := boxK_nat P Q U Q f h (ContinuousMap.id _) (fun _ j => j) x y
    rw [res_id] at e
    exact e))

lemma boxK_r (P Q V : Pair.{u}) (s : ℤ) g l x y :
    boxK P Q x (s • res Q V g l y) =
    s • res (prod P Q) (prod P V) ((ContinuousMap.id _).prodMap g)
      (fun _ i => Or.imp id (fun j => l j) i) (boxK P V x y) := by
  have z := map_zsmul (AddMonoidHom.mk' (boxK P Q x)
    (boxK_right P Q x)) s (res Q V g l y)
  exact z.trans (congrArg (s • ·) (by
    have e := boxK_nat P Q P V (ContinuousMap.id _) (fun _ j => j) g l x y
    rw [res_id] at e
    exact e))

lemma ext_assoc (P Q S : Pair.{u}) m n k x y z :
    degCast _ (Nat.add_assoc m n k) (ex (prod P Q) S _ k (ex P Q m n x y) z) =
    pr (prod (prod P Q) S) (prod P (prod Q S)) _ (assocMap P Q S) (assocMaps P Q S)
      (ex P (prod Q S) m _ x (ex Q S n k y z)) := by
  apply (coordK _ _).injective
  rw [cast_eq,pr_eq,ex_eq,ex_eq,ex_eq,ex_eq,boxK_l,boxK_r,boxK_assoc]
  simp only [map_zsmul,res_comp,smul_smul,sign_assoc]
  congr 1
  apply res_eq
  rintro ⟨v,⟨a,b⟩,c⟩
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
  · funext i; rfl
  · funext i; rfl
  · funext i
    apply congrArg v
    apply Fin.ext
    simp [Nat.add_assoc]

lemma cup_assoc (P : Pair.{u}) m n k x y z :
    degCast _ (Nat.add_assoc m n k) (cu P _ k (cu P m n x y) z) =
      cu P m _ x (cu P n k y z) := by
  apply (coordK _ _).injective
  unfold cup
  rw [cast_eq,pr_eq,pr_eq,ex_eq,ex_eq,pr_eq,pr_eq,ex_eq,ex_eq]
  simp only [map_zsmul,res_comp]
  rw [boxK_l,boxK_r,boxK_assoc]
  simp only [map_zsmul,res_comp,smul_smul,sign_assoc]
  congr 1
  apply res_eq
  rintro ⟨v,a⟩
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
  · funext i; rfl
  · funext i; rfl
  · funext i
    apply congrArg v
    apply Fin.ext
    simp [Nat.add_assoc]


open RelativeKSpec (inc single ofBundles Identification)
local notation "Bun" => PlaneBundle ℂ

instance spaceCompact (P : Pair.{u}) : CompactSpace (space P) := compactPair P.closed
instance spaceT2 (P : Pair.{u}) : T2Space (space P) := hausdorffPair P.closed

def forgetR (P : Pair.{u}) : R P →+ K0 P.space :=
  (pb (collapse P.sub P.closed)).comp (BundleKSpec.evaluation ℂ (space P).point).ker.subtype

lemma forget_idx (P : Pair.{u}) (x : K P) : forgetR P (idx P x) = forgetK P x :=
  DFunLike.congr_fun ((BundleGroup.pull (collapse P.sub P.closed)).unique (pb_of _)
    (show Pulls _ (forgetMap P) from (gluing P.sub P.closed).choose_spec.choose_spec.1)) _

lemma forget_res (P Q : Pair.{u}) f h x :
    forgetR P (res P Q f h x) = pb f (forgetR Q x) := by
  obtain ⟨a,rfl⟩ := (idx Q).surjective x
  obtain ⟨E,F,i⟩ := presentation Q a
  rw [res_idx,forget_idx,forget_idx,presented_value i,presented_value (present_pull f h i),
    map_sub,pb_of,pb_of]

lemma sumK {X : Type u} [TopologicalSpace X] (E F : Bun X) :
    ofBundle (E.sum F) = ofBundle E + ofBundle F := BundleK.ofBundle_sum _ _
lemma isoK {X : Type u} [TopologicalSpace X] {E F : Bun X} (i : E.Iso F) :
    ofBundle E = ofBundle F := BundleK.ofBundle_iso i

lemma forget_mul (P Q : Pair.{u}) x y :
    forgetR (prod P Q) (boxK P Q x y) = cross (forgetR P x) (forgetR Q y) := by
  obtain ⟨a,rfl⟩ := (idx P).surjective x
  obtain ⟨b,rfl⟩ := (idx Q).surjective y
  obtain ⟨E,F,i⟩ := presentation P a
  obtain ⟨G,H,j⟩ := presentation Q b
  erw [boxK_idx,forget_idx,forget_idx,forget_idx,presented_value i,presented_value j,
    presented_value (present_mul i j),sumK,sumK]
  simp only [map_sub,AddMonoidHom.sub_apply,cross_of]
  abel

def seamOfIso (P : Pair.{u}) (E F : Bun P.space)
    (i : (E.pullback (inc P.sub)).Iso (F.pullback (inc P.sub))) :
    Identification (single E) (single F) (inc P.sub) (inc P.sub) where
  e := (isoId i).e
  cont := by
    intro T _ x v hv
    exact (pulled F _ x x.continuous _).mp ((isoId i).cont x v
      ((pulled E _ x x.continuous v).mpr hv))
  back := by
    intro T _ x v hv
    exact (pulled E _ x x.continuous _).mp ((isoId i).back x v
      ((pulled F _ x x.continuous v).mpr hv))

lemma kernelLift (P : Pair.{u}) (z : K0 P.space) [CompactSpace P.sub] (h : pb (inc P.sub) z = 0)
    : ∃ x, forgetR P x = z := by
  obtain ⟨E,r,rfl⟩ := normal z
  let F := PlaneBundle.trivial ℂ P.space r
  erw [map_sub,pb_of,pb_of,isoK (pullTrivial _ _)] at h
  obtain ⟨n,⟨e⟩⟩ := Classification.stableTriv h
  let T := PlaneBundle.trivial ℂ P.space n
  let f := inc P.sub
  let i := isoTrans (pullSum E T f) (isoTrans (sumIso (isoRefl _) (pullTrivial f n))
    (isoTrans e (isoSymm (isoTrans (pullSum F T f)
      (sumIso (pullTrivial f r) (pullTrivial f n))))))
  let a := ofBundles _ _ (seamOfIso P (E.sum T) (F.sum T) i)
  refine ⟨idx P (RelativeKSpec.mk a),?_⟩
  erw [forget_idx,forgetK_mk P a _ _ (atomRep _) (atomRep _),sumK,
    sumK,add_sub_add_right_eq_sub]

lemma res_val (P Q : Pair.{u}) (f : C(P.space,Q.space)) h (g : C(space P,space Q))
    (eq : ∀ x, collapse Q.sub Q.closed (f x) = g (collapse P.sub P.closed x))
    (pt : (space Q).point = g (space P).point) (x : R Q) :
    (res P Q f h x).val = pb g x.val := by
  obtain ⟨a,rfl⟩ := (idx Q).surjective x
  obtain ⟨a⟩ := a
  obtain ⟨b,i⟩ := restrict_exists a f h
  change (res P Q f h (idx Q (RelativeKSpec.mk a))).val = _
  obtain ⟨G,n,d,v⟩ := idx_graph Q a
  rw [res_idx,(pullback_iff P Q f h a _).mpr ⟨b,i,rfl⟩,
    Classification.value (idx_graph P b) (Classification.restrictDesc i g eq pt d)]
  change _ = pb g (idx Q (RelativeKSpec.mk a)).val
  erw [v,map_sub,pb_of,pb_of,isoK (pullTrivial _ _)]


section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

lemma detectTwo (A : Set X) (ha : IsClosed A) [CompactSpace A]
    (f : C(X,X)) (hf : ∀ x, x ∈ A → f x ∈ A) (hg : ∀ x, x ∉ A → f x = x)
    (z : K0 X) (e : pb (inc A) z = 0) (d : pb f z = 0) : z = 0 := by
  let P : Pair := ⟨X,A,ha⟩
  obtain ⟨x,rfl⟩ := kernelLift P z e
  let := compactPair ha
  let := hausdorffPair ha
  change pb (collapse A ha) x.val = 0
  change pb f (pb (collapse A ha) x.val) = 0 at d
  have h : (collapse A ha).comp f = collapse A ha := by
    ext t
    by_cases i : t ∈ A
    · exact (collapse_on ha ⟨_,hf t i⟩).trans (collapse_on ha ⟨_,i⟩).symm
    · exact congrArg (collapse A ha) (hg t i)
  rw [pb_comp,h] at d
  exact d

lemma disjointPull (p : Y) (f g k : C(X,Y))
    (h : ∀ x, (f x = p ∧ k x = g x) ∨ (g x = p ∧ k x = f x)) (z : K0 Y) :
    pb f z + pb g z = pb k z + pb (ContinuousMap.const X p) z := by
  classical
  let W := boundary ({p} : Set Y) ({p} : Set Y)
  have hw : IsClosed W := (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw.isCompact
  let a : C(W,Y) := ⟨fun w => w.val.1,by fun_prop⟩
  let b : C(W,Y) := ⟨fun w => w.val.2,by fun_prop⟩
  let A := {w : W | a w = p}
  have ha : IsClosed A := isClosed_eq a.continuous continuous_const
  let : CompactSpace A := isCompact_iff_compactSpace.mp ha.isCompact
  have hb : IsClosed {w : W | b w = p} := isClosed_eq b.continuous continuous_const
  have he (w : W) (i : w ∉ A) : b w = p := Or.resolve_left w.property i
  let c : C(W,Y) := ⟨fun w => if a w = p then b w else a w,by
    apply Continuous.if _ b.continuous a.continuous
    intro w i
    have e : a w = p := ha.frontier_subset i
    have j : w ∈ closure Aᶜ := by rw [frontier_eq_closure_inter_closure] at i; exact i.2
    exact ((closure_minimal (fun t ht => he t ht) hb) j : b w = p).trans e.symm⟩
  let r : C(W,W) := ⟨fun w => ⟨(a w,p),Or.inr rfl⟩,by fun_prop⟩
  have eq : pb a z + pb b z = pb c z + pb (ContinuousMap.const W p) z := by
    apply sub_eq_zero.mp
    apply detectTwo A ha r (fun _ i => i) (fun w i => Subtype.ext (Prod.ext rfl (he w i).symm))
    · have i : a.comp (inc A) = ContinuousMap.const A p := ContinuousMap.ext fun w => w.property
      have j : c.comp (inc A) = b.comp (inc A) :=
        ContinuousMap.ext fun w => ite_eq_left (show a w.val = p from w.property)
      rw [map_sub,map_add,map_add,pb_comp,pb_comp,pb_comp,pb_comp,i,j,add_comm]; exact sub_self _
    · have i : c.comp r = a := by
        ext w
        change (if a w = p then p else a w) = a w
        split <;> simp_all
      rw [map_sub,map_add,map_add,pb_comp,pb_comp,pb_comp,pb_comp,i]
      exact sub_self _
  let l : C(X,W) := ⟨fun x => ⟨(f x,g x),(h x).imp And.left And.left⟩,by fun_prop⟩
  have el : c.comp l = k := by
    ext x
    change (if f x = p then g x else f x) = _
    rcases h x with ⟨i,j⟩|⟨i,j⟩
    · rw [ite_eq_left i,j]
    · rw [j,i]; split <;> simp_all
  have d := congrArg (pb l) eq
  rw [map_add,map_add,pb_comp,pb_comp,pb_comp,pb_comp,el] at d
  exact d
end

lemma res_hom (P Q : Pair.{u}) {f g : C(P.space,Q.space)} {h l}
    (H : C(P.space × I,Q.space)) (a : ∀ x, H (x,0) = f x) (b : ∀ x, H (x,1) = g x)
    (c : ∀ x ∈ P.sub, ∀ t, H (x,t) ∈ Q.sub) (z : R Q) :
    res P Q f h z = res P Q g l z := by
  let U : Pair := ⟨P.space × I, Prod.fst ⁻¹' P.sub,P.closed.preimage continuous_fst⟩
  let j := RelativeKSpec.endpoint P.space
  have u (x : R U) : res P U (j 0) (fun _ i => i) x = res P U (j 1) (fun _ i => i) x := by
    obtain ⟨v,rfl⟩ := (idx U).surjective x
    obtain ⟨v⟩ := v
    obtain ⟨r,i⟩ := restrict_exists (A := P.sub) v (j 0) (fun _ i => i)
    obtain ⟨s,k⟩ := restrict_exists (A := P.sub) v (j 1) (fun _ i => i)
    rw [res_idx,res_idx]
    apply congrArg (idx P)
    exact ((pullback_iff P U _ _ v _).mpr ⟨r,i,rfl⟩).trans
      ((show RelativeKSpec.mk r = RelativeKSpec.mk s from
        Quotient.sound (RelativeKSpec.Rel.path ⟨v,i,k⟩)).trans
          ((pullback_iff P U _ _ v _).mpr ⟨s,k,rfl⟩).symm)
  have e := u (res U Q H (fun p i => c p.1 i p.2) z)
  rw [res_comp,res_comp] at e
  exact (res_eq P Q (fun x => (a x).symm) z).trans (e.trans (res_eq P Q b z))

lemma pb_const (P Q : Pair.{u}) (z : R Q) :
    pb (ContinuousMap.const (space P) (space Q).point) z.val = 0 := by
  obtain ⟨G,e⟩ := reducedNormal Q.closed z
  let f := ContinuousMap.const (space P) (space Q).point
  let y := (space Q).point
  have i : ofBundle (PlaneBundle.trivial ℂ (space P) (G.rank y)) = ofBundle (G.pullback f) := by
    apply value_of_continuous (fun _ => (frame G y).toLinearEquiv)
    intro T _ x hx v hv
    exact (pulled G f x hx _).mpr ((fixedGood G y _).mpr
      ((frame G y).continuous.comp ((trivialGood _ x hx v).mp hv)))
  rw [e,map_sub,pb_of,pb_of,isoK (pullTrivial _ _),i,sub_self]

lemma disjointRes (P Q : Pair.{u}) {f g k : C(P.space,Q.space)} {a b c}
    (h : ∀ x, (f x ∈ Q.sub ∧ k x = g x) ∨ (g x ∈ Q.sub ∧ k x = f x)) (z : R Q) :
    res P Q f a z + res P Q g b z = res P Q k c z := by
  let d := collapse Q.sub Q.closed
  have lift (s : C(P.space,Q.space)) (i : Set.MapsTo s P.sub Q.sub) :=
    (spaceModel P).lift (d.comp s) (space Q).point (fun x j => collapse_on Q.closed ⟨_,i j⟩)
  obtain ⟨F,hf,ef⟩ := lift f a
  obtain ⟨G,hg,eg⟩ := lift g b
  obtain ⟨L,hl,el⟩ := lift k c
  apply Subtype.ext
  rw [AddSubgroup.coe_add,res_val P Q f a F (fun x => (hf x).symm) ef.symm,
    res_val P Q g b G (fun x => (hg x).symm) eg.symm,
    res_val P Q k c L (fun x => (hl x).symm) el.symm]
  have u : ∀ x, (F x = (space Q).point ∧ L x = G x) ∨
      (G x = (space Q).point ∧ L x = F x) := by
    intro x
    rcases (spaceModel P).onto x with rfl|⟨t,rfl⟩
    · exact .inl ⟨ef,el.trans eg.symm⟩
    rw [hf,hg,hl]
    rcases h t with ⟨i,j⟩|⟨i,j⟩
    · exact .inl ⟨collapse_on Q.closed ⟨_,i⟩,congrArg d j⟩
    · exact .inr ⟨collapse_on Q.closed ⟨_,i⟩,congrArg d j⟩
  rw [disjointPull _ _ _ _ u,pb_const,add_zero]

lemma zeroRes (P Q : Pair.{u}) {f : C(P.space,Q.space)} {h}
    (a : ∀ x, f x ∈ Q.sub) (z : R Q) : res P Q f h z = 0 := by
  have d := disjointRes P Q (f := f) (g := f) (k := f) (a := h) (b := h) (c := h)
    (fun x => .inl ⟨a x,rfl⟩) z
  exact add_left_cancel (d.trans (add_zero _).symm)

def clip (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x
@[fun_prop] lemma clip_cont : Continuous clip := by unfold clip; fun_prop
lemma clip_zero {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  apply Subtype.ext
  simp [clip,Set.projIcc,min_eq_right (h.trans zero_le_one),max_eq_left h]
lemma clip_one {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  apply Subtype.ext
  simp [clip,Set.projIcc,min_eq_left h]
@[simp] lemma clip_val (x : I) : clip x = x := by
  apply Subtype.ext
  simp [clip,Set.projIcc,min_eq_right x.property.2,max_eq_right x.property.1]

def changeAt (P : Pair.{u}) (n : ℕ) (i : Fin n) (f : C(I,I)) :
    C((cube P n).space,(cube P n).space) :=
  ⟨fun x => (fun j => if j = i then f (x.1 i) else x.1 j,x.2),
    (continuous_pi fun j => by
      by_cases h : j = i
      · simp only [ite_eq_left h]; exact f.continuous.comp ((continuous_apply i).comp continuous_fst)
      · simp only [ite_eq_right h]; exact (continuous_apply j).comp continuous_fst).prodMk continuous_snd⟩

lemma change_sub (P : Pair.{u}) (n : ℕ) (i : Fin n) (f : C(I,I))
    (e : ∀ t, t = 0 ∨ t = 1 → f t = 0 ∨ f t = 1) :
    Set.MapsTo (changeAt P n i f) (cube P n).sub (cube P n).sub := by
  rintro p (⟨j,h⟩|h)
  · left
    refine ⟨j,?_⟩
    by_cases a : j = i
    · subst j; simpa [changeAt] using e _ h
    · simpa [changeAt,a] using h
  · exact .inr h


def blend (f g : C(I,I)) (s : I) : C(I,I) :=
  ⟨fun t => clip (f t + (s : ℝ) * ((g t : ℝ) - (f t : ℝ))),by fun_prop⟩

lemma change_hom (P : Pair.{u}) (n : ℕ) (i : Fin n) (f g : C(I,I)) {a b}
    (e : ∀ t, t = 0 ∨ t = 1 → f t = g t ∧ (g t = 0 ∨ g t = 1)) (z : R (cube P n)) :
    res (cube P n) (cube P n) (changeAt P n i f) a z =
    res (cube P n) (cube P n) (changeAt P n i g) b z := by
  let H : C((cube P n).space × I,(cube P n).space) :=
    ⟨fun p => changeAt P n i (blend f g p.2) p.1,
      (continuous_pi fun j => by
        by_cases h : j = i
        · simp only [ContinuousMap.coe_mk,ite_eq_left h,blend]; fun_prop
        · simp only [ite_eq_right h]; fun_prop).prodMk continuous_fst.snd⟩
  apply res_hom _ _ H
  · intro x
    have d : blend f g 0 = f := by ext t; simp [blend]
    change changeAt P n i (blend f g 0) x = _
    rw [d]
  · intro x
    have d : blend f g 1 = g := by
      apply ContinuousMap.ext
      intro t
      simp [blend]
    change changeAt P n i (blend f g 1) x = _
    rw [d]
  · intro p h s
    apply change_sub P n i (blend f g s) _ h
    intro t ht
    simpa [blend,(e t ht).1] using (e t ht).2

lemma reflect_sub (P : Pair.{u}) (n : ℕ) (i : Fin n) :
    Set.MapsTo (reflect P n i) (cube P n).sub (cube P n).sub := by
  rintro p (⟨j,h⟩|h)
  · refine .inl ⟨j,?_⟩
    by_cases a : j = i
    · subst j; rcases h with h|h <;> simp [reflect,h]
    · simpa [reflect,a] using h
  · exact .inr h

lemma reflect_neg (P : Pair.{u}) (n : ℕ) (i : Fin n) (z : R (cube P n)) :
    res (cube P n) (cube P n) (reflect P n i) (reflect_sub P n i) z = -z := by
  let C := cube P n
  let f : C(I,I) := ⟨fun t => clip (2*(t : ℝ)),by fun_prop⟩
  let g : C(I,I) := ⟨fun t => clip (2*(1-(t : ℝ))),by fun_prop⟩
  let k : C(I,I) := ⟨fun t => min (f t) (g t),by fun_prop⟩
  let r : C(I,I) := ⟨unitInterval.symm,unitInterval.continuous_symm⟩
  have f0 : f 0 = 0 := clip_zero (by norm_num)
  have f1 : f 1 = 1 := clip_one (by norm_num)
  have g0 : g 0 = 1 := clip_one (by norm_num)
  have g1 : g 1 = 0 := clip_zero (by norm_num)
  have k0 : k 0 = 0 := by simp [k,f0,g0]
  have k1 : k 1 = 0 := by simp [k,f1,g1]
  have a := change_sub P n i f (by rintro t (rfl|rfl) <;> simp [f0,f1])
  have b := change_sub P n i g (by rintro t (rfl|rfl) <;> simp [g0,g1])
  have c := change_sub P n i k (by rintro t (rfl|rfl) <;> simp [k0,k1])
  have d := change_sub P n i (ContinuousMap.id _) (fun _ h => h)
  have l := change_sub P n i r (by rintro t (rfl|rfl) <;> simp [r])
  have u := change_sub P n i (ContinuousMap.const I 0) (fun _ _ => .inl rfl)
  have ef : res C C (changeAt P n i f) a z = z := by
    rw [change_hom P n i f (ContinuousMap.id _) (b := d)
      (by rintro t (rfl|rfl) <;> simp [f0,f1])]
    refine (res_eq C C ?_ z).trans (res_id C z)
    intro p; refine Prod.ext ?_ rfl; funext j
    change (if j = i then p.1 i else p.1 j) = p.1 j
    split <;> simp [*]
  have eg : res C C (changeAt P n i g) b z =
      res C C (reflect P n i) (reflect_sub P n i) z := by
    rw [change_hom P n i g r (b := l) (by rintro t (rfl|rfl) <;> simp [r,g0,g1])]
    apply res_eq
    exact fun p => Prod.ext (funext fun j => by
      by_cases h : j = i <;> simp [changeAt,reflect,r,h]) rfl
  have ek : res C C (changeAt P n i k) c z = 0 := by
    rw [change_hom P n i k (ContinuousMap.const I 0) (b := u)
      (by rintro t (rfl|rfl) <;> simp [k0,k1])]
    apply zeroRes; intro x; refine .inl ⟨i,.inl ?_⟩; change (if i = i then (0 : I) else x.1 i) = 0; simp
  have h : res C C (changeAt P n i f) a z + res C C (changeAt P n i g) b z =
      res C C (changeAt P n i k) c z := by
    apply disjointRes
    intro p
    rcases le_total 1 (2*(p.1 i : ℝ)) with j|j
    · have e : f (p.1 i) = 1 := clip_one j
      left
      refine ⟨.inl ⟨i,.inr ?_⟩, Prod.ext ?_ rfl⟩
      · change (if i = i then f (p.1 i) else p.1 i) = 1; simp [e]
      · funext w
        change (if w = i then min (f (p.1 i)) (g (p.1 i)) else p.1 w) = (if w = i then g (p.1 i) else p.1 w)
        rw [e,min_eq_right (show g (p.1 i) ≤ 1 from (g (p.1 i)).property.2)]
    · have e : g (p.1 i) = 1 := clip_one (by linarith)
      right
      refine ⟨.inl ⟨i,.inr ?_⟩, Prod.ext ?_ rfl⟩
      · change (if i = i then g (p.1 i) else p.1 i) = 1; simp [e]
      · funext w
        change (if w = i then min (f (p.1 i)) (g (p.1 i)) else p.1 w) = (if w = i then f (p.1 i) else p.1 w)
        rw [e,min_eq_left (show f (p.1 i) ≤ 1 from (f (p.1 i)).property.2)]
  rw [ef,eg,ek] at h
  exact eq_neg_of_add_eq_zero_right h


def turnX (s x y : I) : ℝ :=
  (1-s.val)*(x.val-1/2) + s.val*(y.val-1/2)
def turnY (s x y : I) : ℝ :=
  (1-s.val)*(y.val-1/2) - s.val*(x.val-1/2)
def scale (s : I) : ℝ := (1-s.val)^2 + s.val^2
lemma scale_pos (s : I) : 0 < scale s := by
  unfold scale
  nlinarith [sq_nonneg (s.val-1/2)]
def turn (s : I) (x : ℝ) : I := clip (x / scale s + 1/2)

lemma turn_bound (s : I) (x : ℝ) (h : ¬ (turn s x = 0 ∨ turn s x = 1)) :
    -(scale s / 2) < x ∧ x < scale s / 2 := by
  have a : 0 < x / scale s + 1/2 := lt_of_not_ge fun i => h (.inl (clip_zero i))
  have b : x / scale s + 1/2 < 1 := lt_of_not_ge fun i => h (.inr (clip_one i))
  constructor
  · linarith [(lt_div_iff₀ (scale_pos s)).mp (show -(1/2) < x / scale s by linarith)]
  · linarith [(div_lt_iff₀ (scale_pos s)).mp (show x / scale s < 1/2 by linarith)]

lemma turn_edge (s x y : I) (e : (x = 0 ∨ x = 1) ∨ (y = 0 ∨ y = 1)) :
    (turn s (turnX s x y) = 0 ∨ turn s (turnX s x y) = 1) ∨
    (turn s (turnY s x y) = 0 ∨ turn s (turnY s x y) = 1) := by
  by_contra! h
  have a := turn_bound s (turnX s x y) (not_or.mpr h.1)
  have b := turn_bound s (turnY s x y) (not_or.mpr h.2)
  have avg {v w : ℝ} (i : v < scale s / 2) (j : w < scale s / 2) :
      (1-s.val)*v + s.val*w < scale s / 2 := by
    rcases eq_or_lt_of_le s.property.1 with hs|hs
    · rw [← hs]; simpa
    · linarith [mul_lt_mul_of_pos_left j hs,
        mul_le_mul_of_nonneg_left i.le (sub_nonneg.mpr s.property.2)]
  have eqx : (1-s.val)*turnX s x y + s.val*(-turnY s x y) = scale s*(x.val-1/2) := by
    unfold scale turnX turnY; ring
  have eqy : (1-s.val)*turnY s x y + s.val*turnX s x y = scale s*(y.val-1/2) := by
    unfold scale turnX turnY; ring
  rcases e with (e|e)|(e|e)
  · conv_rhs at eqx => rw [e]; simp
    linarith only [eqx,avg (neg_lt.mp a.1) b.2]
  · conv_rhs at eqx => rw [e]; simp
    linarith only [eqx,avg a.2 (neg_lt.mp b.1)]
  · conv_rhs at eqy => rw [e]; simp
    linarith only [eqy,avg (neg_lt.mp b.1) (neg_lt.mp a.1)]
  · conv_rhs at eqy => rw [e]; simp
    linarith only [eqy,avg b.2 a.2]


def permute (P : Pair.{u}) {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    C((cube P n).space,(cube P n).space) :=
  ⟨fun p => (p.1 ∘ perm,p.2),
    (continuous_pi fun i => (continuous_apply (perm i)).comp continuous_fst).prodMk continuous_snd⟩

lemma perm_sub (P : Pair.{u}) {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    Set.MapsTo (permute P perm) (cube P n).sub (cube P n).sub := by
  rintro p (⟨i,h⟩|h)
  · refine .inl ⟨perm.symm i,?_⟩
    change p.1 (perm (perm.symm i)) = 0 ∨ p.1 (perm (perm.symm i)) = 1
    rwa [perm.apply_symm_apply]
  · exact .inr h

def spin {n : ℕ} (i j : Fin n) (s : I) (v : Cube n) : Cube n := fun l =>
  if l = i then turn s (turnX s (v i) (v j))
  else if l = j then turn s (turnY s (v i) (v j)) else v l

lemma spin_edge {n : ℕ} {i j : Fin n} (ij : i ≠ j) (s : I) (v : Cube n)
    (a : face v) : face (spin i j s v) := by
  by_cases e : (v i = 0 ∨ v i = 1) ∨ (v j = 0 ∨ v j = 1)
  · rcases turn_edge s _ _ e with h|h
    · exact ⟨i,by simpa [spin] using h⟩
    · exact ⟨j,by simpa [spin,Ne.symm ij] using h⟩
  obtain ⟨l,h⟩ := a
  have li : l ≠ i := fun t => e (.inl (t ▸ h))
  have lj : l ≠ j := fun t => e (.inr (t ▸ h))
  exact ⟨l,by simpa [spin,li,lj] using h⟩

lemma spin_zero {n : ℕ} (i j : Fin n) (v : Cube n) : spin i j 0 v = v := by
  funext l
  by_cases a : l = i
  · subst l; simp [spin,turn,turnX,scale]
  by_cases b : l = j
  · subst l; simp [spin,a,turn,turnY,scale]
  simp [spin,a,b]

lemma spin_one {n : ℕ} {i j : Fin n} (ij : i ≠ j) (v : Cube n) :
    spin i j 1 v = fun l => if l = j then unitInterval.symm (v (Equiv.swap i j l))
      else v (Equiv.swap i j l) := by
  funext l
  by_cases a : l = i
  · subst l; simp [spin,ij,turn,turnX,scale]
  by_cases b : l = j
  · subst l
    have u : turn 1 (turnY 1 (v i) (v j)) = unitInterval.symm (v i) := by
      unfold turn
      rw [show turnY 1 (v i) (v j) / scale 1 + 1/2 = (unitInterval.symm (v i) : ℝ) by
        simp [turnY,scale,unitInterval.symm]; ring,clip_val]
    simp [spin,a,u]
  simp [spin,a,b,Equiv.swap_apply_of_ne_of_ne a b]

lemma swap_neg (P : Pair.{u}) {n : ℕ} (i j : Fin n) (ij : i ≠ j) (z : R (cube P n)) :
    res (cube P n) (cube P n) (permute P (Equiv.swap i j)) (perm_sub P _) z = -z := by
  let C := cube P n
  let H : C((Cube n × P.space) × I,Cube n × P.space) :=
    ⟨fun p => (spin i j p.2 p.1.1,p.1.2), (continuous_pi fun l => by
      have d : ∀ p : (Cube n × P.space) × I, scale p.2 ≠ 0 := fun _ => (scale_pos _).ne'
      have sc : Continuous scale := by unfold scale; fun_prop
      unfold spin turn turnX turnY
      split_ifs <;> fun_prop (disch := exact d _)).prodMk continuous_fst.snd⟩
  have e : res C C (ContinuousMap.id _) (fun _ h => h) z =
      res C C (permute P (Equiv.swap i j)) (perm_sub P _)
        (res C C (reflect P n j) (reflect_sub P n j) z) := by
    rw [res_comp]
    exact res_hom C C H (fun x => Prod.ext (spin_zero i j x.1) rfl)
      (fun x => Prod.ext (spin_one ij x.1) rfl)
      (fun x h s => Or.imp (spin_edge ij s x.1) id h) z
  rw [res_id,reflect_neg,map_neg] at e
  exact neg_injective (e.symm.trans (neg_neg _).symm)


lemma perm_sign (P : Pair.{u}) {n : ℕ} (perm : Equiv.Perm (Fin n)) (z : R (cube P n)) :
    res (cube P n) (cube P n) (permute P perm) (perm_sub P perm) z =
      (Equiv.Perm.sign perm : ℤ) • z := by
  induction perm using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one,Units.val_one,one_smul]
    exact res_id _ z
  | swap_mul p i j h ih =>
    have a := res_comp (cube P n) (cube P n) (cube P n)
      (permute P (Equiv.swap i j)) (permute P p) (perm_sub P _) (perm_sub P _) z
    refine a.symm.trans ?_
    rw [ih,map_zsmul,swap_neg P i j h,map_mul,Equiv.Perm.sign_swap h]
    simp

def shift (m n : ℕ) := (finRotate (n+m)) ^ m

lemma rotate_val (d m : ℕ) (i : Fin d) :
    (((finRotate d)^m) i).val = (i.val + m) % d := by
  have := i.neZero
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add,ih]
    simp [← Nat.add_assoc,Nat.mod_add_mod,Nat.add_mod_mod]

lemma shift_sign (m n : ℕ) : (Equiv.Perm.sign (shift m n) : ℤ) = sign m n := by
  rw [shift,map_pow,sign_finRotate,← pow_mul,Units.val_pow_eq_pow_val]
  change (-1 : ℤ)^((n+m-1)*m) = _
  cases m with
  | zero => simp [sign]
  | succ m =>
    rw [show n + (m+1) - 1 = n + m by omega,Nat.add_mul,pow_add]
    have e : Even (m * (m+1)) := by
      rcases Nat.even_or_odd m with h|h
      · exact h.mul_right _
      · exact (h.add_one).mul_left _
    rw [e.neg_one_pow,mul_one,sign,Nat.mul_comm]

lemma shift_first (m n : ℕ) (i : Fin n) :
    shift m n (Fin.castAdd m i) = Fin.cast (Nat.add_comm m n) (Fin.natAdd m i) := by
  apply Fin.ext
  rw [shift,rotate_val]
  simp only [Fin.val_castAdd,Fin.val_cast,Fin.val_natAdd]
  rw [Nat.mod_eq_of_lt (by omega),Nat.add_comm]

lemma shift_second (m n : ℕ) (i : Fin m) :
    shift m n (Fin.natAdd n i) = Fin.cast (Nat.add_comm m n) (Fin.castAdd n i) := by
  apply Fin.ext
  rw [shift,rotate_val]
  simp only [Fin.val_castAdd,Fin.val_cast,Fin.val_natAdd]
  rw [show n + i.val + m = i.val + (n+m) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

lemma ext_swap (P Q : Pair.{u}) m n x y :
    degCast _ (Nat.add_comm m n) (ex P Q m n x y) =
    sign m n • pr (prod P Q) (prod Q P) _ ⟨Prod.swap,continuous_swap⟩
      (fun _ i => Or.symm i) (ex Q P n m y x) := by
  apply (coordK _ _).injective
  rw [cast_eq,map_zsmul,pr_eq,ex_eq,ex_eq,boxK_swap (cube P m) (cube Q n)]
  simp only [map_zsmul,res_comp]
  have t := perm_sign (prod P Q) (shift m n)
  congr 1
  rw [show sign n m = sign m n by unfold sign; rw [Nat.mul_comm],← shift_sign m n,← t,res_comp]
  apply res_eq
  rintro ⟨v,a,b⟩
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · exact funext fun i => congrArg v (shift_first m n i).symm
  · exact funext fun i => congrArg v (shift_second m n i).symm


lemma cup_comm (P : Pair.{u}) m n x y :
    degCast _ (Nat.add_comm m n) (cu P m n x y) = sign m n • cu P n m y x := by
  have a := congrArg (coordK _ _) (ext_swap P P m n x y)
  rw [cast_eq,map_zsmul,pr_eq] at a
  apply (coordK _ _).injective
  unfold cup
  rw [cast_eq,pr_eq,map_zsmul,pr_eq,res_comp]
  let d : C(P.space,(prod P P).space) := diag _
  let f := (ContinuousMap.id (Cube (n+m))).prodMap d
  have h : Set.MapsTo f (cube P (n+m)).sub (cube (prod P P) (n+m)).sub :=
    fun _ i => Or.imp id Or.inl i
  have e := congrArg (res (cube P (n+m)) (cube (prod P P) (n+m)) f h) a
  rw [res_comp,map_zsmul,res_comp] at e
  exact e

lemma forget_inj (P : Pair.{u}) (h : ExtensionProperty P.sub) :
    Function.Injective (forgetR P) := by
  intro x y
  obtain ⟨a,rfl⟩ := (idx P).surjective x
  obtain ⟨b,rfl⟩ := (idx P).surjective y
  rw [forget_idx,forget_idx]
  exact fun e => congrArg (idx P) (forgetK_injective P h e)

lemma line_cross {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (z : K0 Y) :
    cross (line X) z = pb (⟨Prod.snd,continuous_snd⟩ : C(X × Y,Y)) z := by
  let f : C(X × Y,X) := ⟨Prod.fst,continuous_fst⟩
  let g : C(X × Y,Y) := ⟨Prod.snd,continuous_snd⟩
  have e := tensorRing.unit (pb g z)
  rw [times_eq,← (tensorRing.natural f _ (pb_of f)).1,cross_nat,pb_comp] at e
  exact (pb_id _).symm.trans e

lemma unit_box (P Q : Pair.{u}) (a : P.sub = ∅) (x : R P)
    (e : forgetR P x = line P.space) (y : R Q) :
    boxK P Q x y = res (prod P Q) Q ⟨Prod.snd,continuous_snd⟩
      (fun p h => Or.resolve_left h (by rw [a]; simp)) y := by
  have i (p : P.space) : p ∉ P.sub := by rw [a]; simp
  let U := basedPair Q
  have u : ExtensionProperty (prod P U).sub := by
    intro V _ _ _ v
    let t : C((prod P U).space,(prod P U).sub) :=
      ⟨fun p => ⟨(p.1,(space Q).point),Or.inr rfl⟩,by fun_prop⟩
    refine ⟨v.comp t,fun p => congrArg v (Subtype.ext (Prod.ext rfl ?_))⟩
    exact Eq.symm (Or.resolve_left p.property (i _))
  obtain ⟨b,rfl⟩ := (idx Q).surjective y
  obtain ⟨c,rfl⟩ := quotient_onto Q b
  have d : Set.MapsTo (Prod.snd : (prod P U).space → U.space) (prod P U).sub U.sub :=
    fun _ h => Or.resolve_left h (i _)
  have k : boxK P U x (idx U c) = res (prod P U) U ⟨Prod.snd,continuous_snd⟩ d (idx U c) := by
    apply forget_inj _ u
    rw [forget_mul,e,forget_res,line_cross]
    rfl
  have j := boxK_nat P Q P U (ContinuousMap.id _) (fun _ h => h)
    (quotientMap Q) (quotientMaps Q) x (idx U c)
  rw [res_id,res_idx,k,res_comp] at j
  rw [j,← res_idx,res_comp]
  rfl

lemma emptyEquiv (P : Pair.{u}) (a : P.sub = ∅) : Function.Bijective (forgetR P) := by
  have i (p : P.sub) : False := Set.eq_empty_iff_forall_notMem.mp a p.val p.property
  let : CompactSpace P.sub := isCompact_iff_compactSpace.mp P.closed.isCompact
  refine ⟨forget_inj P (fun V _ _ _ _ => ⟨ContinuousMap.const _ 1,fun p => (i p).elim⟩),?_⟩
  intro x
  apply kernelLift P
  obtain ⟨E,r,rfl⟩ := normal x
  rw [map_sub,pb_of,pb_of,sub_eq_zero]
  apply value_of_continuous (fun p => (i p).elim)
  intro T _ t _ _ _
  let : IsEmpty T := ⟨fun z => i (t z)⟩
  exact continuous_iff_continuousAt.mpr fun z => isEmptyElim z

def base (P : Pair.{u}) : C(P.space,(cube P 0).space) :=
  ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩

lemma forget_zero (P : Pair.{u}) (x : D P 0) :
    pb (base P) (forgetR (cube P 0) (coordK P 0 x)) = forgetR P x := by
  let C := cube P 0
  obtain ⟨_,h,p,_,eq,hp,graph⟩ := comparison P 0
  let f : C(space C,space P) := ⟨h,h.continuous⟩
  have e : pb f = p := (BundleGroup.pull f).unique (pb_of f) hp
  have t : (coordK P 0 x).val = pb f x.val := by
    rw [e]
    obtain ⟨a,ha⟩ : ∃ a, compareK P 0 x = RelativeKSpec.mk a := by
      obtain ⟨a⟩ := compareK P 0 x
      exact ⟨a,rfl⟩
    obtain ⟨G,r,d,v⟩ := (graph x a).mp ha
    change (idx C (compareK P 0 x)).val = _
    rw [ha,Classification.value (idx_graph C a) d]; exact v.symm
  change pb (base P) (pb (collapse C.sub C.closed) (coordK P 0 x).val) = _
  rw [t,pb_comp,pb_comp,show f.comp ((collapse C.sub C.closed).comp (base P)) =
    collapse P.sub P.closed from ContinuousMap.ext fun y => eq 0 y]
  rfl


lemma cup_zero (P : Pair.{u}) (x y : D P 0) :
    forgetR P (cu P 0 0 x y) = times P.space (forgetR P x) (forgetR P y) := by
  rw [← forget_zero P (cu P 0 0 x y),← forget_zero P x,← forget_zero P y]
  unfold cup
  rw [pr_eq P (prod P P) (0+0),ex_eq P P 0 0 x y,show sign 0 0 = 1 by rfl,one_smul,forget_res,forget_res,forget_mul,
    times_eq,cross_nat,pb_comp,pb_comp,pb_comp]
  rfl

lemma cup_unit (P : Pair.{u}) (a : P.sub = ∅) (x : D P 0) (h : forgetR P x = line P.space)
    (n : ℕ) (y : D P n) : degCast P (Nat.zero_add n) (cu P 0 n x y) = y := by
  have empty : (cube P 0).sub = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p (⟨i,_⟩|b)
    · exact Fin.elim0 i
    · exact Set.eq_empty_iff_forall_notMem.mp a p.2 b
  let g : C((cube P 0).space,P.space) := ⟨Prod.snd,continuous_snd⟩
  have e : forgetR (cube P 0) (coordK P 0 x) = line (cube P 0).space := by
    have j := congrArg (pb g) ((forget_zero P x).trans h)
    rw [pb_comp,show (base P).comp g = ContinuousMap.id _ from
      ContinuousMap.ext fun p => Prod.ext (Subsingleton.elim _ _) rfl,pb_id] at j
    exact j.trans (tensorRing.natural g _ (pb_of g)).1
  apply (coordK P n).injective
  unfold cup
  rw [cast_eq,pr_eq,ex_eq,show sign 0 n = 1 by simp [sign],one_smul,
    unit_box _ _ empty _ e,res_comp,res_comp,res_comp]
  refine (res_eq _ _ ?_ _).trans (res_id _ _)
  intro p
  refine Prod.ext ?_ rfl
  funext i
  apply congrArg p.1
  apply Fin.ext
  simp

lemma concreteLaws : Laws multiply.{u} pullback := by
  obtain ⟨b,r,h⟩ := ProductOperator.product.{u}
  have d : r = pullback := by
    funext P Q f i x
    obtain ⟨a⟩ := x
    exact (h.pull P Q f i a _).mpr ((pullback_iff P Q f i a _).mp rfl)
  have l : b = multiply := by
    funext P Q x y
    obtain ⟨a⟩ := x
    obtain ⟨c⟩ := y
    obtain ⟨E,F,s,i⟩ := h.extension P a
    obtain ⟨G,H,t,j⟩ := h.extension Q c
    obtain ⟨⟨w⟩,m⟩ := h.computes P Q a c s t i j
    exact (m w).trans (multiply_computes P Q a c s t i j w).symm
  rwa [d,l] at h

theorem products : productsType.{u} := by
  refine ⟨times,multiply,pullback,compareK,tensorRing,concreteLaws,comparison,?_,
    ext_left,ext_right,ext_nat,ext_assoc,ext_swap,cup_assoc,cup_comm,?_⟩
  · intro P n i
    refine ⟨reflect_sub P n i,fun x => ?_⟩
    apply (idx (cube P n)).injective
    rw [← res_idx,reflect_neg]
    exact (map_neg (coordK P n) x).symm
  · intro X _ _ _
    let P := absolute X
    let a := AddEquiv.ofBijective (forgetR P) (emptyEquiv P rfl)
    refine ⟨a,pb (collapse P.sub P.closed),pb_of _,fun _ => rfl,cup_zero P,?_⟩
    intro n x
    exact cup_unit P rfl _ (a.apply_symm_apply (line X)) n x


lemma pull_add (P Q : Pair.{u}) n f h x y :
    pr P Q n f h (x+y) = pr P Q n f h x + pr P Q n f h y := by
  apply (coordK P n).injective
  rw [map_add,pr_eq,pr_eq,pr_eq,map_add,map_add]

lemma cup_add_left (P : Pair.{u}) m n x y z :
    cu P m n (x+y) z = cu P m n x z + cu P m n y z := by
  unfold cup
  rw [ext_left,pull_add]

lemma cup_add_right (P : Pair.{u}) m n x y z :
    cu P m n x (y+z) = cu P m n x y + cu P m n x z := by
  unfold cup
  rw [ext_right,pull_add]

lemma cup_natural (P Q : Pair.{u}) m n f h x y :
    cu P m n (pr P Q m f h x) (pr P Q n f h y) =
      pr P Q (m+n) f h (cu Q m n x y) := by
  unfold cup
  rw [ext_nat]
  apply (coordK _ _).injective
  simp only [pr_eq,res_comp]
  rfl

end IndexGeometry.TOP05.Products
