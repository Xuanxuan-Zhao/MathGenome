import Mathlib.Order.Interval.Set.IsoIoo
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs Topology
open JointGeometry.StableModels.Specs JointGeometry.StableExact.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesTransfer
open JamesTransferSpec JamesSplittingSpec TriangleSpec IndexGeometry.TOP05.Sequential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Obj := Spaces.Objects.{0}
def S (X : Obj) : Obj := ⟨suspension X.val, suspension_isCGWH _ X.property⟩
abbrev F (X : Obj) := spectrum X.property
abbrev M {X Y : Obj} (f : BasedMap X.val Y.val) : F X ⟶ F Y :=
  induced X.property Y.property f

variable {X Y Z : Obj}
/-- Compare a free spectrum on the suspension with suspension of a free spectrum. -/
def cmp (X : Obj) : F (S X) ≅ L.obj (convenientSuspension (suspensionSpectrumOf X)) :=
  L.mapIso (Triangles.liftIso
    (suspensionSpectrumExtension (E := suspendedSpectrum (suspensionSpectrum X.val))
      (BasedMap.id (suspension X.val)))
    (Triangles.free_iso _ (Triangles.invId _) (Triangles.swap_iso _)))

lemma cmp_nat (f : BasedMap X.val Y.val) :
    M (X := S X) (Y := S Y) (suspMap f) ≫ (cmp Y).hom =
    (cmp X).hom ≫ L.map (convenientSuspendedMap (freeMap (X := X) (Y := Y) f)) := by
  unfold M induced cmp
  simp only [Functor.mapIso_hom, ← Functor.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext _
  exact Triangles.free_ext fun _ => rfl

lemma descend (h : F (S Y) ⟶ F (S Z)) :
    ∃ g : F Y ⟶ F Z, ∀ (A : Obj) (j : BasedMap A.val Y.val) (p : BasedMap A.val Z.val),
      M (X := S A) (Y := S Y) (suspMap j) ≫ h = M (X := S A) (Y := S Z) (suspMap p) →
      M (X := A) (Y := Y) j ≫ g = M (X := A) (Y := Z) p := by
  obtain ⟨e,⟨a⟩,_⟩ := Triangles.suspensionEquivalence.{0}
  let b (A : Obj) : F (S A) ≅ e.functor.obj (F A) :=
    cmp A ≪≫ a.app (suspensionSpectrumOf A)
  have nat (A B : Obj) (f : BasedMap A.val B.val) :
      M (X := S A) (Y := S B) (suspMap f) ≫ (b B).hom =
      (b A).hom ≫ e.functor.map (M (X := A) (Y := B) f) := by
    dsimp only [b,Iso.trans_hom]
    rw [← Category.assoc,cmp_nat (X := A) (Y := B),Category.assoc,Category.assoc]
    exact congrArg ((cmp A).hom ≫ ·) (a.hom.naturality (freeMap (X := A) (Y := B) f))
  refine ⟨e.functor.preimage ((b Y).inv ≫ h ≫ (b Z).hom),?_⟩
  intro A j p hp
  apply e.functor.map_injective
  apply (cancel_epi (b A).hom).mp
  rw [Functor.map_comp,Functor.map_preimage,← Category.assoc,← nat,← nat,
    Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,hp]


abbrev Cube (n : ℕ) := Fin n → I
def Edge {n : ℕ} (t : Cube n) := ∃ i, t i = 0 ∨ t i = 1

def iter : ℕ → Obj → Obj
  | 0, A => A
  | n+1, A => iter n (S A)

def box : (n : ℕ) → (A : Obj) → Cube n → A.val → (iter n A).val
  | 0, _, _, x => x
  | n+1, A, t, x => box n (S A) (fun i => t i.succ) (suspMk A.val (t 0) x)

lemma box_cont (n : ℕ) (A : Obj) :
    Continuous fun p : Cube n × A.val => box n A p.1 p.2 := by
  induction n generalizing A with
  | zero => exact continuous_snd
  | succ n ih =>
    have h : Continuous (fun p : Cube (n+1) × A.val => (p.1 0,p.2)) := by fun_prop
    have k : Continuous (fun p : Cube (n+1) × A.val => fun i : Fin n => p.1 i.succ) := by fun_prop
    exact (ih (S A)).comp (k.prodMk ((continuous_suspMk A.val).comp h))

lemma box_pt (n : ℕ) (A : Obj) (t : Cube n) :
    box n A t A.val.point = (iter n A).val.point := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => rw [box,Cofiber.susPt]; exact ih (S A) _

lemma box_edge {n : ℕ} (A : Obj) (t : Cube n) (ht : Edge t) (x : A.val) :
    box n A t x = (iter n A).val.point := by
  induction n generalizing A with
  | zero => exact Fin.elim0 ht.choose
  | succ n ih =>
    obtain ⟨i,h⟩ := ht
    rw [box]
    cases i using Fin.cases with
    | zero =>
      rw [suspMk_eq_point (h.imp_right Or.inl)]
      exact box_pt n (S A) _
    | succ i => exact ih (S A) _ ⟨i,h⟩ _

lemma box_surj (n : ℕ) (A : Obj) (z : (iter n A).val) :
    ∃ t x, box n A t x = z := by
  induction n generalizing A with
  | zero => exact ⟨fun _ => 0,z,rfl⟩
  | succ n ih =>
    obtain ⟨t,y,rfl⟩ := ih (S A) z
    induction y using Cofiber.susInd A.val with
    | h s x => exact ⟨Fin.cons s t,x,by simp [box]⟩

def act : (n : ℕ) → {A B : Obj} → BasedMap A.val B.val →
    BasedMap (iter n A).val (iter n B).val
  | 0, _, _, f => f
  | n+1, A, B, f => act n (A := S A) (B := S B) (suspMap f)

lemma act_box (n : ℕ) (f : BasedMap X.val Y.val) (t : Cube n) (x : X.val) :
    act n (A := X) (B := Y) f (box n X t x) = box n Y t (f x) := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih => exact ih (X := S X) (Y := S Y) (suspMap f) _ _

lemma iterate_descend (n : ℕ) (h : F (iter n Y) ⟶ F (iter n Z)) :
    ∃ g : F Y ⟶ F Z, ∀ (A : Obj) (j : BasedMap A.val Y.val) (p : BasedMap A.val Z.val),
      M (X := iter n A) (Y := iter n Y) (act n (A := A) (B := Y) j) ≫ h =
      M (X := iter n A) (Y := iter n Z) (act n (A := A) (B := Z) p) →
      M (X := A) (Y := Y) j ≫ g = M (X := A) (Y := Z) p := by
  induction n generalizing Y Z with
  | zero => exact ⟨h,fun _ _ _ e => e⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (Y := S Y) (Z := S Z) h
    obtain ⟨g,hg⟩ := descend (Y := Y) (Z := Z) k
    exact ⟨g,fun A j p e => hg A j p (hk (S A) (suspMap j) (suspMap p) e)⟩

lemma stabilize (n : ℕ) (f : BasedMap (iter n Y).val (iter n Z).val) :
    ∃ g : F Y ⟶ F Z, ∀ (A : Obj) (j : BasedMap A.val Y.val) (p : BasedMap A.val Z.val),
      (f.comp (act n (A := A) (B := Y) j)).hom.HomotopicRel
        (act n (A := A) (B := Z) p).hom {(iter n A).val.point} →
      M (X := A) (Y := Y) j ≫ g = M (X := A) (Y := Z) p := by
  obtain ⟨g,hg⟩ := iterate_descend (Y := Y) (Z := Z) n
    (M (X := iter n Y) (Y := iter n Z) f)
  refine ⟨g,fun A j p he => hg A j p ?_⟩
  unfold M induced
  rw [← Functor.map_comp]
  have eq (u v : suspensionSpectrumOf (iter n A) ⟶ suspensionSpectrumOf (iter n Z))
      (hu : (u.hom.level 0).hom.HomotopicRel (v.hom.level 0).hom {(iter n A).val.point}) :
      L.map u = L.map v := by
    obtain ⟨H⟩ := (JointGeometry.StableModels.suspensionSpectrum_homotopy_iff
      (X := (iter n A).val) (E := suspensionSpectrum (iter n Z).val)
      (f := u.hom) (g := v.hom)).mpr hu
    exact JointGeometry.StableModels.localized_maps_eq_of_homotopy H
  exact eq _ _ he

variable {B : Type} [TopologicalSpace B] [LocallyCompactSpace B]
/-- Factor a map constant on the boundary and pointed section through the reduced
 cube, with a locally compact parameter space for homotopies. -/
lemma lift_cube (n : ℕ) (A T : Obj)
    (f : B × Cube n × A.val → T.val) (hc : Continuous f)
    (hp : ∀ b t, f (b,t,A.val.point) = T.val.point)
    (he : ∀ b t x, Edge t → f (b,t,x) = T.val.point) :
    ∃ g : B × (iter n A).val → T.val, Continuous g ∧
      ∀ b t x, g (b,box n A t x) = f (b,t,x) := by
  induction n generalizing A with
  | zero =>
    refine ⟨fun p => f (p.1,fun _ => 0,p.2),
      hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),?_⟩
    intro b t x
    rw [Subsingleton.elim t (fun _ : Fin 0 => (0 : I))]
    rfl
  | succ n ih =>
    let k (p : (B × Cube n) × I × A.val) :=
      f (p.1.1,Fin.cons p.2.1 p.1.2,p.2.2)
    have hk : Continuous k := by
      apply hc.comp
      refine continuous_fst.fst.prodMk ((continuous_pi fun i => ?_).prodMk continuous_snd.snd)
      cases i using Fin.cases with
      | zero => exact continuous_snd.fst
      | succ i => exact (continuous_apply i).comp continuous_fst.snd
    let d (b : B) (t : Cube n) : BasedMap (S A).val T.val :=
      suspDesc (X := A.val) ⟨fun p => k ((b,t),p),
        hk.comp (continuous_const.prodMk continuous_id)⟩ (by
          rintro ⟨s,x⟩ (h|h|h)
          · exact he _ _ _ ⟨0,Or.inl h⟩
          · exact he _ _ _ ⟨0,Or.inr h⟩
          · change x = A.val.point at h
            subst x
            exact hp _ _)
    have hd : Continuous (fun p : (B × Cube n) × (S A).val => d p.1.1 p.1.2 p.2) := by
      have hq : IsQuotientMap (fun p : I × A.val => suspMk A.val p.1 p.2) :=
        isQuotientMap_quot_mk
      exact hq.continuous_lift_prod_right hk
    obtain ⟨g,hg,eg⟩ := ih (S A) (fun p => d p.1 p.2.1 p.2.2)
      (hd.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd))
      (fun b t => (d b t).point_eq) (by
        rintro b t y ⟨i,hi⟩
        induction y using Cofiber.susInd A.val with
        | h s x => exact he b (Fin.cons s t) x ⟨i.succ,by simpa using hi⟩)
    refine ⟨g,hg,fun b t x => ?_⟩
    rw [box,eg]
    change f (b,Fin.cons (t 0) (fun i => t i.succ),x) = _
    rw [show Fin.cons (t 0) (fun i => t i.succ) = t by
      funext i; cases i using Fin.cases <;> simp]

variable {q n m r : ℕ}
abbrev Plane := ℝ × ℝ
abbrev Pos (q : ℕ) := Fin q → Plane
abbrev Axes (q : ℕ) := Fin (q+1) × Bool
abbrev dim (q : ℕ) := Fintype.card (Axes q)
abbrev Vec (q : ℕ) := Fin (dim q) → ℝ

/-- Evaluate the monic root polynomial at q+1 distinct test points. -/
def code (z : Pos q) (i : Fin (q+1)) :=
  ∏ j, ((i.val : ℂ) - Complex.equivRealProdCLM.symm (z j))

def coords (z : Pos q) : Vec q := fun k =>
  let a := (Fintype.equivFin (Axes q)).symm k
  if a.2 then (code z a.1).re else (code z a.1).im

lemma coords_cont : Continuous (coords (q := q)) := by
  refine continuous_pi fun k => ?_
  unfold coords code
  dsimp only
  split <;> fun_prop

lemma coords_perm (z : Pos q) (τ : Equiv.Perm (Fin q)) :
    coords (z ∘ τ) = coords z := by
  have h : code (z ∘ τ) = code z := by
    funext i
    exact Equiv.prod_comp τ (fun j => (i.val : ℂ) - Complex.equivRealProdCLM.symm (z j))
  unfold coords
  rw [h]

open Polynomial in
lemma coords_subset {z w : Pos q} (e : coords z = coords w) :
    Set.range z ⊆ Set.range w := by
  have h (i : Fin (q+1)) : code z i = code w i := by
    apply Complex.ext
    · simpa [coords] using congrFun e (Fintype.equivFin (Axes q) (i,true))
    · simpa [coords] using congrFun e (Fintype.equivFin (Axes q) (i,false))
  let p (v : Pos q) := ∏ j, (Polynomial.X - C (Complex.equivRealProdCLM.symm (v j)))
  have degree (v : Pos q) : (p v).degree < ↑(Finset.univ (α := Fin (q+1))).card := by
    unfold p
    rw [degree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [degree_X_sub_C]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have eq : p z = p w := by
    apply eq_of_degrees_lt_of_eval_index_eq (v := fun i : Fin (q+1) => (i.val : ℂ))
      Finset.univ _ (degree z) (degree w)
    · intro i _
      simpa [p,eval_prod,code] using h i
    · intro i _ j _ hij
      exact Fin.ext (Nat.cast_injective (R := ℂ) hij)
  rintro _ ⟨j,rfl⟩
  have hz : (p w).eval (Complex.equivRealProdCLM.symm (z j)) = 0 := by
    rw [← eq]
    simp only [p,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  simp only [p,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,sub_eq_zero] at hz
  obtain ⟨i,_,hi⟩ := hz
  exact ⟨i,Complex.equivRealProdCLM.symm.injective hi.symm⟩

open Filter
abbrev Coord (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Sph (r : ℕ) := Metric.sphere (0 : Coord (r+1)) 1
abbrev pole (r : ℕ) : Sph r := (Spaces.sphere r).point

def radius (x : Sph r) := ‖(pole r).val - x.val‖

lemma radius_cont : Continuous (radius (r := r)) :=
  (continuous_const.sub continuous_subtype_val).norm

lemma radius_zero (x : Sph r) : radius x = 0 ↔ x = pole r := by
  rw [radius,norm_eq_zero,sub_eq_zero,Subtype.ext_iff,eq_comm]

def move (s : ℝ) (x : Sph r) : Coord (r+1) :=
  (min (min |s| (1/4)) (radius x) / radius x) • ((pole r).val - x.val)

lemma move_norm (s : ℝ) (x : Sph r) :
    ‖move s x‖ = min (min |s| (1/4)) (radius x) := by
  have hr : 0 ≤ radius x := norm_nonneg _
  rw [move,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change _ * radius x = _
  rcases hr.eq_or_lt with e|e
  · rw [←e,mul_zero,min_eq_right (by positivity)]
  exact div_mul_cancel₀ _ e.ne'

lemma move_cont : Continuous (fun p : ℝ × Sph r => move p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases e : radius p.2 = 0
  · have hz : move p.1 p.2 = 0 := by simp [move,e]
    rw [ContinuousAt,hz,tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun q => (move_norm q.1 q.2).le.trans (min_le_right _ _))
      (e ▸ (radius_cont.comp continuous_snd).continuousAt (x := p))
  unfold move
  exact (((continuous_fst.abs.min continuous_const).min
    (radius_cont.comp continuous_snd)).continuousAt.div
    (radius_cont.comp continuous_snd).continuousAt e).smul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousAt

def moved (s : ℝ) (x : Sph r) := x.val + move s x

lemma moved_ne (s : ℝ) (x : Sph r) : moved s x ≠ 0 := by
  intro h
  have he : move s x = -x.val := eq_neg_of_add_eq_zero_right h
  have hle := (move_norm s x).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  rw [he,norm_neg,norm_eq_of_mem_sphere] at hle
  norm_num at hle

def shrink (s : ℝ) (x : Sph r) : Sph r :=
  ⟨NormedSpace.normalize (moved s x),by
    rw [Metric.mem_sphere,dist_zero_right]
    exact NormedSpace.norm_normalize (moved_ne s x)⟩

lemma shrink_cont : Continuous (fun p : ℝ × Sph r => shrink p.1 p.2) := by
  have h : Continuous (fun p : ℝ × Sph r => moved p.1 p.2) :=
    (continuous_subtype_val.comp continuous_snd).add move_cont
  apply Continuous.subtype_mk
  exact (h.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (moved_ne _ _))).smul h

lemma shrink_zero (x : Sph r) : shrink 0 x = x := by
  have hr : 0 ≤ radius x := norm_nonneg _
  apply Subtype.ext
  simp [shrink,NormedSpace.normalize,moved,move,min_eq_left hr,norm_eq_of_mem_sphere]

lemma shrink_pole (s : ℝ) : shrink s (pole r) = pole r := by
  apply Subtype.ext
  simp [shrink,NormedSpace.normalize,moved,move,norm_eq_of_mem_sphere]

lemma shrink_radius (x : Sph r) (h : radius x ≤ 1/4) :
    shrink (radius x) x = pole r := by
  have hr : 0 ≤ radius x := norm_nonneg _
  rcases hr.eq_or_lt with e|e
  · rw [(radius_zero x).mp e.symm,shrink_pole]
  have he : moved (radius x) x = (pole r).val := by
    rw [moved,move,abs_of_pos e,min_eq_left h,min_self,div_self e.ne',one_smul,add_sub_cancel]
  apply Subtype.ext
  simp [shrink,NormedSpace.normalize,he,norm_eq_of_mem_sphere]


def center (u : Tuple r q) : Vec q := fun i =>
  1/2 + ((orderIsoIooNegOneOne ℝ (coords u.1.val i)).val)/4

lemma center_bounds (u : Tuple r q) (i : Fin (dim q)) :
    1/4 ≤ center u i ∧ center u i ≤ 3/4 := by
  obtain ⟨l,h⟩ := (orderIsoIooNegOneOne ℝ (coords u.1.val i)).property
  unfold center
  constructor <;> linarith

lemma center_cont : Continuous (center (r := r) (q := q)) := by
  have h := (orderIsoIooNegOneOne ℝ).toHomeomorph.continuous
  exact continuous_pi fun i => continuous_const.add ((continuous_subtype_val.comp
    (h.comp ((continuous_apply i).comp (coords_cont.comp
      (continuous_subtype_val.comp continuous_fst))))).div_const _)

abbrev Pick (q n : ℕ) := Fin q ↪ Fin n

def sub (u : Tuple r n) (a : Pick q n) : Tuple r q :=
  (⟨u.1.val ∘ a,u.1.property.comp a.injective⟩,u.2 ∘ a)

lemma sub_cont (a : Pick q n) : Continuous fun u : Tuple r n => sub u a := by
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) (continuous_pi fun i => ?_)
  · exact (continuous_apply (a i)).comp (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_apply (a i)).comp continuous_snd

lemma separate (u : Tuple r n) (a b : Pick q n) :
    center (sub u a) = center (sub u b) → Set.range a = Set.range b := by
  intro h
  have hc : coords (sub u a).1.val = coords (sub u b).1.val := by
    funext i
    apply (orderIsoIooNegOneOne ℝ).injective
    apply Subtype.ext
    exact (div_left_inj' (by norm_num : (4:ℝ) ≠ 0)).mp (add_left_cancel (congrFun h i))
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := coords_subset hc ⟨i,rfl⟩
    exact ⟨j,u.1.property hj⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := coords_subset hc.symm ⟨i,rfl⟩
    exact ⟨j,u.1.property hj⟩

def label (s : ℝ) (u : Tuple r q) : power q r :=
  Quot.mk _ (.inl (u.1,fun i => shrink s (u.2 i)))

lemma relabel_cont {D : BasedSpace.{0}} (g : ℝ → D → D)
    (h : Continuous fun p : ℝ × D => g p.1 p.2) :
    Continuous (fun p : ℝ × ({z : Pos q // Function.Injective z} × (Fin q → D)) =>
      Quot.mk (Identify q D) (.inl (p.2.1,fun i => g p.1 (p.2.2 i)))) := by
  apply continuous_quot_mk.comp
  apply continuous_inl.comp
  exact continuous_snd.fst.prodMk (continuous_pi fun i =>
    h.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd.snd)))

lemma label_cont : Continuous (fun p : ℝ × Tuple r q => label p.1 p.2) :=
  relabel_cont (D := Spaces.sphere r) (q := q) (shrink (r := r)) (shrink_cont (r := r))

/-- A subtuple containing a base label costs at least 1/4. A subtuple whose
 label survives the deformation costs zero. -/
def cost (u : Tuple r q) : ℝ := ∑ i, max (1/4 - radius (u.2 i)) 0

lemma cost_nn (u : Tuple r q) : 0 ≤ cost u :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma cost_cont : Continuous (cost (q := q) (r := r)) :=
  continuous_finsetSum _ fun i _ => (continuous_const.sub
    (radius_cont.comp ((continuous_apply i).comp continuous_snd))).max continuous_const

lemma cost_small (u : Tuple r q) (h : cost u < 1/4) (i : Fin q) :
    u.2 i ≠ (Spaces.sphere r).point := by
  intro he
  have l : max (1/4 - radius (u.2 i)) 0 ≤ cost u :=
    Finset.single_le_sum (f := fun j => max (1/4 - radius (u.2 j)) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  rw [(radius_zero _).mpr he] at l
  linarith [le_max_left (1/4 - (0:ℝ)) 0]

lemma cost_zero (u : Tuple r q) (h : label 1 u ≠ (power q r).point) : cost u = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [max_eq_right]
  by_contra! hu
  apply h
  refine Quot.sound (Identify.collapse _ _ i ?_)
  have he : radius (u.2 i) ≤ 1/4 := by linarith
  change shrink 1 (u.2 i) = pole r
  rw [← shrink_radius (u.2 i) he]
  have hl : 0 ≤ radius (u.2 i) := norm_nonneg _
  simp only [shrink,moved,move,abs_of_nonneg hl,abs_one,min_eq_right (by norm_num : (1:ℝ)/4 ≤ 1),min_eq_left he,min_eq_right he,min_self]

open scoped Classical
abbrev Pairs (q n : ℕ) :=
  Option {a : Pick q n × Pick q n // Set.range a.1 ≠ Set.range a.2}

def bound (u : Tuple r n) (a b : Pick q n) : ℝ :=
  dist (center (sub u a)) (center (sub u b)) / 3 + cost (sub u a) + cost (sub u b)

def gap (u : Tuple r n) : Pairs q n → ℝ
  | none => 1/4
  | some p => bound u p.val.1 p.val.2

/-- Common half side length of the scanning cubes. A pair that uses a base
 label cannot decrease this minimum, so deletion preserves it. -/
def width (q : ℕ) (u : Tuple r n) :=
  Finset.univ.inf' Finset.univ_nonempty (gap (q := q) u)

lemma width_is (q : ℕ) (u : Tuple r n) : ∃ p : Pairs q n, width q u = gap u p := by
  obtain ⟨p,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (gap (q := q) u)
  exact ⟨p,h⟩

lemma width_le (u : Tuple r n) (p : Pairs q n) : width q u ≤ gap u p :=
  Finset.inf'_le _ (Finset.mem_univ p)

lemma width_pos (q : ℕ) (u : Tuple r n) : 0 < width q u := by
  obtain ⟨_|⟨⟨a,b⟩,hne⟩,h⟩ := width_is q u
  · rw [h,gap]; norm_num
  have hd := dist_pos.mpr (mt (separate u a b) hne)
  rw [h]
  change 0 < bound u a b
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (div_pos hd (by norm_num)) (cost_nn _)) (cost_nn _)

lemma width_cont : Continuous (width q (r := r) (n := n)) := by
  let f (p : Pairs q n) (u : Tuple r n) := gap u p
  have h : width q (r := r) (n := n) = Finset.univ.inf' Finset.univ_nonempty f :=
    funext fun u => (Finset.inf'_apply Finset.univ_nonempty f u).symm
  rw [h]
  apply Continuous.finset_inf'
  rintro (_|⟨⟨a,b⟩,h⟩) _
  · exact continuous_const
  · exact ((((center_cont.comp (sub_cont a)).dist
      (center_cont.comp (sub_cont b))).div_const _).add
        (cost_cont.comp (sub_cont a))).add (cost_cont.comp (sub_cont b))

lemma match_sub {u : Tuple r n} {v : Tuple r m} (e : graph u = graph v)
    (a : Pick q n) (h : cost (sub u a) < 1/4) :
    ∃ b : Pick q m, sub v b = sub u a := by
  have H (i : Fin q) : ∃ j, (v.1.val j,v.2 j) = (u.1.val (a i),u.2 (a i)) := by
    have hi : (u.1.val (a i),u.2 (a i)) ∈ graph u := ⟨a i,cost_small _ h i,rfl⟩
    rw [e] at hi
    obtain ⟨j,_,hj⟩ := hi
    exact ⟨j,hj⟩
  choose b hb using H
  have inj : Function.Injective b := by
    intro i j hij
    apply a.injective
    apply u.1.property
    exact congrArg Prod.fst ((hb i).symm.trans (by rw [hij,hb]))
  exact ⟨⟨b,inj⟩,Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (hb i)))
    (funext fun i => congrArg Prod.snd (hb i))⟩

lemma perm_sub (u : Tuple r n) (a b : Pick q n) (e : Set.range a = Set.range b) :
    center (sub u a) = center (sub u b) ∧ ∀ s, label s (sub u a) = label s (sub u b) := by
  have h (i : Fin q) : ∃ j, b j = a i := by
    change a i ∈ Set.range b
    rw [← e]; exact ⟨i,rfl⟩
  choose f hf using h
  have inj : Function.Injective f := fun i j he =>
    a.injective ((hf i).symm.trans (by rw [he,hf]))
  let τ := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have eq : a = τ.toEmbedding.trans b := DFunLike.ext _ _ fun i => (hf i).symm
  rw [eq]
  constructor
  · have hc : coords (sub u (τ.toEmbedding.trans b)).1.val = coords (sub u b).1.val :=
      coords_perm (sub u b).1.val τ
    unfold center
    rw [hc]
  · intro s
    exact (Quot.sound (Identify.perm (X := Spaces.sphere r) (sub u b).1 (fun i => shrink s ((sub u b).2 i)) τ)).symm

lemma width_mono {u : Tuple r n} {v : Tuple r m} (e : graph u = graph v) (q : ℕ) :
    width q v ≤ width q u := by
  have top : width q v ≤ 1/4 := width_le v (q := q) none
  obtain ⟨_|⟨⟨a,b⟩,hne⟩,h⟩ := width_is q u
  · rw [h]; exact top
  change width q u = bound u a b at h
  rw [h]
  by_cases ht : 1/4 ≤ bound u a b
  · exact top.trans ht
  have hd := dist_nonneg (x := center (sub u a)) (y := center (sub u b))
  have ha := cost_nn (sub u a)
  have hb := cost_nn (sub u b)
  unfold bound at ht
  obtain ⟨c,hc⟩ := match_sub e a (by linarith)
  obtain ⟨d,hd'⟩ := match_sub e b (by linarith)
  have ne : Set.range c ≠ Set.range d := by
    intro he
    have k := (perm_sub v c d he).1
    rw [hc,hd'] at k
    exact hne (separate u a b k)
  have k : width q v ≤ bound v c d := width_le v (some ⟨(c,d),ne⟩)
  unfold bound at *
  rwa [hc,hd'] at k

lemma width_eq {u : Tuple r n} {v : Tuple r m} (e : graph u = graph v) (q : ℕ) :
    width q u = width q v :=
  le_antisymm (width_mono e.symm q) (width_mono e q)

lemma width_top (u : Tuple r q) : width q u = 1/4 := by
  obtain ⟨_|⟨⟨a,b⟩,hne⟩,h⟩ := width_is q u
  · exact h
  have full (f : Pick q q) : Set.range f = Set.univ :=
    Set.range_eq_univ.mpr (Finite.injective_iff_surjective.mp f.injective)
  exact (hne ((full a).trans (full b).symm)).elim

def zoom (w : ℝ) (u : Tuple r q) (t : Cube (dim q)) (s : I) : Cube (dim q) :=
  fun i => Set.projIcc 0 1 zero_le_one
    ((1-(s:ℝ)) * (((t i : ℝ) - center u i) / (2*w) + 1/2) + s * (t i : ℝ))

lemma zoom_edge {w : ℝ} (hw : 0 < w) (hl : w ≤ 1/4)
    (u : Tuple r q) (t : Cube (dim q)) (s : I) (e : Edge t) : Edge (zoom w u t s) := by
  obtain ⟨i,hi⟩ := e
  obtain ⟨l,h⟩ := center_bounds u i
  have hw' : 0 < 2*w := by positivity
  have hs := sub_nonneg.mpr s.property.2
  refine ⟨i,?_⟩
  unfold zoom
  rcases hi with h0|h1
  · left
    apply Set.projIcc_of_le_left
    rw [h0,show ((0:I):ℝ) = 0 from rfl,mul_zero,add_zero]
    apply mul_nonpos_of_nonneg_of_nonpos hs
    have : (0 - center u i)/(2*w) ≤ -(1/2) := (div_le_iff₀ hw').mpr (by linarith)
    linarith
  · right
    apply Set.projIcc_of_right_le
    rw [h1,show ((1:I):ℝ) = 1 from rfl,mul_one]
    have : 1/2 ≤ (1 - center u i)/(2*w) := (le_div_iff₀ hw').mpr (by linarith)
    nlinarith

lemma zoom_near {w : ℝ} (hw : 0 < w)
    (u : Tuple r q) (t : Cube (dim q)) (e : ¬Edge (zoom w u t 0)) :
    dist (center u) (fun i => (t i : ℝ)) ≤ w := by
  apply (dist_pi_le_iff hw.le).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  have hw' : 0 < 2*w := by positivity
  by_contra! h
  apply e
  refine ⟨i,?_⟩
  simp only [zoom,show ((0:I):ℝ) = 0 from rfl,sub_zero,one_mul,zero_mul,add_zero]
  by_cases l : -w ≤ center u i - (t i : ℝ)
  · left
    apply Set.projIcc_of_le_left
    have : ((t i : ℝ) - center u i)/(2*w) ≤ -(1/2) :=
      (div_le_iff₀ hw').mpr (by linarith [h l])
    linarith
  · right
    apply Set.projIcc_of_right_le
    have : 1/2 ≤ ((t i : ℝ) - center u i)/(2*w) :=
      (le_div_iff₀ hw').mpr (by linarith)
    linarith

variable (ht : IsCGWH (power q r))
abbrev target := iter (dim q) ⟨power q r,ht⟩

def scan (w : ℝ) (u : Tuple r q) (t : Cube (dim q)) (s : I) : (target ht).val :=
  box (dim q) ⟨power q r,ht⟩ (zoom w u t s) (label (1-(s:ℝ)) u)

lemma scan_one (u : Tuple r q) (t : Cube (dim q)) :
    scan ht (1/4) u t 1 = box (dim q) ⟨power q r,ht⟩ t (Quot.mk _ (.inl u)) := by
  have he : zoom (1/4) u t 1 = t := by
    funext i
    simp only [zoom,show ((1:I):ℝ) = 1 from rfl,sub_self,zero_mul,one_mul,zero_add]
    exact Set.projIcc_of_mem _ (t i).property
  simp only [scan,he,show ((1:I):ℝ) = 1 from rfl,sub_self,label,shrink_zero]

lemma scan_cost (w : ℝ) (u : Tuple r q) (t : Cube (dim q))
    (h : scan ht w u t 0 ≠ (target ht).val.point) : cost u = 0 := by
  apply cost_zero
  intro he
  apply h
  rw [scan,show ((0:I):ℝ) = 0 from rfl,sub_zero,he]
  exact box_pt _ _ _

lemma scan_cont {D : Type} [TopologicalSpace D] {w : D → ℝ} {u : D → Tuple r q}
    {t : D → Cube (dim q)} {s : D → I} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (hu : Continuous u) (ht' : Continuous t) (hs : Continuous s) :
    Continuous fun x => scan ht (w x) (u x) (t x) (s x) := by
  have hz : Continuous fun x => zoom (w x) (u x) (t x) (s x) := by
    refine continuous_pi fun i => continuous_projIcc.comp ?_
    have ht0 := continuous_subtype_val.comp ((continuous_apply i).comp ht')
    have hc := (continuous_apply i).comp (center_cont.comp hu)
    have hs0 := continuous_subtype_val.comp hs
    exact ((continuous_const.sub hs0).mul (((ht0.sub hc).div
      (continuous_const.mul hw) (fun x => mul_ne_zero (by norm_num) (hp x).ne')).add
      continuous_const)).add (hs0.mul ht0)
  exact (box_cont (dim q) ⟨power q r,ht⟩).comp (hz.prodMk
    (label_cont.comp ((continuous_const.sub (continuous_subtype_val.comp hs)).prodMk hu)))

def part (u : Tuple r n) (t : Cube (dim q)) (a : Pick q n) :=
  scan ht (width q u) (sub u a) t 0

lemma unique_part (u : Tuple r n) (t : Cube (dim q)) (a b : Pick q n)
    (ha : part ht u t a ≠ (target ht).val.point)
    (hb : part ht u t b ≠ (target ht).val.point) : part ht u t a = part ht u t b := by
  by_cases e : Set.range a = Set.range b
  · obtain ⟨c,l⟩ := perm_sub u a b e
    unfold part scan zoom
    rw [c,l]
  have h (i : Pick q n) (hi : part ht u t i ≠ (target ht).val.point) :
      dist (center (sub u i)) (fun j => (t j : ℝ)) ≤ width q u := by
    apply zoom_near (width_pos q u)
    intro he
    exact hi (box_edge ⟨power q r,ht⟩ _ he _)
  have le : width q u ≤ bound u a b := width_le u (some ⟨(a,b),e⟩)
  rw [bound,scan_cost ht _ _ _ ha,scan_cost ht _ _ _ hb] at le
  have tri := dist_triangle_right (center (sub u a)) (center (sub u b)) (fun j => (t j : ℝ))
  linarith [width_pos q u,h a ha,h b hb]

/-- Distinct subsets with surviving labels have disjoint scanning interiors.
 Reorderings contribute identical values in the power quotient. -/
def collect (u : Tuple r n) (t : Cube (dim q)) : (target ht).val :=
  if h : ∃ a, part ht u t a ≠ (target ht).val.point then part ht u t h.choose
  else (target ht).val.point

lemma collect_eq (u : Tuple r n) (t : Cube (dim q)) (a : Pick q n)
    (ha : part ht u t a ≠ (target ht).val.point) : collect ht u t = part ht u t a := by
  unfold collect
  split
  · rename_i h; exact unique_part ht u t _ _ h.choose_spec ha
  · rename_i h; exact (h ⟨a,ha⟩).elim

lemma collect_rep (u : Tuple r n) (t : Cube (dim q))
    (h : collect ht u t ≠ (target ht).val.point) : ∃ a, collect ht u t = part ht u t a := by
  by_cases e : ∃ a, part ht u t a ≠ (target ht).val.point
  · exact ⟨e.choose,collect_eq ht u t _ e.choose_spec⟩
  · exact (h (dite_eq_right e)).elim

lemma collect_cont : Continuous (fun p : Cube (dim q) × Tuple r n => collect ht p.2 p.1) := by
  have hc (a : Pick q n) : Continuous (fun p : Cube (dim q) × Tuple r n => part ht p.2 p.1 a) :=
    scan_cont ht (width_cont.comp continuous_snd) (fun p => width_pos q p.2)
      ((sub_cont a).comp continuous_snd) continuous_fst continuous_const
  apply continuous_def.mpr
  intro U hU
  by_cases h : (target ht).val.point ∈ U
  · convert isOpen_iInter_of_finite (fun a => hU.preimage (hc a)) using 1
    ext ⟨t,u⟩
    simp only [Set.mem_preimage,Set.mem_iInter]
    constructor
    · intro hx a
      by_cases e : part ht u t a = (target ht).val.point
      · exact e.symm ▸ h
      rwa [← collect_eq ht u t a e]
    · intro hx
      by_cases e : collect ht u t = (target ht).val.point
      · exact e.symm ▸ h
      obtain ⟨a,ha⟩ := collect_rep ht u t e
      rw [ha]; exact hx a
  · convert isOpen_iUnion (fun a => hU.preimage (hc a)) using 1
    ext ⟨t,u⟩
    simp only [Set.mem_preimage,Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := collect_rep ht u t (fun e => h (e ▸ hx))
      exact ⟨a,ha ▸ hx⟩
    · rintro ⟨a,ha⟩
      rwa [collect_eq ht u t a (fun e => h (e ▸ ha))]

lemma collect_graph {u : Tuple r n} {v : Tuple r m} (e : graph u = graph v)
    (t : Cube (dim q)) : collect ht u t = collect ht v t := by
  have H {k l : ℕ} (x : Tuple r k) (y : Tuple r l) (he : graph x = graph y)
      (h : collect ht x t ≠ (target ht).val.point) : collect ht x t = collect ht y t := by
    obtain ⟨a,ha⟩ := collect_rep ht x t h
    rw [ha] at h ⊢
    obtain ⟨b,hb⟩ := match_sub he a (by rw [scan_cost ht _ _ _ h]; norm_num)
    have heq : part ht x t a = part ht y t b := by
      unfold part
      rw [hb,width_eq he q]
    rw [heq] at h ⊢
    exact (collect_eq ht y t b h).symm
  by_cases hu : collect ht u t = (target ht).val.point
  · by_cases hv : collect ht v t = (target ht).val.point
    · exact hu.trans hv.symm
    exact (H v u e.symm hv).symm
  exact H u v e hu

lemma collect_edge (u : Tuple r n) (t : Cube (dim q)) (e : Edge t) :
    collect ht u t = (target ht).val.point := by
  by_contra h
  obtain ⟨a,ha⟩ := collect_rep ht u t h
  apply h
  rw [ha]
  exact box_edge ⟨power q r,ht⟩ _ (zoom_edge (width_pos q u)
    (width_le u (q := q) none) (sub u a) t 0 e) _

lemma collect_low (u : Tuple r n) (t : Cube (dim q)) (h : n < q) :
    collect ht u t = (target ht).val.point := by
  by_contra e
  obtain ⟨a,_⟩ := collect_rep ht u t e
  exact h.not_ge (by simpa using Fintype.card_le_of_injective _ a.injective)

lemma collect_top (u : Tuple r q) (t : Cube (dim q)) :
    collect ht u t = scan ht (1/4) u t 0 := by
  let a := Function.Embedding.refl (Fin q)
  have h : part ht u t a = scan ht (1/4) u t 0 := by
    rw [part,width_top]; rfl
  rw [← h]
  by_cases ha : part ht u t a = (target ht).val.point
  · rw [ha]
    by_contra e
    obtain ⟨b,hb⟩ := collect_rep ht u t e
    have he : Set.range b = Set.range a := by
      rw [Set.range_eq_univ.mpr (Finite.injective_iff_surjective.mp b.injective),
        Set.range_eq_univ.mpr (Finite.injective_iff_surjective.mp a.injective)]
    obtain ⟨c,l⟩ := perm_sub u b a he
    apply e
    rw [hb,← ha]
    unfold part scan zoom
    rw [c,l]
  exact collect_eq ht u t a ha

lemma factor {U V W : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] {p : U → V} (hp : IsQuotientMap p) (f : B × U → W)
    (hc : Continuous f) (he : ∀ b x y, p x = p y → f (b,x) = f (b,y)) :
    ∃ g : B × V → W, Continuous g ∧ ∀ b x, g (b,p x) = f (b,x) := by
  choose k hk using hp.surjective
  let g (z : B × V) := f (z.1,k z.2)
  have h (b : B) (x : U) : g (b,p x) = f (b,x) := he b _ _ (hk _)
  refine ⟨g,hp.continuous_lift_prod_right ?_,h⟩
  simp only [h]
  exact hc

lemma assemble (hq : 1 ≤ q) (Y : Obj) (P : Domain r n → Y.val) (hp : Presents Y.val P) :
    ∃ f : BasedMap (iter (dim q) Y).val (target ht).val,
      ∀ t u, f (box (dim q) Y t (P u)) = collect ht u.2 t := by
  have hc : Continuous (fun p : Cube (dim q) × Domain r n => collect ht p.2.2 p.1) := by
    have h : Continuous (fun p : Σ i : {k : ℕ // k ≤ n}, Tuple r i.val × Cube (dim q) =>
        collect ht p.2.1 p.2.2) :=
      continuous_sigma fun _ => (collect_cont ht).comp continuous_swap
    let e : Domain r n × Cube (dim q) ≃ₜ Σ i : {k : ℕ // k ≤ n}, Tuple r i.val × Cube (dim q) :=
      Homeomorph.sigmaProdDistrib
    exact (h.comp e.continuous).comp continuous_swap
  obtain ⟨g,hg,eg⟩ := factor hp.quot _ hc
    (fun t x y h => collect_graph ht ((hp.fiber x y).mp h) t)
  have gp (t) : g (t,Y.val.point) = (target ht).val.point := by
    let z : Tuple r 0 := (⟨Fin.elim0,fun i => Fin.elim0 i⟩,Fin.elim0)
    rw [← hp.empty z,eg]
    exact collect_low ht z t hq
  obtain ⟨k,hk,ek⟩ := lift_cube (B := Unit) (dim q) Y (target ht) (fun p => g p.2)
    (hg.comp continuous_snd) (fun _ => gp) (by
      intro b t x he
      obtain ⟨u,rfl⟩ := hp.quot.surjective x
      rw [eg]
      exact collect_edge ht _ _ he)
  refine ⟨⟨⟨fun x => k ((),x),hk.comp (continuous_const.prodMk continuous_id)⟩,?_⟩,?_⟩
  · exact (congrArg (fun x => k ((),x)) (box_pt (dim q) Y (fun _ => 0)).symm).trans
      ((ek () _ _).trans (gp _))
  · intro t u
    exact (ek () t _).trans (eg t u)

/-- Homotopy on the top power from the single scan to the identity. -/
def run (s : I) (t : Cube (dim q)) : power q r → (target ht).val :=
  Quot.lift (Sum.elim (fun u => scan ht (1/4) u t s) (fun _ => (target ht).val.point) :
    Raw q (Spaces.sphere r) → (target ht).val) (by
      intro x y h
      cases h with
      | perm z w τ =>
        change scan ht (1/4) (z,w) t s = scan ht (1/4) (⟨z.val ∘ τ,_⟩,w ∘ τ) t s
        have hc : center (r := r) (⟨z.val ∘ τ,z.property.comp τ.injective⟩,w ∘ τ) =
            center (r := r) (z,w) := by
          unfold center
          dsimp only
          rw [coords_perm]
        unfold scan zoom
        rw [hc]
        exact congrArg (box (dim q) ⟨power q r,ht⟩ _)
          (Quot.sound (Identify.perm (X := Spaces.sphere r) z
            (fun i => shrink (r := r) (1-(s:ℝ)) (w i)) τ))
      | collapse z w i hi =>
        change scan ht (1/4) (z,w) t s = (target ht).val.point
        have hl : label (r := r) (1-(s:ℝ)) (z,w) = (power q r).point := by
          refine Quot.sound (Identify.collapse _ _ i ?_)
          change shrink (r := r) _ (w i) = pole r
          rw [hi]
          exact shrink_pole _
        rw [scan,hl]
        exact box_pt _ _ _)

lemma run_pt (s : I) (t : Cube (dim q)) :
    run ht s t (power q r).point = (target ht).val.point := rfl

lemma run_cont :
    Continuous (fun p : (I × Cube (dim q)) × power q r => run ht p.1.1 p.1.2 p.2) := by
  have hq : IsQuotientMap (Quot.mk (Identify q (Spaces.sphere r))) :=
    isQuotientMap_quot_mk
  apply hq.continuous_lift_prod_right
  let D := I × Cube (dim q)
  let g (x : Raw q (Spaces.sphere r)) : C(D,(target ht).val) :=
    ⟨fun p => run ht p.1 p.2 (Quot.mk _ x),by
      rcases x with u|x
      · exact scan_cont ht continuous_const (fun _ => by norm_num : ∀ _ : I × Cube (dim q), (0:ℝ) < 1/4)
          continuous_const continuous_snd continuous_fst
      · exact continuous_const⟩
  have hg : Continuous g := by
    apply continuous_sum_dom.mpr
    constructor
    · have h : Continuous (fun p : Tuple r q × (I × Cube (dim q)) =>
          scan ht (1/4) p.1 p.2.2 p.2.1) :=
        scan_cont ht continuous_const (fun _ => by norm_num)
          continuous_fst continuous_snd.snd continuous_snd.fst
      exact (ContinuousMap.curry ⟨_,h⟩).continuous
    · exact continuous_of_discreteTopology
  exact (hg.comp continuous_snd).eval continuous_fst

lemma run_edge (s : I) (t : Cube (dim q)) (h : Edge t) (x : power q r) :
    run ht s t x = (target ht).val.point := by
  induction x using Quot.ind with
  | mk v =>
    rcases v with u|x
    · exact box_edge ⟨power q r,ht⟩ _ (zoom_edge (by norm_num : (0:ℝ) < 1/4)
        le_rfl u t s h) _
    · rfl

lemma run_one (t : Cube (dim q)) (x : power q r) :
    run ht 1 t x = box (dim q) ⟨power q r,ht⟩ t x := by
  induction x using Quot.ind with
  | mk v =>
    rcases v with u|⟨⟩
    · exact scan_one ht u t
    · exact (box_pt _ _ _).symm

lemma restriction (A Y : Obj) (j : BasedMap A.val Y.val) (p : BasedMap A.val (power q r))
    (f : BasedMap (iter (dim q) Y).val (target ht).val)
    (e : ∀ t x, f (box (dim q) Y t (j x)) = run ht 0 t (p x)) :
    (f.comp (act (dim q) (A := A) (B := Y) j)).hom.HomotopicRel
      (act (dim q) (A := A) (B := ⟨power q r,ht⟩) p).hom {(iter (dim q) A).val.point} := by
  obtain ⟨k,hk,ek⟩ := lift_cube (B := I) (dim q) A (target ht)
    (fun z => run ht z.1 z.2.1 (p z.2.2))
    ((run_cont ht).comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
      (p.hom.continuous.comp continuous_snd.snd)))
    (by intro b t; rw [p.point_eq]; exact run_pt ht b t)
    (fun b t x h => run_edge ht b t h _)
  refine ⟨{ toFun := k, continuous_toFun := hk, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    obtain ⟨t,y,rfl⟩ := box_surj _ A x
    change k (0,_) = f (act _ (A := A) (B := Y) j _)
    rw [ek,act_box,e]
  · intro x
    obtain ⟨t,y,rfl⟩ := box_surj _ A x
    change k (1,_) = act _ (A := A) (B := ⟨power q r,ht⟩) p _
    rw [ek,act_box,run_one]
  · rintro s x (hx : x = (iter (dim q) A).val.point)
    subst x
    change k (s,_) = (f.comp (act _ (A := A) (B := Y) j)) _
    rw [BasedMap.point_eq,← box_pt (dim q) A (fun _ => 0),ek,p.point_eq,run_pt]

/-- Finite stable James–Hopf extension for every presentation of the test stage. -/
theorem transfer : JamesTransferSpec.result := by
  intro _ r q N _ hq le Y hy P hp ht
  obtain ⟨f,hf⟩ := assemble ht hq ⟨Y,hy⟩ P hp
  obtain ⟨g,hg⟩ := stabilize (Y := ⟨Y,hy⟩) (Z := ⟨power q r,ht⟩) (dim q) f
  refine ⟨g,?_⟩
  intro A ha P' hp' j p hj low top
  apply hg ⟨A,ha⟩ j p
  apply restriction ht ⟨A,ha⟩ ⟨Y,hy⟩ j p f
  intro t x
  obtain ⟨⟨⟨n,hn⟩,u⟩,rfl⟩ := hp'.quot.surjective x
  rw [hj,hf]
  rcases hn.eq_or_lt with rfl|hl
  · rw [top,collect_top]
    rfl
  · rw [low _ hl,run_pt,collect_low ht u t hl]

end IndexGeometry.TOP05.JamesTransfer
