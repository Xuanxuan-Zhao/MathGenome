import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerCartanBounded
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerDiagonal
import Mathlib.Order.Fin.Tuple

noncomputable section
open CategoryTheory P202Specs.SingularChains Convexity
open P202Specs.AlexanderWhitney (postSimplex interval intervalInclusion)
universe w
namespace IndexGeometry.TOP05.OddCartan
open OddDiagonalSpec OddDiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p n m k : ℕ}

def Bounded (B : Diagonal.{w} p) : Prop :=
  ∀ r k, ∀ l ∈ (B.D r k).support, l.length = p ∧ ∀ c ∈ l, c.1 ≤ k

namespace Faces
abbrev E (m n : ℕ) := Fin (m+1) ↪o Fin (n+1)
def simplex (f : E m n) : Simplex (Model.{w} n) m :=
  ULift.up (SimplexCategory.toTop.map (SimplexCategory.mkHom f.toOrderHom))

lemma inj : Function.Injective (simplex.{w} (m:=m) (n:=n)) := by
  intro f g h
  ext i : 1
  have e := congrArg (fun s : Simplex (Model.{w} n) m =>
    ((show Model m ⟶ Model n from s.down) (ULift.up (StdSimplex.single i))).down) h
  change StdSimplex.map (R := ℝ) f (StdSimplex.single i) =
    StdSimplex.map (R := ℝ) g (StdSimplex.single i) at e
  rw [StdSimplex.map_single, StdSimplex.map_single] at e
  exact StdSimplex.single_injective e

def dropAt (f : E (m+1) n) (i : Fin (m+2)) : E m n := (Fin.succAboveOrderEmb i).trans f
lemma face_eq (f : E (m+1) n) (i : Fin (m+2)) :
    face i (simplex.{w} f) = simplex (dropAt f i) := by
  change ULift.up (SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ SimplexCategory.toTop.map (SimplexCategory.mkHom f.toOrderHom)) = ULift.up _
  rw [← Functor.map_comp]
  rfl

def join (f : E m n) (h : f 0 ≠ 0) : E (m+1) n :=
  .ofStrictMono _ (Fin.strictMono_cons.mpr (show (∀ i, (0 : Fin (n+1)) < f i) ∧ StrictMono f from
    ⟨fun i => lt_of_lt_of_le (Fin.pos_of_ne_zero h) (f.monotone (Fin.zero_le i)), f.strictMono⟩))

@[simp] lemma join_zero (f : E m n) (h) : join f h 0 = 0 := by
  change Fin.cons (α := fun _ => Fin (n+1)) 0 f 0 = _
  simp
@[simp] lemma join_succ (f : E m n) (h) (i : Fin (m+1)) : join f h i.succ = f i := by
  change Fin.cons (α := fun _ => Fin (n+1)) 0 f i.succ = _
  simp

def raw (n m : ℕ) : Chains ℤ (Model.{w} n) m →ₗ[ℤ] Chains ℤ (Model.{w} n) (m+1) := by
  classical
  exact extend (Function.extend simplex (fun f : E m n =>
    if h : f 0 = 0 then 0 else gen (simplex (join f h))) 0)

lemma raw_eq (f : E m n) :
    raw.{w} n m (gen (simplex f)) = if h : f 0 = 0 then 0 else gen (simplex (join f h)) := by
  rw [raw,gen,extend_single,inj.extend_apply]

lemma boundary_eq (f : E (m+1) n) :
    bd (Model.{w} n) m (gen (simplex f)) =
      ∑ i : Fin (m+2), (-1 : ℤ)^i.val • gen (simplex (dropAt f i)) := by
  simp_rw [← face_eq]
  exact P202.SingularChains.boundary_single ℤ ℤ _ m _ 1

def origin (n : ℕ) : E 0 n := .ofStrictMono _ (show StrictMono (fun _ : Fin 1 => (0 : Fin (n+1))) from
  fun i j h => False.elim (by omega))

lemma omit_join (f : E m n) (h) : dropAt (join f h) 0 = f := by
  ext i : 1
  exact join_succ f h i

lemma raw_zero (f : E 0 n) :
    bd (Model.{w} n) 0 (raw n 0 (gen (simplex f))) =
      gen (simplex f) - gen (simplex (origin n)) := by
  rw [raw_eq]
  split
  next h =>
    have e : f = origin n := by
      ext i : 1
      rw [show i = 0 by omega]
      exact h
    rw [e,map_zero,sub_self]
  next h =>
    have e : dropAt (join f h) 1 = origin n := by
      ext i : 1
      rw [show i = 0 by omega]
      exact join_zero f h
    rw [boundary_eq,Fin.sum_univ_two,omit_join,e]
    simp [sub_eq_add_neg]

lemma raw_succ (f : E (m+1) n) :
    bd (Model.{w} n) (m+1) (raw n (m+1) (gen (simplex f))) =
      gen (simplex f) - raw n m (bd _ m (gen (simplex f))) := by
  rw [raw_eq,boundary_eq,map_sum]
  split
  next h =>
    have ht (i : Fin (m+1)) : dropAt f i.succ 0 = 0 := by
      change f (i.succ.succAbove 0) = 0
      rw [Fin.succ_succAbove_zero,h]
    have hn : dropAt f 0 0 ≠ 0 := ne_of_gt (lt_of_eq_of_lt h.symm (f.strictMono (show (0 : Fin (m+2)) < (0 : Fin (m+1)).succ by simp)))
    have ej : join (dropAt f 0) hn = f := by
      ext i : 1
      cases i using Fin.cases with
      | zero => rw [join_zero,h]
      | succ i => exact join_succ _ _ i
    rw [map_zero,Fin.sum_univ_succ]
    simp [raw_eq,ht,hn,ej]
  next h =>
    have hn (i : Fin (m+2)) : dropAt f i 0 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (Fin.pos_of_ne_zero h) (f.monotone (Fin.zero_le _)))
    have ej (i : Fin (m+2)) : dropAt (join f h) i.succ = join (dropAt f i) (hn i) := by
      ext j : 1
      cases j using Fin.cases with
      | zero =>
        change join f h (i.succ.succAbove 0) = _
        rw [Fin.succ_succAbove_zero, join_zero,join_zero]
      | succ j =>
        change join f h (i.succ.succAbove j.succ) = _
        rw [Fin.succ_succAbove_succ,join_succ,join_succ]
        rfl
    rw [boundary_eq,Fin.sum_univ_succ,omit_join]
    simp [ej,raw_eq,hn,pow_succ,Finset.sum_neg_distrib,sub_eq_add_neg]


lemma extend_gen {X : TopCat.{w}} {A : Type*} [AddCommGroup A] (g : Simplex X m → A) (s : Simplex X m) : extend g (gen s) = g s := extend_single _ _

variable (H : Cone (Model.{w} n))

def repair : ∀ m, Chains ℤ (Model.{w} n) m →ₗ[ℤ] Chains ℤ (Model.{w} n) (m+1)
  | 0 => extend fun s =>
    raw n 0 (gen s) + H.c 0 (gen s - gen (simplex (origin n)) - bd _ 0 (raw n 0 (gen s)))
  | m+1 => extend fun s =>
    raw n (m+1) (gen s) + H.c (m+1)
      (gen s - repair m (bd _ m (gen s)) - bd _ (m+1) (raw n (m+1) (gen s)))

lemma bd_one (s : Simplex (Model.{w} n) 1) :
    bd _ 0 (gen s) = gen (face 0 s) - gen (face 1 s) :=
  (P202.SingularChains.boundary_single ℤ ℤ _ 0 s 1).trans (by simp [gen,Fin.sum_univ_two,sub_eq_add_neg])

lemma repair_zero (s : Simplex (Model.{w} n) 0) :
    bd _ 0 (repair H 0 (gen s)) = gen s - gen (simplex (origin n)) := by
  have hd (z : Chains ℤ (Model.{w} n) 1) : bd _ 0 (H.c 0 (bd _ 0 z)) = bd _ 0 z := by
    suffices e : ((bd _ 0).comp (H.c 0)).comp (bd _ 0) = bd _ 0 from DFunLike.congr_fun e z
    apply on_basis
    intro t
    change bd _ 0 (H.c 0 (bd _ 0 (gen t))) = bd _ 0 (gen t)
    rw [bd_one,map_sub,map_sub,H.zero,H.zero]
    abel
  rw [repair,extend_gen,map_add,map_sub,map_sub,map_sub,map_sub,hd]
  rw [H.zero,H.zero]
  abel

lemma repair_succ (m : ℕ) (z : Chains ℤ (Model.{w} n) (m+1)) :
    bd _ (m+1) (repair H (m+1) z) = z - repair H m (bd _ m z) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    suffices e : (bd _ (m+1)).comp (repair H (m+1)) = LinearMap.id - (repair H m).comp (bd _ m) from
      DFunLike.congr_fun e z
    apply on_basis
    intro s
    have dd (j : ℕ) (v : Chains ℤ (Model.{w} n) (j+2)) : bd _ j (bd _ (j+1) v) = 0 :=
      DFunLike.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ _ j) v
    have hx : bd _ m (gen s - repair H m (bd _ m (gen s))) = 0 := by
      rw [map_sub]
      cases m with
      | zero => rw [bd_one,map_sub,map_sub,repair_zero,repair_zero]; abel
      | succ j => rw [ih j (by omega),dd,map_zero,sub_zero,sub_self]
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
    rw [repair,extend_single,map_add,H.succ,map_sub,hx,dd,sub_self,map_zero]
    abel

def fixedCone : Cone (Model.{w} n) where
  base := simplex (origin n)
  c := repair H
  zero := repair_zero H
  succ := repair_succ H

lemma repaired (f : E m n) :
    (fixedCone H).c m (gen (simplex f)) = raw n m (gen (simplex f)) := by
  change repair H m _ = _
  induction m with
  | zero =>
    rw [repair,extend_gen,raw_zero,sub_self,map_zero,add_zero]
  | succ m ih =>
    rw [repair,extend_gen,raw_succ,boundary_eq,map_sum,map_sum]
    simp only [map_zsmul,ih]
    rw [sub_self,map_zero,add_zero]


def good (a : Cell (Model.{w} n)) := ∃ f : E a.1 n, a.2 = simplex f
def safe (n : ℕ) : Submodule ℤ (Tensor (Model.{w} n)) :=
  Finsupp.supported ℤ ℤ {l | ∀ a ∈ l, good a}

lemma pure {l : Word (Model.{w} n)} (hl : ∀ a ∈ l, good a) : pureWord l ∈ safe n :=
  Finsupp.single_mem_supported ℤ 1 hl

lemma preserve {z : Tensor (Model.{w} n)} (hz : z ∈ safe n)
    (F : Tensor (Model.{w} n) →ₗ[ℤ] Tensor (Model.{w} k))
    (h : ∀ l : Word (Model.{w} n), (∀ a ∈ l, good a) → F (pureWord l) ∈ safe k) :
    F z ∈ safe k := by
  rw [safe,Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,rfl⟩ := hx
    exact h l hl
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_zsmul]; exact Submodule.smul_mem _ _ ha

lemma cons {a : Cell (Model.{w} n)} (ha : good a) {z} (hz : z ∈ safe.{w} n) :
    prepend a z ∈ safe n := by
  apply preserve hz
  intro l hl
  rw [prepend_pure]
  exact pure (by simpa [ha] using hl)

lemma cone_front (f : E m n) {l : Word (Model.{w} n)} (hl : ∀ a ∈ l, good a) :
    front (m+1) ((fixedCone H).c m (gen (simplex f))) (pureWord l) ∈ safe n := by
  rw [repaired,raw_eq]
  split
  · simp
  next h =>
    rw [front_gen]
    exact cons ⟨join f h,rfl⟩ (pure hl)

lemma cone_safe {z} (hz : z ∈ safe.{w} n) : (fixedCone H).hom z ∈ safe n := by
  apply preserve hz
  intro l hl
  rw [Cone.hom_pure]
  induction l with
  | nil => simp [Cone.homWord]
  | cons a l ih =>
    obtain ⟨m,s⟩ := a
    obtain ⟨f,hf⟩ := hl _ List.mem_cons_self
    change E m n at f
    change s = simplex f at hf
    subst s
    have ht : ∀ a ∈ l, good a := fun a h => hl a (List.mem_cons_of_mem _ h)
    cases m with
    | zero =>
      rw [Cone.homWord]
      exact add_mem (cone_front H f ht) (cons ⟨origin n,rfl⟩ (ih ht))
    | succ m => rw [Cone.homWord]; exact cone_front H f ht

lemma coface_safe {z} (hz : z ∈ safe.{w} n) : cofaces n z ∈ safe (n+1) := by
  simp only [cofaces,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply preserve hz
  intro l hl
  rw [push_pure]
  apply pure
  intro a ha
  obtain ⟨⟨m,s⟩,hs,rfl⟩ := List.mem_map.mp ha
  obtain ⟨f,hf⟩ := hl _ hs
  change E m n at f
  change s = simplex f at hf
  subst s
  refine ⟨f.trans (Fin.succAboveOrderEmb i),?_⟩
  change ULift.up (SimplexCategory.toTop.map (SimplexCategory.mkHom f.toOrderHom) ≫
    SimplexCategory.toTop.map (SimplexCategory.δ i)) = ULift.up _
  rw [← Functor.map_comp]
  rfl

lemma rotate_safe {z} (hz : z ∈ safe.{w} n) : t _ z ∈ safe n := by
  apply preserve hz
  intro l hl
  cases l with
  | nil => rw [t,pureWord,extend_single,rotateWord]; exact pure hl
  | cons a l =>
    rw [t_cons,snoc_pure]
    apply Submodule.smul_mem
    apply pure
    simp only [List.mem_append,List.mem_singleton]
    rintro b (hb|rfl)
    · exact hl _ (List.mem_cons_of_mem _ hb)
    · exact hl _ List.mem_cons_self

lemma interval_good (f : E m n) (a k : ℕ) (h : a+k ≤ m) :
    good (⟨k,interval (simplex.{w} f) a k h⟩ : Cell (Model n)) := by
  let g : E k m := .ofStrictMono (fun i => ⟨a+i.val,by omega⟩)
    (fun i j hij => Nat.add_lt_add_left hij a)
  refine ⟨g.trans f,?_⟩
  change ULift.up (SimplexCategory.toTop.map (intervalInclusion a k m h) ≫
    SimplexCategory.toTop.map (SimplexCategory.mkHom f.toOrderHom)) = ULift.up _
  rw [← Functor.map_comp]
  rfl

lemma aw_safe (k : ℕ) (s : Simplex (Model.{w} n) m)
    (hs : good (⟨m,s⟩ : Cell (Model n))) :
    awIter _ k m (gen s) ∈ safe n := by
  induction k generalizing m with
  | zero =>
    rw [awIter,extend_gen]
    exact pure (by simpa)
  | succ k ih =>
    obtain ⟨f,hf⟩ := hs
    change E m n at f
    change s = simplex f at hf
    subst s
    rw [awIter,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [gen,RelativeLaws.cup_single,LinearMap.id_apply]
    have hi := i.property
    let b : Cell (Model.{w} n) := ⟨i.val.2,interval (simplex f) i.val.1 i.val.2 (by omega)⟩
    have hb : good b := interval_good _ _ _ _
    refine preserve (ih _ (interval_good f 0 i.val.1 (by omega))) (snoc b) ?_
    intro l hl
    rw [snoc_pure]
    apply pure
    simp only [List.mem_append,List.mem_singleton]
    rintro a (ha|rfl)
    · exact hl _ ha
    · exact hb


def contraction (n : ℕ) : Cone (Model.{w} n) :=
  letI : ContractibleSpace (Model.{w} n) := P202.CupProduct.DiagonalModels.model_contractible n
  Classical.choice (cone_exists _)

def fill (n : ℕ) := (fixedCone (contraction.{w} n)).hom

lemma fill_grade {z : Tensor (Model.{w} n)} (hz : z ∈ piece _ k m) :
    fill n z ∈ piece _ k (m+1) := by
  unfold fill
  refine piece_induction hz (P := fun v => (fixedCone (contraction n)).hom v ∈ piece _ k (m+1))
    (by simp) ?_ (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
    (fun r v hv => by rw [map_zsmul]; exact Submodule.smul_mem _ _ hv)
  intro l hl hd
  rw [Cone.hom_pure,← hl,← hd]
  exact Cone.hom_piece _ l

lemma fill_cycle {z : Tensor (Model.{w} n)} (hz : z ∈ piece _ k m)
    (hm : 0 < m) (hc : dT _ z = 0) : dT _ (fill n z) = z := by
  let C := fixedCone (contraction.{w} n)
  suffices h : dT _ (C.hom z) + C.hom (dT _ z) = z by simpa [hc,C,fill] using h
  refine piece_induction hz (P := fun v => dT _ (C.hom v) + C.hom (dT _ v) = v)
    (by simp) ?_ ?_ ?_
  · intro l _ hd
    rw [C.hom_pure,d_pure]
    exact C.hom_eq l (hd.symm ▸ hm)
  · intro u v hu hv
    simp only [map_add]
    rw [add_add_add_comm,hu,hv]
  · intro r v hv
    simp only [map_zsmul,← smul_add,hv]

def supported (x : Family.{w}) := ∀ n, x n ∈ safe n
variable {x : Family.{w}} {r : ℕ}

lemma coeff_safe (p j : ℕ) (hx : supported x) : supported (coeff p j x) := by
  intro n
  simp only [coeff,step]
  split
  · exact sub_mem (rotate_safe (hx n)) (hx n)
  · rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    clear hi
    induction i with
    | zero => exact hx n
    | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact rotate_safe ih

def liftFaces (r : ℕ) (x : Family.{w}) : Family.{w}
  | 0 => 0
  | n+1 => fill (n+1) (x (n+1) + (-1 : ℤ)^(r+1) • cofaces n (liftFaces r x n))

lemma lift_safe (r : ℕ) (hs : supported x) : supported (liftFaces r x) := by
  intro n
  induction n with
  | zero => rw [liftFaces]; exact zero_mem _
  | succ n ih =>
    rw [liftFaces]
    exact cone_safe _ (add_mem (hs _) (Submodule.smul_mem _ _ (coface_safe ih)))

lemma lift_eq (hx : homogeneous p r x) (hc : diff r x = 0) (h0 : x 0 = 0) :
    homogeneous p (r+1) (liftFaces r x) ∧ diff (r+1) (liftFaces r x) = x := by
  let y := liftFaces r x
  have h (n : ℕ) : y n ∈ piece _ p (n+(r+1)) ∧ diff (r+1) y n = x n := by
    induction n with
    | zero => simp [y,liftFaces,diff,h0]
    | succ n ih =>
      let z := x (n+1) + (-1 : ℤ)^(r+1) • cofaces n (y n)
      have hz : z ∈ piece _ p (n+1+r) := by
        apply add_mem (hx _)
        apply Submodule.smul_mem
        rw [show n+1+r = n+(r+1) by omega]
        exact cofaces_piece ih.1
      have he : cofaces n (dT _ (y n)) = cofaces n (x n) := by
        rw [← ih.2]
        cases n with
        | zero => rfl
        | succ n => simp only [diff,map_sub,map_zsmul,cofaces_squared,smul_zero,sub_zero]
      have hz' : dT _ z = 0 := by
        dsimp only [z]
        rw [map_add,map_zsmul,d_cofaces,he,pow_succ,mul_neg_one,neg_smul,← sub_eq_add_neg]
        exact congrFun hc (n+1)
      have ey : y (n+1) = fill _ z := liftFaces.eq_2 _ _ _
      rw [diff,ey,← Nat.add_assoc (n+1) r 1]
      exact ⟨fill_grade hz,sub_eq_iff_eq_add.mpr (fill_cycle hz (by omega) hz')⟩
  exact ⟨fun n => (h n).1,funext fun n => (h n).2⟩

def stages (p : ℕ) : ℕ → Family.{w}
  | 0 => start p
  | j+1 => liftFaces j (coeff p j (stages p j))

lemma stages_safe (p j : ℕ) : supported (stages.{w} p j) := by
  induction j with
  | zero =>
    intro n
    rw [stages]
    apply aw_safe
    refine ⟨(OrderIso.refl _).toOrderEmbedding,?_⟩
    change ULift.up (𝟙 (Model n)) = ULift.up (SimplexCategory.toTop.map (𝟙 _))
    rw [SimplexCategory.toTop.map_id]
  | succ j ih => rw [stages]; exact lift_safe _ (coeff_safe _ _ ih)

lemma stages_law (hp : p.Prime) (j : ℕ) : homogeneous p j (stages.{w} p j) ∧
    diff (j+1) (stages.{w} p (j+1)) = coeff p j (stages p j) ∧
    homogeneous p (j+1) (stages.{w} p (j+1)) := by
  induction j with
  | zero =>
    have hg : homogeneous p 0 (stages.{w} p 0) := by
      intro n
      have h := aw_piece (p-1) (ULift.up (𝟙 _) : Simplex (Model.{w} n) n)
      rw [Nat.sub_add_cancel hp.pos] at h
      exact h
    have hc : diff 0 (coeff p 0 (stages.{w} p 0)) = 0 := by
      rw [diff_coeff,stages,start_chain OrdinaryProducts.cupLeibniz,coeff_zero]
    have h := lift_eq (coeff_grade 0 hg) hc (sub_eq_zero.mpr (start_fixed p))
    exact ⟨hg,h.2,h.1⟩
  | succ j ih =>
    have hc : diff (j+1) (coeff p (j+1) (stages.{w} p (j+1))) = 0 := by
      rw [diff_coeff,ih.2.1,coeff_sq _ ih.1]
    have hz : coeff p (j+1) (stages.{w} p (j+1)) 0 = 0 := by
      rw [stages,coeff,liftFaces,map_zero]
    have h := lift_eq (coeff_grade _ ih.2.2) hc hz
    exact ⟨ih.2.2,h.2,h.1⟩

end Faces

open Faces in
theorem boundedDiagonal (p : ℕ) (hp : p.Prime) (_ho : Odd p) :
    ∃ B : Diagonal.{w} p, Bounded B := by
  refine ⟨⟨stages p,fun j => (stages_law hp j).1,rfl,
    start_chain OrdinaryProducts.cupLeibniz p,fun j => (stages_law hp j).2.1⟩,?_⟩
  intro r k l hl
  have hg := (Finsupp.mem_supported ℤ _).mp ((stages_law.{w} hp r).1 k) hl
  refine ⟨hg.1,?_⟩
  intro c hc
  obtain ⟨f,_⟩ := (Finsupp.mem_supported ℤ _).mp (stages_safe.{w} p r k) hl c hc
  have h := Fintype.card_le_of_injective f f.injective
  simpa using h

end IndexGeometry.TOP05.OddCartan

