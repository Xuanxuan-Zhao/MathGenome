import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Comparison

/-- The page numbered r here is E_(r+2). Use zero groups off the first quadrant.
The differential lands in cycles and its image is the kernel of passage to
the next page. Keeping the cycles separate avoids quotient representatives. -/
structure Pages where
  E : ℕ → ℤ → ℤ → Type
  Z : ℕ → ℤ → ℤ → Type
  [addE : ∀ r p q, AddCommGroup (E r p q)]
  [addZ : ∀ r p q, AddCommGroup (Z r p q)]
  inc : ∀ r p q, Z r p q →+ E r p q
  proj : ∀ r p q, Z r p q →+ E (r+1) p q
  diff : ∀ (r : ℕ) (p q i j : ℤ), i = p+(r : ℤ)+2 → j = q-(r : ℤ)-1 → E r p q →+ Z r i j
  mono : ∀ r p q, Function.Injective (inc r p q)
  epi : ∀ r p q, Function.Surjective (proj r p q)
  exactIn : ∀ (r : ℕ) (p q i j : ℤ) (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1) z,
    proj r i j z = 0 ↔ ∃ x, diff r p q i j a b x = z
  exactOut : ∀ (r : ℕ) (p q i j : ℤ) (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1) x,
    diff r p q i j a b x = 0 ↔ ∃ z, inc r p q z = x
  outside : ∀ r p q, p < 0 ∨ q < 0 → Subsingleton (E r p q)

attribute [local instance] Pages.addE Pages.addZ
end Comparison
namespace Filtered
open Comparison

/-- A bounded first-quadrant filtration in a single ambient additive group.
F p t consists of total degree t cochains of filtration at least p. -/
structure Complex where
  C : Type
  [add : AddCommGroup C]
  F : ℤ → ℤ → AddSubgroup C
  D : C →+ C
  square : ∀ x, D (D x) = 0
  preserves : ∀ p t x, x ∈ F p t → D x ∈ F p (t+1)
  anti : ∀ {p i t}, p ≤ i → F i t ≤ F p t
  full : ∀ {p t}, p ≤ 0 → F p t = F 0 t
  bounded : ∀ {p t}, t < p → ∀ x ∈ F p t, x = 0

attribute [local instance] Complex.add

namespace Complex
variable (A : Complex)

def Z (t p l : ℤ) := A.F p t ⊓ (A.F l (t+1)).comap A.D

def N (t p k : ℤ) := A.Z t (p+1) (p+k) ⊔
  (A.Z (t-1) (p-k+1) p).map A.D

lemma memZ {t p l : ℤ} {x : A.C} :
    x ∈ A.Z t p l ↔ x ∈ A.F p t ∧ A.D x ∈ A.F l (t+1) := Iff.rfl

lemma memN {t p k : ℤ} {x : A.C} :
    x ∈ A.N t p k ↔ ∃ a ∈ A.Z t (p+1) (p+k), ∃ b ∈ A.Z (t-1) (p-k+1) p,
      a + A.D b = x := by
  simp only [N,AddSubgroup.mem_sup,AddSubgroup.mem_map]
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,rfl⟩,he⟩
    exact ⟨a,ha,b,hb,he⟩
  · rintro ⟨a,ha,b,hb,he⟩
    exact ⟨a,ha,_,⟨b,hb,rfl⟩,he⟩

lemma higher {t p k : ℤ} {x : A.C} (hx : x ∈ A.Z t (p+1) (p+k)) :
    x ∈ A.N t p k := le_sup_left (a := A.Z t (p+1) (p+k)) hx

lemma exact {t p k : ℤ} {x : A.C} (hx : x ∈ A.Z (t-1) (p-k+1) p) :
    A.D x ∈ A.N t p k :=
  (A.memN).mpr ⟨0,AddSubgroup.zero_mem _,x,hx,zero_add _⟩

lemma forward {t p k : ℤ} {x : A.C} (hx : x ∈ A.Z t p (p+k+1))
    (he : x ∈ A.N t p k) : x ∈ A.N t p (k+1) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := A.memN.mp he
  have h := (A.memZ.mp hx).2
  rw [map_add,A.square,add_zero] at h
  refine A.memN.mpr ⟨a,⟨ha.1,?_⟩,b,⟨?_,hb.2⟩,rfl⟩
  · rw [← add_assoc]; exact h
  · exact A.anti (by omega : p-(k+1)+1 ≤ p-k+1) hb.1

lemma d_cycle {t p l u : ℤ} {x : A.C} (hx : x ∈ A.Z t p l) :
    A.D x ∈ A.Z (t+1) l u := by
  rw [memZ,A.square]
  exact ⟨hx.2,AddSubgroup.zero_mem _⟩

lemma d_null {t p k : ℤ} {x : A.C} (he : x ∈ A.N t p k) :
    A.D x ∈ A.N (t+1) (p+k) k := by
  obtain ⟨a,ha,b,hb,rfl⟩ := A.memN.mp he
  rw [map_add,A.square,add_zero]
  apply A.exact
  simpa using ha

abbrev Quot (t p k l : ℤ) := (A.Z t p l) ⧸ ((A.N t p k).comap (A.Z t p l).subtype)

def cls {t p l : ℤ} (k : ℤ) (x : A.C) (hx : x ∈ A.Z t p l) : A.Quot t p k l :=
  QuotientAddGroup.mk' _ (⟨x,hx⟩ : A.Z t p l)

lemma mk_eq {t p k l : ℤ} {x y : A.C} {hx : x ∈ A.Z t p l} {hy : y ∈ A.Z t p l} :
    A.cls k x hx = A.cls k y hy ↔ x-y ∈ A.N t p k := QuotientAddGroup.eq_iff_sub_mem

lemma mk_zero {t p k l : ℤ} {x : A.C} {hx : x ∈ A.Z t p l} :
    A.cls k x hx = 0 ↔ x ∈ A.N t p k := QuotientAddGroup.eq_zero_iff _

lemma reps {t p k l : ℤ} (x : A.Quot t p k l) :
    ∃ y : A.C, ∃ hy : y ∈ A.Z t p l, A.cls k y hy = x := by
  obtain ⟨⟨y,hy⟩,e⟩ := QuotientAddGroup.mk'_surjective _ x
  exact ⟨y,hy,e⟩

def descend {t p k l t' p' k' l' : ℤ} (f : A.C →+ A.C)
    (hz : ∀ x ∈ A.Z t p l, f x ∈ A.Z t' p' l')
    (hn : ∀ x ∈ A.Z t p l, x ∈ A.N t p k → f x ∈ A.N t' p' k') :
    A.Quot t p k l →+ A.Quot t' p' k' l' :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp
    ((f.comp (A.Z t p l).subtype).codRestrict (A.Z t' p' l') (fun x => hz _ x.property)))
      (fun x hx => (A.mk_zero (hx := hz _ x.property)).mpr (hn x.val x.property hx))

variable {t p k : ℤ}
abbrev term (k t p : ℤ) := A.Quot t p k (p+k)
abbrev closed (k t p : ℤ) := A.Quot t p k (p+k+1)

def inc (k t p : ℤ) : A.closed k t p →+ A.term k t p :=
  A.descend (AddMonoidHom.id _) (fun _ hx => ⟨hx.1,
    A.anti (by omega : p+k ≤ p+k+1) (A.memZ.mp hx).2⟩) (fun _ _ h => h)

def proj (k t p : ℤ) : A.closed k t p →+ A.term (k+1) t p :=
  A.descend (AddMonoidHom.id _) (fun _ hx => by rw [← add_assoc]; exact hx)
    (fun _ hx h => A.forward hx h)

def differential (k t p : ℤ) : A.term k t p →+ A.closed k (t+1) (p+k) :=
  A.descend A.D (fun _ hx => A.d_cycle hx) (fun _ _ h => A.d_null h)

lemma weaken {x : A.C} (hx : x ∈ A.Z t p (p+k+1)) : x ∈ A.Z t p (p+k) :=
  ⟨hx.1,A.anti (by omega : p+k ≤ p+k+1) (A.memZ.mp hx).2⟩

lemma inc_cls {x : A.C} (hx : x ∈ A.Z t p (p+k+1)) :
    A.inc k t p (A.cls k x hx) = A.cls k x (A.weaken hx) := rfl

lemma proj_cls {x : A.C} (hx : x ∈ A.Z t p (p+k+1)) :
    A.proj k t p (A.cls k x hx) =
    A.cls (k+1) x (show x ∈ A.Z t p (p+(k+1)) by rw [← add_assoc]; exact hx) := rfl

lemma diff_cls {x : A.C} (hx : x ∈ A.Z t p (p+k)) :
    A.differential k t p (A.cls k x hx) =
    A.cls k (A.D x) (A.d_cycle (u := p+k+k+1) hx) := rfl

lemma mono (k t p : ℤ) : Function.Injective (A.inc k t p) := by
  intro x y h
  obtain ⟨a,ha,rfl⟩ := A.reps x
  obtain ⟨b,hb,rfl⟩ := A.reps y
  rw [A.inc_cls,A.inc_cls,A.mk_eq] at h
  exact A.mk_eq.mpr h

lemma epi (k t p : ℤ) : Function.Surjective (A.proj k t p) := by
  intro x
  obtain ⟨a,ha,rfl⟩ := A.reps x
  have hb : a ∈ A.Z t p (p+k+1) := by rw [add_assoc]; exact ha
  exact ⟨A.cls k a hb,rfl⟩

lemma exactIn (k t p : ℤ) (z : A.closed k (t+1) (p+k)) :
    A.proj k (t+1) (p+k) z = 0 ↔ ∃ x, A.differential k t p x = z := by
  constructor
  · obtain ⟨y,hy,rfl⟩ := A.reps z
    rw [A.proj_cls,A.mk_zero,A.memN]
    rintro ⟨a,ha,b,hb,rfl⟩
    have h : b ∈ A.Z t p (p+k) := by
      rw [show t+1-1=t by omega,show p+k-(k+1)+1=p by omega] at hb
      exact hb
    refine ⟨A.cls k b h,?_⟩
    rw [A.diff_cls,eq_comm,A.mk_eq,add_sub_cancel_right]
    apply A.higher
    rw [show p+k+(k+1) = p+k+k+1 by omega] at ha
    exact ⟨ha.1,A.anti (by omega : p+k+k ≤ p+k+k+1) (A.memZ.mp ha).2⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨a,ha,rfl⟩ := A.reps x
    rw [A.diff_cls,A.proj_cls,A.mk_zero]
    apply A.exact
    rw [show t+1-1=t by omega,show p+k-(k+1)+1=p by omega]
    exact ha

lemma exactOut (k t p : ℤ) (x : A.term k t p) :
    A.differential k t p x = 0 ↔ ∃ z, A.inc k t p z = x := by
  constructor
  · obtain ⟨a,ha,rfl⟩ := A.reps x
    rw [A.diff_cls,A.mk_zero,A.memN]
    rintro ⟨u,hu,b,hb,e⟩
    rw [show t+1-1=t by omega,show p+k-k+1=p+1 by omega] at hb
    have hc : a-b ∈ A.Z t p (p+k+1) := by
      refine ⟨(A.F p t).sub_mem ha.1 (A.anti (by omega : p ≤ p+1) hb.1),?_⟩
      change A.D (a-b) ∈ A.F (p+k+1) (t+1)
      rw [map_sub,← e,add_sub_cancel_right]
      exact hu.1
    refine ⟨A.cls k _ hc,?_⟩
    rw [inc_cls,eq_comm,A.mk_eq,sub_sub_cancel]
    exact A.higher hb
  · rintro ⟨z,rfl⟩
    obtain ⟨a,ha,rfl⟩ := A.reps z
    rw [inc_cls,diff_cls,mk_zero]
    exact A.higher (A.d_cycle ha)

lemma outside (k p q : ℤ) (h : p < 0 ∨ q < 0) :
    Subsingleton (A.term k (p+q) p) := by
  have eq (x : A.term k (p+q) p) : x = 0 := by
    obtain ⟨a,ha,rfl⟩ := A.reps x
    rw [mk_zero]
    rcases h with hp|hq
    · refine A.higher ⟨?_,ha.2⟩
      rw [A.full (by omega : p+1 ≤ 0),← A.full hp.le]
      exact ha.1
    · rw [A.bounded (by omega : p+q < p) a ha.1]
      exact AddSubgroup.zero_mem _
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

/-- Transfer the output degree along an equality of bidegrees. -/
def move (k : ℤ) {t p u i : ℤ} (ht : t = u) (hp : p = i) :
    A.closed k t p ≃+ A.closed k u i := by
  subst u i
  exact AddEquiv.refl _

def pageDiff (r : ℕ) (p q i j : ℤ) (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1) :
    A.term (r+2) (p+q) p →+ A.closed (r+2) (i+j) i :=
  (A.move (r+2) (by omega : p+q+1=i+j) (by omega : p+((r : ℤ)+2)=i)).toAddMonoidHom.comp
    (A.differential (r+2) (p+q) p)

lemma proj_move (k : ℤ) {t p u i : ℤ} (ht : t = u) (hp : p = i) (x : A.closed k t p) :
    A.proj k u i (A.move k ht hp x) = 0 ↔ A.proj k t p x = 0 := by
  subst u i; rfl

def pages : Pages where
  E r p q := A.term (r+2) (p+q) p
  Z r p q := A.closed (r+2) (p+q) p
  inc r p q := A.inc (r+2) (p+q) p
  proj r p q := A.proj (r+2) (p+q) p
  diff := A.pageDiff
  mono r p q := A.mono _ _ _
  epi r p q := A.epi _ _ _
  exactIn := by
    intro r p q i j a b z
    let e := A.move (r+2) (by omega : p+q+1=i+j) (by omega : p+((r : ℤ)+2)=i)
    obtain ⟨x,rfl⟩ := e.surjective z
    refine (A.proj_move _ _ _ x).trans ((A.exactIn _ _ _ x).trans ?_)
    exact exists_congr (fun y => (e.injective.eq_iff (a := A.differential _ _ _ y) (b := x)).symm)
  exactOut := by
    intro r p q i j a b x
    let e := A.move (r+2) (by omega : p+q+1=i+j) (by omega : p+((r : ℤ)+2)=i)
    exact (map_eq_zero_iff _ e.injective).trans (A.exactOut _ _ _ x)
  outside := fun r p q => A.outside _ p q

/-- Vanishing of total cohomology away from degree zero. -/
def Acyclic : Prop := ∀ t : ℤ, 0 < t → ∀ x ∈ A.F 0 t, A.D x = 0 →
    ∃ b ∈ A.F 0 (t-1), A.D b = x

end Complex
end Filtered
namespace Prisms
open CategoryTheory
open scoped unitInterval
abbrev Δ (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

def face {n : ℕ} (i : Fin (n+2)) : C(Δ n, Δ (n+1)) :=
  (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom

lemma face_face {n : ℕ} {i j : Fin (n+2)} (h : i ≤ j) (x : Δ n) :
    face j.succ (face i x) = face i.castSucc (face j x) := by
  have e := congrArg SimplexCategory.toTop₀.map (SimplexCategory.δ_comp_δ h)
  rw [Functor.map_comp,Functor.map_comp] at e
  exact congrArg (fun f => f x) e

lemma cancel (x : ZMod 2) : x + x = 0 := by revert x; decide

lemma faces_sum {n : ℕ} (f : Fin (n+1) → Fin n → ZMod 2)
    (h : ∀ i j, i ≤ j → f j.succ i = f i.castSucc j) :
    ∑ i, ∑ j, f i j = 0 := by
  have split (i : Fin (n+1)) (j : Fin n) :
      f i j = (if j.castSucc < i then f i j else 0) +
        (if i ≤ j.castSucc then f i j else 0) := by
    by_cases e : j.castSucc < i
    · simp [e,not_le.mpr e]
    simp [e,le_of_not_gt e]
  conv => lhs; arg 2; ext i; arg 2; ext j; rw [split]
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i : Fin (n+1) =>
    ∑ j : Fin n, if i ≤ j.castSucc then f i j else 0)]
  have hn (j : Fin n) : ¬ Fin.last n ≤ j.castSucc := not_le.mpr (Fin.castSucc_lt_last j)
  simp only [Fin.not_lt_zero,hn,ite_false,Finset.sum_const_zero,zero_add,add_zero,
    Fin.castSucc_lt_succ_iff,Fin.castSucc_le_castSucc_iff]
  rw [Finset.sum_comm]
  suffices (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then f j.succ i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then f i.castSucc j else 0 by rw [this,cancel]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases e : i ≤ j <;> simp [e,h]

/-- Prisms in the space of paths starting at b whose endpoints are constant
in the vertical simplex coordinate. -/
structure Cell {B : Type} [TopologicalSpace B] (b : B) (p q : ℕ) where
  eval : C(Δ p × Δ q × I,B)
  start : ∀ x y, eval (x,y,0) = b
  finish : ∀ x y z, eval (x,y,1) = eval (x,z,1)

variable {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ}

lemma Cell.ext {u v : Cell b p q}
    (e : ∀ x y t, u.eval (x,y,t) = v.eval (x,y,t)) : u = v := by
  cases u; cases v
  congr
  exact ContinuousMap.ext (fun ⟨x,y,t⟩ => e x y t)

def hface (i : Fin (p+2)) (u : Cell b (p+1) q) : Cell b p q where
  eval := ⟨fun z => u.eval (face i z.1,z.2),by fun_prop⟩
  start x y := u.start _ _
  finish x y z := u.finish _ _ _

def vface (j : Fin (q+2)) (u : Cell b p (q+1)) : Cell b p q where
  eval := ⟨fun z => u.eval (z.1,face j z.2.1,z.2.2),by fun_prop⟩
  start x y := u.start _ _
  finish x y z := u.finish _ _ _

abbrev Co (b : B) := ∀ p q : ℕ, Cell b p q → ZMod 2

def dh (x : Co b) : Co b
  | 0, _, _ => 0
  | p+1, q, u => ∑ i, x p q (hface i u)

def dv (x : Co b) : Co b
  | _, 0, _ => 0
  | p, q+1, u => ∑ i, x p q (vface i u)

lemma dh_dh (x : Co b) : dh (dh x) = 0 := by
  funext p q u
  match p with
  | 0 => rfl
  | 1 => simp [dh]
  | n+2 =>
    simp only [dh,Pi.zero_apply]
    apply faces_sum
    intro i j h
    apply congrArg (x n q)
    exact Cell.ext fun a c t => congrArg (fun z => u.eval (z,c,t)) (face_face h a)

lemma dv_dv (x : Co b) : dv (dv x) = 0 := by
  funext p q u
  match q with
  | 0 => rfl
  | 1 => simp [dv]
  | n+2 =>
    simp only [dv,Pi.zero_apply]
    apply faces_sum
    intro i j h
    apply congrArg (x p n)
    exact Cell.ext fun a c t => congrArg (fun z => u.eval (a,z,t)) (face_face h c)

lemma commute (x : Co b) : dh (dv x) = dv (dh x) := by
  funext p q u
  cases p <;> cases q <;> simp only [dh,dv,Finset.sum_const_zero]
  rw [Finset.sum_comm]
  rfl

lemma dh_add (x y : Co b) : dh (x+y) = dh x + dh y := by
  funext p q u
  cases p <;> simp [dh,Finset.sum_add_distrib]

lemma dv_add (x y : Co b) : dv (x+y) = dv x + dv y := by
  funext p q u
  cases q <;> simp [dv,Finset.sum_add_distrib]

def D (b : B) : Co b →+ Co b := AddMonoidHom.mk'
  (fun x => dh x + dv x) (fun x y => by rw [dh_add,dv_add]; abel)

lemma square (x : Co b) : D b (D b x) = 0 := by
  change dh (dh x + dv x) + dv (dh x + dv x) = 0
  rw [dh_add,dv_add,dh_dh,dv_dv,zero_add,add_zero,commute]
  funext p q u
  exact cancel _

/-- Support in one total degree and in a half-plane. -/
def pieces (b : B) (flip : Bool) (i t : ℤ) : AddSubgroup (Co b) where
  carrier := {x | ∀ p q u, x p q u ≠ 0 →
    (↑p : ℤ) + q = t ∧ i ≤ if flip then (q : ℤ) else p}
  zero_mem' := fun _ _ _ h => (h rfl).elim
  add_mem' := by
    intro x y hx hy p q u h
    by_cases ex : x p q u = 0
    · exact hy p q u (by simpa [ex] using h)
    exact hx p q u ex
  neg_mem' := by
    intro x hx p q u h
    exact hx p q u (by simpa using h)

lemma preserved (flip : Bool) (i t : ℤ) (x : Co b) (h : x ∈ pieces b flip i t) :
    D b x ∈ pieces b flip i (t+1) := by
  intro p q u hn
  change dh x p q u + dv x p q u ≠ 0 at hn
  by_cases e : dh x p q u = 0
  · rw [e,zero_add] at hn
    cases q with
    | zero => exact (hn rfl).elim
    | succ q =>
      rw [dv] at hn
      obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      have ht := h p q (vface j u) hj
      cases flip <;> simp at ht ⊢ <;> omega
  · cases p with
    | zero => exact (e rfl).elim
    | succ p =>
      rw [dh] at e
      obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
      have ht := h p q (hface j u) hj
      cases flip <;> simp at ht ⊢ <;> omega

def total (b : B) (flip : Bool) : Filtered.Complex where
  C := Co b
  F := pieces b flip
  D := D b
  square := square
  preserves := preserved flip
  anti := by
    intro p i t h x hx a c u e
    exact ⟨(hx a c u e).1,h.trans (hx a c u e).2⟩
  full := by
    intro p t hp
    apply le_antisymm
    · intro x hx a c u e
      exact ⟨(hx a c u e).1,by cases flip <;> simp⟩
    · intro x hx a c u e
      exact ⟨(hx a c u e).1,hp.trans (hx a c u e).2⟩
  bounded := by
    intro p t ht x hx
    funext a c u
    by_contra he
    have h := hx a c u he
    cases flip <;> simp at h <;> omega

def atCell (p q : ℕ) (x : Cell b p q → ZMod 2) : Co b :=
  fun i => if hi : i = p then hi.symm ▸ (fun j => if hj : j = q then hj.symm ▸ x else 0 :
    ∀ j, Cell b p j → ZMod 2) else 0

open scoped Simplicial
abbrev SMap (i p : ℕ) := ⦋i⦌ ⟶ ⦋p⦌

def realize {i p : ℕ} (f : SMap i p) : C(Δ i, Δ p) := (SimplexCategory.toTop₀.map f).hom
def rect {i j : ℕ} (u : Cell b p q) (f : SMap i p) (g : SMap j q) : Cell b i j where
  eval := ⟨fun z => u.eval (realize f z.1,
    realize g z.2.1,z.2.2), by fun_prop⟩
  start _ _ := u.start _ _
  finish _ _ _ := u.finish _ _ _

def seg (a m n : ℕ) (h : a+m ≤ n) : SMap m n :=
  SimplexCategory.mkHom ⟨fun i => ⟨a+i.val, by omega⟩,fun i j e => by
    change a+i.val ≤ a+j.val
    omega⟩

def front (i : Fin (p+1)) : SMap i.val p := seg 0 i.val p (by omega)
def back (i : Fin (p+1)) : SMap (p-i.val) p := seg i.val _ p (by omega)

def cup (x y : Co b) : Co b := fun p q u =>
  ∑ i : Fin (p+1), ∑ j : Fin (q+1),
    x _ _ (rect u (front i) (front j)) * y _ _ (rect u (back i) (back j))

def one (b : B) : Co b := atCell 0 0 (fun _ => 1)



def Expected.acyclic : Prop := ∀ {B : Type} [TopologicalSpace B] (b : B),
  (total b false).Acyclic

def Expected.convergence : Prop := ∀ {B : Type} [TopologicalSpace B] (b : B),
  ∀ p q : ℤ, p ≠ 0 ∨ q ≠ 0 → ∃ k : ℕ, ∀ r ≥ k, Subsingleton ((total b false).pages.E r p q)

def Expected.cup_add_left : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ x y z : Co b, cup (x+y) z = cup x z + cup y z

def Expected.cup_add_right : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ x y z : Co b, cup x (y+z) = cup x y + cup x z

def Expected.cup_smul_left : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ (c : ZMod 2) (x y : Co b), cup (c • x) y = c • cup x y

def Expected.cup_smul_right : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ (c : ZMod 2) (x y : Co b), cup x (c • y) = c • cup x y

def Expected.cup_assoc : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ x y z : Co b, cup (cup x y) z = cup x (cup y z)

def Expected.one_cup : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ x : Co b, cup (one b) x = x

def Expected.cup_one : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ x : Co b, cup x (one b) = x

def Expected.cup_mem : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ {i j t s : ℤ} {x y : Co b}, x ∈ pieces b false i t → y ∈ pieces b false j s → cup x y ∈ pieces b false (i+j) (t+s)

def Expected.D_cup : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B},
  ∀ x y : Co b, D b (cup x y) = cup (D b x) y + cup x (D b y)

end Prisms
end IndexGeometry.TOP05.UniversalSquareStep
