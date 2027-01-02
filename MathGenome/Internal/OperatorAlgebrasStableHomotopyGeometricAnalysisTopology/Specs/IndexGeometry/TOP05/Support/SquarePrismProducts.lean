import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SquarePrismConvergence
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Algebra.Module.ZMod

noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Comparison
attribute [local instance] Pages.addE Pages.addZ

structure Map (A B : Pages) where
  f : ∀ r p q, A.E r p q →+ B.E r p q
  g : ∀ r p q, A.Z r p q →+ B.Z r p q
  inc : ∀ r p q z, f r p q (A.inc r p q z) = B.inc r p q (g r p q z)
  proj : ∀ r p q z, f (r+1) p q (A.proj r p q z) = B.proj r p q (g r p q z)
  diff : ∀ (r : ℕ) (p q i j : ℤ) a b x,
    g r i j (A.diff r p q i j a b x) = B.diff r p q i j a b (f r p q x)

namespace Map
variable {A B : Pages} (φ : Map A B) {r : ℕ} {p q i j : ℤ}

lemma inc_onto (A : Pages) (h : q ≤ r) : Function.Surjective (A.inc r p q) := by
  intro x
  apply (A.exactOut r p q (p+(r : ℤ)+2) (q-(r : ℤ)-1) rfl rfl x).mp
  apply A.mono r _ _
  exact (A.outside r _ _ (.inr (by omega))).elim _ _

lemma injZ (h : Function.Injective (φ.f r p q)) : Function.Injective (φ.g r p q) := by
  intro x y e
  apply A.mono r p q
  apply h
  rw [φ.inc,φ.inc,e]

lemma lift_cycles (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1)
    (h : Function.Surjective (φ.f r p q)) (hi : Function.Injective (φ.f r i j)) :
    Function.Surjective (φ.g r p q) := by
  intro z
  obtain ⟨x,hx⟩ := h (B.inc r p q z)
  have he : A.diff r p q i j a b x = 0 := by
    apply φ.injZ hi
    rw [map_zero,φ.diff,hx]
    exact (B.exactOut r p q i j a b _).2 ⟨_,rfl⟩
  obtain ⟨y,rfl⟩ := (A.exactOut r p q i j a b _).1 he
  exact ⟨y,B.mono r p q ((φ.inc r p q y).symm.trans hx)⟩

lemma next_surj (h : Function.Surjective (φ.g r p q)) :
    Function.Surjective (φ.f (r+1) p q) := by
  intro y
  obtain ⟨z,rfl⟩ := B.epi r p q y
  obtain ⟨x,rfl⟩ := h z
  exact ⟨_,φ.proj r p q x⟩

lemma next_inj (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1)
    (h : Function.Surjective (φ.f r p q)) (hi : Function.Injective (φ.f r i j)) :
    Function.Injective (φ.f (r+1) i j) := by
  apply (injective_iff_map_eq_zero _).2
  intro y hy
  obtain ⟨z,rfl⟩ := A.epi r i j y
  rw [φ.proj] at hy
  obtain ⟨x,hx⟩ := (B.exactIn r p q i j a b _).1 hy
  obtain ⟨u,rfl⟩ := h x
  apply (A.exactIn r p q i j a b z).2
  exact ⟨u,φ.injZ hi ((φ.diff r p q i j a b u).trans hx)⟩

lemma prev_surj (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1)
    (h : Function.Surjective (φ.f r p q)) (hs : Function.Surjective (φ.f (r+1) i j)) :
    Function.Surjective (φ.g r i j) := by
  intro y
  obtain ⟨z,hz⟩ := hs (B.proj r i j y)
  obtain ⟨t,rfl⟩ := A.epi r i j z
  rw [φ.proj] at hz
  obtain ⟨x,hx⟩ := (B.exactIn r p q i j a b (y - φ.g r i j t)).1
    (by rw [map_sub,hz,sub_self])
  obtain ⟨u,rfl⟩ := h x
  exact ⟨A.diff r p q i j a b u + t,by rw [map_add,φ.diff,hx,sub_add_cancel]⟩

lemma prev_inj (a : i = p+(r : ℤ)+2) (b : j = q-(r : ℤ)-1)
    (h : Function.Injective (φ.f r p q)) (hz : Function.Surjective (φ.g r p q))
    (hi : Function.Injective (φ.f (r+1) i j)) :
    Function.Injective (φ.g r i j) := by
  apply (injective_iff_map_eq_zero _).2
  intro y hy
  have he : A.proj r i j y = 0 := hi (by rw [φ.proj,hy,map_zero,map_zero])
  obtain ⟨x,rfl⟩ := (A.exactIn r p q i j a b _).1 he
  rw [φ.diff] at hy
  obtain ⟨z,hz'⟩ := (B.exactOut r p q i j a b _).1 hy
  obtain ⟨u,rfl⟩ := hz z
  exact (A.exactOut r p q i j a b x).2 ⟨u,h ((φ.inc r p q _).trans hz')⟩

lemma of_cycles_surj (hq : q ≤ r) (h : Function.Surjective (φ.g r p q)) :
    Function.Surjective (φ.f r p q) := by
  intro x
  obtain ⟨y,rfl⟩ := inc_onto B hq x
  obtain ⟨z,rfl⟩ := h y
  exact ⟨_,φ.inc r p q z⟩

lemma of_cycles_inj (hq : q ≤ r) (h : Function.Injective (φ.g r p q)) :
    Function.Injective (φ.f r p q) := by
  intro x y e
  obtain ⟨z,rfl⟩ := inc_onto A hq x
  obtain ⟨w,rfl⟩ := inc_onto A hq y
  rw [φ.inc,φ.inc] at e
  rw [h (B.mono _ _ _ e)]

def LimitIso : Prop :=
  ∀ p q, ∃ m : ℕ, ∀ r ≥ m, Function.Bijective (φ.f r p q)

lemma forward {k : ℤ}
    (h : ∀ p < k, ∀ q, Function.Bijective (φ.f 0 p q)) (r : ℕ) :
    (∀ p < k, ∀ q, Function.Injective (φ.f r p q)) ∧
    (∀ p ≤ k - r - 2, ∀ q, Function.Surjective (φ.f r p q)) := by
  induction r with
  | zero => exact ⟨fun p hp q => (h p hp q).1,fun p hp q => (h p (by omega) q).2⟩
  | succ r ih =>
    constructor
    · intro p hp q
      exact φ.next_inj (p := p-r-2) (q := q+r+1) (by omega) (by omega)
        (ih.2 _ (by omega) _) (ih.1 _ hp _)
    · intro p hp q
      exact φ.next_surj (φ.lift_cycles rfl rfl
        (ih.2 p (by omega) q) (ih.1 _ (by omega) _))

lemma back_cycles (hlim : φ.LimitIso) {k : ℤ}
    (h : ∀ p < k, ∀ q, Function.Bijective (φ.f 0 p q))
    (hp : p ≤ k) (hq : q ≤ (r : ℤ)+1) : Function.Surjective (φ.g r p q) := by
  obtain ⟨m,hm⟩ := hlim p q
  suffices ∀ t : ℕ, r ≤ t → t ≤ m+r+1 → Function.Surjective (φ.g t p q) from
    this r le_rfl (by omega)
  intro t ht ht'
  induction ht' using Nat.decreasingInduction with
  | self =>
    exact φ.prev_surj (p := p-((m+r+1 : ℕ) : ℤ)-2) (q := q+((m+r+1 : ℕ) : ℤ)+1)
      (by omega) (by omega) ((φ.forward h _).2 _ (by omega) _) (hm _ (by omega)).2
  | of_succ t _ ih =>
    exact φ.prev_surj (p := p-t-2) (q := q+t+1) (by omega) (by omega)
      ((φ.forward h _).2 _ (by omega) _) (φ.of_cycles_surj (by omega) (ih (by omega)))

lemma back_row (hlim : φ.LimitIso) {k : ℤ}
    (h : ∀ p < k, ∀ q, Function.Bijective (φ.f 0 p q)) :
    Function.Bijective (φ.f 0 k 0) := by
  obtain ⟨m,hm⟩ := hlim k 0
  suffices ∀ r ≤ m, Function.Bijective (φ.f r k 0) from this _ (Nat.zero_le _)
  intro r hr
  induction hr using Nat.decreasingInduction with
  | self => exact hm m le_rfl
  | of_succ r _ ih =>
    refine ⟨φ.of_cycles_inj (by omega) ?_,φ.of_cycles_surj (by omega)
      (φ.back_cycles hlim h le_rfl (by omega))⟩
    apply φ.prev_inj (p := k-r-2) (q := (r : ℤ)+1) (by omega) (by omega) _ _ ih.1
    · exact (φ.forward h r).1 _ (by omega) _
    · exact φ.back_cycles hlim h (by omega) le_rfl

/-- The column comparison at page two is the tensor product argument.
It includes the left column at p = 0. -/
theorem bottom (hlim : φ.LimitIso)
    (left : ∀ q, Function.Bijective (φ.f 0 0 q))
    (tensor : ∀ p, 0 < p → Function.Bijective (φ.f 0 p 0) →
      ∀ q, Function.Bijective (φ.f 0 p q)) (k : ℕ) :
    Function.Bijective (φ.f 0 k 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply φ.back_row hlim
    intro p hp q
    rcases lt_trichotomy p 0 with h|h|h
    · have ha := A.outside 0 p q (.inl h)
      have hb := B.outside 0 p q (.inl h)
      exact ⟨fun _ _ _ => ha.elim _ _,fun _ => ⟨0,hb.elim _ _⟩⟩
    · subst p; exact left q
    · apply tensor p h _ q
      have aux := ih p.toNat (by omega)
      rwa [Int.toNat_of_nonneg h.le] at aux
end Map
end Comparison
namespace Borel
open Comparison
abbrev K₂ := ZMod 2
variable {I : Type} [DecidableEq I]

/-- Total multiplicities and the subset still in the fiber. -/
abbrev V (I : Type) := (Multiset I × Finset I) →₀ K₂

def v (m : Multiset I) (s : Finset I) : V I := Finsupp.single (m,s) 1

def lift (f : Multiset I → Finset I → V I) : V I →ₗ[K₂] V I :=
  Finsupp.linearCombination K₂ (fun a => f a.1 a.2)

omit [DecidableEq I] in
@[simp] lemma lift_v (f : Multiset I → Finset I → V I) (m s) :
    lift f (v m s) = f m s := by
  simp [lift,v,Finsupp.linearCombination_single]

omit [DecidableEq I] in
lemma cancel (x : V I) : x + x = 0 := by
  rw [← one_smul K₂ x,← add_smul,show (1 : K₂)+1 = 0 by decide,zero_smul]

variable (w : I → ℕ) (r : ℕ)

def active (s : Finset I) := s.filter (fun i => w i = r+1)

def D : V I →ₗ[K₂] V I :=
  lift fun m s => ∑ i ∈ active w r s, v m (s.erase i)

lemma D_v (m : Multiset I) (s : Finset I) :
    D w r (v m s) = ∑ i ∈ active w r s, v m (s.erase i) := lift_v _ _ _

lemma active_erase (s : Finset I) (a : I) :
    active w r (s.erase a) = (active w r s).erase a := by
  ext i
  simp [active,and_assoc]

lemma DD_v (m : Multiset I) (s : Finset I) : D w r (D w r (v m s)) = 0 := by
  simp only [D_v,map_sum,active_erase]
  rw [Finset.sum_sigma']
  apply Finset.sum_involution (fun a _ => ⟨a.2,a.1⟩)
  · intro a _
    simp only [Finset.erase_right_comm (a := a.2) (b := a.1),cancel]
  · rintro ⟨a,b⟩ h _ e
    have hb : b ≠ a := (Finset.mem_erase.mp (Finset.mem_sigma.mp h).2).1
    exact hb (congrArg Sigma.fst e)
  · intro a _; rfl
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase] at h ⊢
    exact ⟨h.2.2,h.2.1.symm,h.1⟩

def put (a : I) : V I →ₗ[K₂] V I :=
  lift fun m s => if a ∈ s then 0 else v m (insert a s)

lemma contract (m : Multiset I) (s : Finset I) {a : I} (ha : w a = r+1) :
    D w r (put a (v m s)) + put a (D w r (v m s)) = v m s := by
  by_cases h : a ∈ s
  · rw [put,lift_v,ite_eq_left h,map_zero,zero_add,D_v,map_sum]
    rw [Finset.sum_eq_single_of_mem a (show a ∈ active w r s from Finset.mem_filter.mpr ⟨h,ha⟩)]
    · simp [Finset.insert_erase h]
    · intro b _ hb
      simp [h,hb.symm]
  · have hi : active w r (insert a s) = insert a (active w r s) := by
      ext i
      by_cases e : i = a <;> simp [active,e,ha]
    rw [put,lift_v,ite_eq_right h,D_v,hi,Finset.sum_insert (by simp [active,h]),
      Finset.erase_insert h,D_v,map_sum,add_assoc]
    suffices ∑ i ∈ active w r s, v m ((insert a s).erase i) =
        ∑ i ∈ active w r s, put a (v m (s.erase i)) by
      rw [this]; unfold put; rw [cancel,add_zero]
    apply Finset.sum_congr rfl
    intro i hi'
    have e : a ≠ i := fun he => h (he.symm ▸ (Finset.mem_filter.mp hi').1)
    simp [put,h,Finset.erase_insert_of_ne e]

def hit (m : Multiset I) := active w r m.toFinset

lemma mem_hit (m : Multiset I) (a : I) :
    a ∈ hit w r m ↔ a ∈ m ∧ w a = r+1 := by simp [hit,active]

def H : V I →ₗ[K₂] V I :=
  lift fun m s => if h : (hit w r m).Nonempty then put h.choose (v m s) else 0

def P : V I →ₗ[K₂] V I :=
  lift fun m s => if (hit w r m).Nonempty then 0 else v m s

lemma H_hit (m : Multiset I) (h : (hit w r m).Nonempty) (s : Finset I) :
    H w r (v m s) = put h.choose (v m s) := by
  rw [H,lift_v,dite_eq_left h]

lemma no_active {m : Multiset I} {s : Finset I}
    (hs : s ⊆ m.toFinset) (h : ¬ (hit w r m).Nonempty) : active w r s = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨e,f⟩ := Finset.mem_filter.mp ha
  exact h ⟨a,Finset.mem_filter.mpr ⟨hs e,f⟩⟩

lemma homotopy_v {m : Multiset I} {s : Finset I} (hs : s ⊆ m.toFinset) :
    D w r (H w r (v m s)) + H w r (D w r (v m s)) + P w r (v m s) = v m s := by
  by_cases h : (hit w r m).Nonempty
  · have ha := ((mem_hit w r _ _).mp h.choose_spec).2
    rw [P,lift_v,ite_eq_left h,add_zero,H_hit w r m h]
    refine Eq.trans ?_ (contract w r m s ha)
    simp only [D_v,map_sum,H_hit w r m h]
  · rw [P,lift_v,ite_eq_right h,H,lift_v,dite_eq_right h,map_zero,
      D_v,no_active w r hs h,Finset.sum_empty,map_zero,zero_add,zero_add]

lemma PD_v {m : Multiset I} {s : Finset I} (hs : s ⊆ m.toFinset) :
    P w r (D w r (v m s)) = 0 := by
  rw [D_v,map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨e,f⟩ := Finset.mem_filter.mp ha
  have h : (hit w r m).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨hs e,f⟩⟩
  simp [P,h]

/-- w is the fiber degree. The generator on the base has degree w+1. -/
def mass (m : Multiset I) := (m.map (fun a => w a + 1)).sum

structure At (p q : ℤ) (m : Multiset I) (s : Finset I) : Prop where
  subset : s ⊆ m.toFinset
  bound : ∀ a ∈ m, r+1 ≤ w a
  horizontal : p + (↑(∑ a ∈ s, (w a + 1)) : ℤ) = mass w m
  vertical : q = ↑(∑ a ∈ s, w a)

def E (p q : ℤ) : Submodule K₂ (V I) :=
  Finsupp.supported K₂ K₂ {u | At w r p q u.1 u.2}

variable {w r} {p q i j : ℤ} {m : Multiset I} {s : Finset I}

lemma At.mem (h : At w r p q m s) : v m s ∈ E w r p q := by
  rw [E,Finsupp.supported_eq_span_single]
  exact Submodule.subset_span ⟨(m,s),h,rfl⟩

lemma induction {C : V I → Prop} {x : V I} (hx : x ∈ E w r p q)
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b))
    (smul : ∀ (t : K₂) a, C a → C (t • a))
    (gen : ∀ m s, At w r p q m s → C (v m s)) : C x := by
  rw [E,Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨m,s⟩,h,rfl⟩ := h
    exact gen m s h
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | smul t a _ ha => exact smul t a ha

lemma At.erase (h : At w r p q m s) (a : I) (ha : a ∈ active w r s)
    (hi : i = p+(r : ℤ)+2) (hj : j = q-(r : ℤ)-1) :
    At w r i j m (s.erase a) := by
  obtain ⟨e,f⟩ := Finset.mem_filter.mp ha
  have h₁ := s.sum_erase_add (fun a => w a + 1) e
  have h₂ := s.sum_erase_add w e
  have := h.horizontal
  have := h.vertical
  exact ⟨(Finset.erase_subset _ _).trans h.subset,h.bound,by omega,by omega⟩

lemma At.insert (h : At w r i j m s) (a : I) (ha : a ∈ hit w r m) (he : a ∉ s)
    (hi : i = p+(r : ℤ)+2) (hj : j = q-(r : ℤ)-1) :
    At w r p q m (insert a s) := by
  obtain ⟨e,f⟩ := (mem_hit w r m a).mp ha
  refine ⟨Finset.insert_subset (Multiset.mem_toFinset.mpr e) h.subset,h.bound,?_,?_⟩
  · rw [Finset.sum_insert he]
    have := h.horizontal
    omega
  · rw [Finset.sum_insert he]
    have := h.vertical
    omega

lemma At.advance (h : At w r p q m s) (he : ¬ (hit w r m).Nonempty) :
    At w (r+1) p q m s := by
  refine ⟨h.subset,fun a ha => ?_,h.horizontal,h.vertical⟩
  have := h.bound a ha
  have ne : w a ≠ r+1 := fun e => he ⟨a,(mem_hit w r m a).mpr ⟨ha,e⟩⟩
  omega

lemma At.back (h : At w (r+1) p q m s) :
    At w r p q m s ∧ ¬ (hit w r m).Nonempty := by
  refine ⟨⟨h.subset,fun a ha => le_trans (by omega) (h.bound a ha),h.horizontal,h.vertical⟩,?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨e,f⟩ := (mem_hit w r m a).mp ha
  have := h.bound a e
  omega

lemma At.remaining (h : At w r p q m s) :
    ∃ t : Multiset I, m = s.val + t ∧ p = ↑(mass w t) := by
  have le : s.val ≤ m := (Finset.val_le_iff.mpr h.subset).trans
    (by rw [Multiset.toFinset_val]; exact Multiset.dedup_le _)
  refine ⟨m-s.val,(add_tsub_cancel_of_le le).symm,?_⟩
  have hm : mass w m = (∑ a ∈ s, (w a+1)) + mass w (m-s.val) := by
    conv => lhs; rw [← add_tsub_cancel_of_le le]
    unfold mass
    rw [Multiset.map_add,Multiset.sum_add]
    rfl
  have := h.horizontal
  omega

lemma At.nonneg (h : At w r p q m s) : 0 ≤ p ∧ 0 ≤ q := by
  obtain ⟨_,_,e⟩ := h.remaining
  have := h.vertical
  omega

lemma At.late (h : At w r p q m s) (hp : p ≤ r) (hq : q ≤ r) :
    m = 0 ∧ s = ∅ ∧ p = 0 ∧ q = 0 := by
  have hs : s = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    have hb := h.bound a (Multiset.mem_toFinset.mp (h.subset ha))
    have hc : w a ≤ ∑ i ∈ s, w i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
    have := h.vertical
    omega
  subst s
  have ep : p = mass w m := by simpa using h.horizontal
  have em : m = 0 := by
    by_contra he
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero he
    have hb := h.bound a ha
    have hc : w a + 1 ≤ mass w m :=
      Multiset.le_sum_of_mem (show w a + 1 ∈ m.map (fun i => w i + 1) from Multiset.mem_map.mpr ⟨a,ha,rfl⟩)
    omega
  subst m
  exact ⟨rfl,rfl,by simpa [mass] using ep,by simpa using h.vertical⟩

lemma vanish (h : ∀ m s, ¬ At w r p q m s) : Subsingleton (E w r p q) := by
  have aux (x : E w r p q) : x.val = 0 := by
    refine induction (C := fun y => y = 0) x.property rfl ?_ ?_ (fun m s ha => (h m s ha).elim)
    · intros; simp_all
    · intros; simp_all
  exact ⟨fun x y => Subtype.ext ((aux x).trans (aux y).symm)⟩

lemma D_mem (hi : i = p+(r : ℤ)+2) (hj : j = q-(r : ℤ)-1)
    {x : V I} (hx : x ∈ E w r p q) : D w r x ∈ E w r i j := by
  refine induction (C := fun x => D w r x ∈ E w r i j) hx (by simp) ?_ ?_ ?_
  · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro t a ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha
  · intro m s h
    rw [D_v]
    exact Submodule.sum_mem _ (fun a ha => (h.erase a ha hi hj).mem)

lemma H_mem (hi : i = p+(r : ℤ)+2) (hj : j = q-(r : ℤ)-1)
    {x : V I} (hx : x ∈ E w r i j) : H w r x ∈ E w r p q := by
  refine induction (C := fun x => H w r x ∈ E w r p q) hx (by simp) ?_ ?_ ?_
  · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro t a ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha
  · intro m s h
    rw [H,lift_v]
    split
    next he =>
      rw [put,lift_v]
      split
      · exact Submodule.zero_mem _
      next hn => exact (h.insert _ he.choose_spec hn hi hj).mem
    · exact Submodule.zero_mem _

lemma P_mem {x : V I} (hx : x ∈ E w r p q) : P w r x ∈ E w (r+1) p q := by
  refine induction (C := fun x => P w r x ∈ E w (r+1) p q) hx (by simp) ?_ ?_ ?_
  · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro t a ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha
  · intro m s h
    rw [P,lift_v]
    split
    · exact Submodule.zero_mem _
    next he => exact (h.advance he).mem

lemma descend {x : V I} (hx : x ∈ E w (r+1) p q) :
    x ∈ E w r p q ∧ D w r x = 0 ∧ P w r x = x := by
  refine induction (C := fun x => x ∈ E w r p q ∧ D w r x = 0 ∧ P w r x = x)
    hx (by simp) ?_ ?_ ?_
  · rintro a b ⟨ha,h₁,h₂⟩ ⟨hb,h₃,h₄⟩
    exact ⟨Submodule.add_mem _ ha hb,by simp [h₁,h₃],by simp [h₂,h₄]⟩
  · rintro t a ⟨ha,h₁,h₂⟩
    exact ⟨Submodule.smul_mem _ _ ha,by simp [h₁],by simp [h₂]⟩
  · intro m s h
    exact ⟨h.back.1.mem,by rw [D_v,no_active w r h.subset h.back.2,Finset.sum_empty],
      by simp [P,h.back.2]⟩

lemma boundaries {x : V I} (hx : x ∈ E w r p q) :
    D w r (D w r x) = 0 ∧ P w r (D w r x) = 0 := by
  refine induction (C := fun x => D w r (D w r x) = 0 ∧ P w r (D w r x) = 0)
    hx (by simp) ?_ ?_ (fun _ _ h => ⟨DD_v _ _ _ _,PD_v _ _ h.subset⟩)
  · rintro a b ⟨ha,h₁⟩ ⟨hb,h₂⟩; simp [ha,h₁,hb,h₂]
  · rintro t a ⟨ha,h₁⟩; simp [ha,h₁]

lemma homotopy {x : V I} (hx : x ∈ E w r p q) :
    D w r (H w r x) + H w r (D w r x) + P w r x = x := by
  refine induction (C := fun x => D w r (H w r x) + H w r (D w r x) + P w r x = x)
    hx (by simp) ?_ ?_ (fun _ _ h => homotopy_v _ _ h.subset)
  · intro a b ha hb
    simp only [map_add]
    exact (by abel : _ = (D w r (H w r a) + H w r (D w r a) + P w r a) +
        (D w r (H w r b) + H w r (D w r b) + P w r b)).trans (congrArg₂ (· + ·) ha hb)
  · intro t a ha
    simp only [map_smul,← smul_add,ha]

def cycles (w : I → ℕ) (r : ℕ) (p q : ℤ) := E w r p q ⊓ LinearMap.ker (D w r)

def includeCycles (w : I → ℕ) (r : ℕ) (p q : ℤ) : cycles w r p q →+ E w r p q where
  toFun x := ⟨x.val,x.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def advance (w : I → ℕ) (r : ℕ) (p q : ℤ) : cycles w r p q →+ E w (r+1) p q where
  toFun x := ⟨P w r x.val,P_mem x.property.1⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def diff (w : I → ℕ) (r : ℕ) (p q i j : ℤ) (hi : i = p+(r : ℤ)+2) (hj : j = q-(r : ℤ)-1) :
    E w r p q →+ cycles w r i j where
  toFun x := ⟨D w r x.val,D_mem hi hj x.property,(boundaries x.property).1⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def pages (w : I → ℕ) : Pages where
  E := fun r p q => E w r p q
  Z := fun r p q => cycles w r p q
  inc := includeCycles w
  proj := advance w
  diff := diff w
  mono := fun r p q _ _ h => Subtype.ext (congrArg (fun t : E w r p q => t.val) h)
  epi := by
    intro r p q x
    obtain ⟨h,hz,he⟩ := descend x.property
    exact ⟨⟨x.val,h,hz⟩,Subtype.ext he⟩
  exactIn := by
    intro r p q i j hi hj z
    constructor
    · intro he
      have hz : D w r z.val = 0 := z.property.2
      have hP : P w r z.val = 0 := congrArg Subtype.val he
      refine ⟨⟨H w r z.val,H_mem hi hj z.property.1⟩,Subtype.ext ?_⟩
      have h := homotopy (show z.val ∈ E w r i j from z.property.1)
      rw [hz,hP,map_zero,add_zero,add_zero] at h
      exact h
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (boundaries x.property).2
  exactOut := by
    intro r p q i j hi hj x
    constructor
    · intro he
      exact ⟨⟨x.val,x.property,show D w r x.val = 0 from congrArg Subtype.val he⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact Subtype.ext (show D w r z.val = 0 from z.property.2)
  outside := by
    intro r p q hn
    apply vanish
    intro m s h
    have := h.nonneg
    omega

theorem acyclic (w : I → ℕ) (p q : ℤ) (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ b : ℕ, ∀ r ≥ b, Subsingleton ((pages w).E r p q) := by
  refine ⟨p.toNat + q.toNat, fun r hr => vanish (w := w) (p := p) (q := q) (r := r) ?_⟩
  intro m s hm
  have := hm.late (by omega) (by omega)
  omega

lemma at_origin (h : At w r 0 0 m s) : m = 0 ∧ s = ∅ :=
  ⟨(h.late (by omega) (by omega)).1,(h.late (by omega) (by omega)).2.1⟩

lemma unit_at (w : I → ℕ) (r : ℕ) : At w r 0 0 0 ∅ := by
  constructor <;> simp [mass]

attribute [local instance] Comparison.Pages.addE Comparison.Pages.addZ

/-- Evaluate formal products in a target sequence. Only the differential
on monomials and the passage of the surviving monomials need to be checked.
The evaluations are extended by zero outside their bidegrees. -/

structure Evaluation (w : I → ℕ) (B : Pages) where
  f : ∀ r p q, V I →+ B.E r p q
  differential : ∀ r p q i j a b m s, At w r p q m s →
    f r i j (D w r (v m s)) =
    B.inc r i j (B.diff r p q i j a b (f r p q (v m s)))
  survivor : ∀ r p q m s, At w (r+1) p q m s →
    ∃ z : B.Z r p q, B.inc r p q z = f r p q (v m s) ∧
      B.proj r p q z = f (r+1) p q (v m s)

namespace Evaluation
variable {B : Pages} (e : Evaluation w B)

lemma induction_add {C : V I → Prop} {x : V I} (hx : x ∈ E w r p q)
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b))
    (gen : ∀ m s, At w r p q m s → C (v m s)) : C x := by
  refine Borel.induction hx zero add ?_ gen
  intro t a h
  rcases (show ∀ t : K₂, t = 0 ∨ t = 1 by decide) t with ht|ht
  · rw [ht,zero_smul]; exact zero
  · rw [ht,one_smul]; exact h

lemma commute (hi : i = p+(r : ℤ)+2) (hj : j = q-(r : ℤ)-1)
    {x : V I} (hx : x ∈ E w r p q) :
    e.f r i j (D w r x) = B.inc r i j (B.diff r p q i j hi hj (e.f r p q x)) := by
  refine induction_add (C := fun x => e.f r i j (D w r x) =
    B.inc r i j (B.diff r p q i j hi hj (e.f r p q x))) hx (by simp) ?_
    (e.differential r p q i j hi hj)
  intro u v hu hv
  simp only [map_add,hu,hv]

lemma project {x : V I} (hx : x ∈ E w (r+1) p q) :
    ∃ z : B.Z r p q, B.inc r p q z = e.f r p q x ∧
      B.proj r p q z = e.f (r+1) p q x := by
  refine induction_add (C := fun x => ∃ z : B.Z r p q, B.inc r p q z = e.f r p q x ∧
    B.proj r p q z = e.f (r+1) p q x) hx ⟨0,by simp,by simp⟩ ?_ (e.survivor r p q)
  rintro u v ⟨z,hz,h⟩ ⟨y,hy,h'⟩
  exact ⟨z+y,by rw [map_add,hz,hy,map_add],by rw [map_add,h,h',map_add]⟩

lemma image (z : cycles w r p q) : ∃ t, B.inc r p q t = e.f r p q z.val := by
  apply (B.exactOut r p q (p+(r : ℤ)+2) (q-(r : ℤ)-1) rfl rfl _).mp
  apply B.mono r _ _
  have h : D w r z.val = 0 := z.property.2
  rw [← e.commute rfl rfl (show z.val ∈ E w r p q from z.property.1),h,map_zero,map_zero]

def onCycles (r : ℕ) (p q : ℤ) : cycles w r p q →+ B.Z r p q where
  toFun z := (e.image z).choose
  map_zero' := by
    apply B.mono r p q
    rw [(e.image _).choose_spec,map_zero]
    exact map_zero _
  map_add' x y := by
    apply B.mono r p q
    rw [(e.image _).choose_spec,map_add,(e.image _).choose_spec,(e.image _).choose_spec]
    exact map_add _ _ _

lemma inc_onCycles (z : cycles w r p q) :
    B.inc r p q (e.onCycles r p q z) = e.f r p q z.val := (e.image z).choose_spec

lemma proj_onCycles (z : cycles w r p q) :
    B.proj r p q (e.onCycles r p q z) = e.f (r+1) p q (P w r z.val) := by
  have hz : z.val ∈ E w r p q := z.property.1
  have h := homotopy hz
  rw [show D w r z.val = 0 from z.property.2,map_zero,add_zero] at h
  obtain ⟨y,hy,ey⟩ := e.project (P_mem hz)
  let a := p - r - 2
  let b := q + r + 1
  have ha : p = a + (r : ℤ)+2 := by unfold a; omega
  have hb : q = b - (r : ℤ)-1 := by unfold b; omega
  let t := B.diff r a b p q ha hb (e.f r a b (H w r z.val))
  have ht : B.proj r p q t = 0 := (B.exactIn r a b p q ha hb t).mpr ⟨_,rfl⟩
  have eq : e.onCycles r p q z = t + y := by
    apply B.mono r p q
    rw [inc_onCycles,map_add,hy]
    unfold t
    rw [← e.commute ha hb (H_mem ha hb hz),← map_add,h]
  rw [eq,map_add,ht,zero_add,ey]

def comparison : Comparison.Map (pages w) B where
  f := fun r p q => (e.f r p q).comp (E w r p q).subtype.toAddMonoidHom
  g := e.onCycles
  inc := fun _ _ _ z => (e.inc_onCycles z).symm
  proj := fun _ _ _ z => (e.proj_onCycles z).symm
  diff := by
    intro r p q i j hi hj x
    apply B.mono r i j
    exact (e.inc_onCycles (diff w r p q i j hi hj x)).trans
      (e.commute hi hj (show x.val ∈ E w r p q from x.property))

lemma origin (h : Function.Bijective (e.comparison.f 0 0 0)) (r : ℕ) :
    Function.Bijective (e.comparison.f r 0 0) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    constructor
    · apply e.comparison.next_inj (p := -(r : ℤ)-2) (q := (r : ℤ)+1)
        (by omega) (by omega) _ ih.1
      intro y
      exact ⟨0,(B.outside _ _ _ (.inl (by omega))).elim _ _⟩
    · apply e.comparison.next_surj
      apply e.comparison.lift_cycles rfl rfl ih.2
      intro x y _
      exact ((pages w).outside _ _ _ (.inr (by omega))).elim _ _

def Converges (B : Pages) : Prop :=
  ∀ p q : ℤ, p ≠ 0 ∨ q ≠ 0 → ∃ b : ℕ, ∀ r ≥ b, Subsingleton (B.E r p q)

lemma limitIso (h : Function.Bijective (e.comparison.f 0 0 0)) (hc : Converges B) :
    e.comparison.LimitIso := by
  intro p q
  by_cases hz : p ≠ 0 ∨ q ≠ 0
  · obtain ⟨a,ha⟩ := acyclic w p q hz
    obtain ⟨b,hb⟩ := hc p q hz
    exact ⟨max a b,fun r hr => ⟨fun _ _ _ => (ha r (by omega)).elim _ _,
      fun _ => ⟨0,(hb r (by omega)).elim _ _⟩⟩⟩
  push Not at hz
  obtain ⟨rfl,rfl⟩ := hz
  exact ⟨0,fun r _ => e.origin h r⟩

theorem bottom (hc : Converges B)
    (left : ∀ q, Function.Bijective (e.comparison.f 0 0 q))
    (tensor : ∀ p, 0 < p → Function.Bijective (e.comparison.f 0 p 0) →
      ∀ q, Function.Bijective (e.comparison.f 0 p q)) (k : ℕ) :
    Function.Bijective (e.comparison.f 0 k 0) :=
  e.comparison.bottom (e.limitIso (left 0) hc) left tensor k

end Evaluation

/-- Indices on the two axes of E₂, including units. -/
abbrev Base (w : I → ℕ) (p : ℤ) :=
  {m : Multiset I // (∀ a ∈ m, 1 ≤ w a) ∧ p = ↑(mass w m)}
abbrev Fiber (w : I → ℕ) (q : ℤ) :=
  {s : Finset I // (∀ a ∈ s, 1 ≤ w a) ∧ q = ↑(∑ a ∈ s, w a)}

lemma join_at (s : Fiber w q) (m : Base w p) : At w 0 p q (s.val.val + m.val) s.val := by
  refine ⟨?_,?_,?_,s.property.2⟩
  · intro a ha
    exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl ha))
  · intro a ha
    exact (Multiset.mem_add.mp ha).elim (s.property.1 a) (m.property.1 a)
  · have hp := m.property.2
    unfold mass
    rw [Multiset.map_add,Multiset.sum_add,Nat.cast_add,add_comm]
    exact congrArg (fun t : ℤ => (↑(∑ a ∈ s.val, (w a + 1)) : ℤ) + t) hp

def coordinates (w : I → ℕ) (p q : ℤ) :
    (Fiber w q × Base w p) ≃ {u : Multiset I × Finset I // At w 0 p q u.1 u.2} := by
  let f := fun a : Fiber w q × Base w p =>
    (⟨(a.1.val.val + a.2.val,a.1.val),join_at a.1 a.2⟩ :
      {u : Multiset I × Finset I // At w 0 p q u.1 u.2})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨s,m⟩ ⟨t,l⟩ h
    have e : (s.val.val + m.val,s.val) = (t.val.val + l.val,t.val) := congrArg Subtype.val h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    rw [h₂] at h₁
    exact Prod.ext (Subtype.ext h₂) (Subtype.ext (add_left_cancel h₁))
  · rintro ⟨⟨m,s⟩,h⟩
    have ha : At w 0 p q m s := h
    obtain ⟨t,rfl,ht⟩ := ha.remaining
    exact ⟨(⟨s,fun a e => ha.bound a (Multiset.mem_add.mpr (.inl e)),ha.vertical⟩,
      ⟨t,fun a e => ha.bound a (Multiset.mem_add.mpr (.inr e)),ht⟩),Subtype.ext rfl⟩

def assemble (w : I → ℕ) (p q : ℤ) :
    (Fiber w q × Base w p →₀ K₂) ≃ₗ[K₂] E w 0 p q :=
  (Finsupp.domLCongr (coordinates w p q)).trans
    (Finsupp.supportedEquivFinsupp _).symm

lemma assemble_one (s : Fiber w q) (m : Base w p) :
    (assemble w p q (Finsupp.single (s,m) 1)).val = v (s.val.val + m.val) s.val := by
  rw [assemble,LinearEquiv.trans_apply,Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

def emptyBase (w : I → ℕ) : Base w 0 := ⟨0,by simp [mass]⟩
def emptyFiber (w : I → ℕ) : Fiber w 0 := ⟨∅,by simp⟩

lemma base_zero (m : Base w 0) : m = emptyBase w := by
  have h := at_origin (join_at (emptyFiber w) m)
  apply Subtype.ext
  simpa [emptyFiber,emptyBase] using h.1

lemma fiber_zero (s : Fiber w 0) : s = emptyFiber w :=
  Subtype.ext (at_origin (join_at s (emptyBase w))).2

def baseEquiv (w : I → ℕ) (p : ℤ) : (Base w p →₀ K₂) ≃ₗ[K₂] E w 0 p 0 :=
  (Finsupp.domLCongr (show Base w p ≃ Fiber w 0 × Base w p from
    ⟨fun m => (emptyFiber w,m),Prod.snd,fun _ => rfl,
      fun x => Prod.ext (fiber_zero x.1).symm rfl⟩)).trans (assemble w p 0)

def fiberEquiv (w : I → ℕ) (q : ℤ) : (Fiber w q →₀ K₂) ≃ₗ[K₂] E w 0 0 q :=
  (Finsupp.domLCongr (show Fiber w q ≃ Fiber w q × Base w 0 from
    ⟨fun s => (s,emptyBase w),Prod.fst,fun _ => rfl,
      fun x => Prod.ext rfl (base_zero x.2).symm⟩)).trans (assemble w 0 q)

lemma base_one (m : Base w p) :
    (baseEquiv w p (Finsupp.single m 1)).val = v m.val ∅ := by
  rw [baseEquiv,LinearEquiv.trans_apply,Finsupp.domLCongr_single]
  exact (assemble_one (emptyFiber w) m).trans (by simp [emptyFiber])

lemma fiber_one (s : Fiber w q) :
    (fiberEquiv w q (Finsupp.single s 1)).val = v s.val.val s.val := by
  rw [fiberEquiv,LinearEquiv.trans_apply,Finsupp.domLCongr_single]
  exact (assemble_one s (emptyBase w)).trans (by simp [emptyBase])

lemma singles_ext {J T : Type} [AddCommGroup T] {a b : (J →₀ K₂) →+ T}
    (h : ∀ j, a (Finsupp.single j 1) = b (Finsupp.single j 1)) : a = b := by
  apply AddMonoidHom.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single i t =>
    rcases (show ∀ t : K₂, t = 0 ∨ t = 1 by decide) t with ht|ht
    · simp [ht]
    · rw [ht,h]

namespace Evaluation
variable {B : Pages} (e : Evaluation w B)

def row (p : ℤ) : (Base w p →₀ K₂) →+ B.E 0 p 0 :=
  (e.comparison.f 0 p 0).comp (baseEquiv w p).toAddEquiv.toAddMonoidHom

def column (q : ℤ) : (Fiber w q →₀ K₂) →+ B.E 0 0 q :=
  (e.comparison.f 0 0 q).comp (fiberEquiv w q).toAddEquiv.toAddMonoidHom

lemma row_one (m : Base w p) : e.row p (Finsupp.single m 1) = e.f 0 p 0 (v m.val ∅) :=
  congrArg (e.f 0 p 0) (base_one m)

lemma column_one (s : Fiber w q) :
    e.column q (Finsupp.single s 1) = e.f 0 0 q (v s.val.val s.val) :=
  congrArg (e.f 0 0 q) (fiber_one s)

def Splits (p q : ℤ) : Prop :=
  ∃ t : B.E 0 p q ≃+ (Fiber w q →₀ B.E 0 p 0),
    ∀ (s : Fiber w q) (m : Base w p),
    t (e.f 0 p q (v (s.val.val + m.val) s.val)) =
      Finsupp.single s (e.f 0 p 0 (v m.val ∅))

def Expected.polynomial : Prop := ∀ {I : Type} [DecidableEq I] {w : I → ℕ}
    {B : Pages} (e : Evaluation w B), Converges B → (∀ q, Function.Bijective (e.column q)) →
    (∀ p, 0 < p → ∀ q, e.Splits p q) → ∀ d : ℕ, Function.Bijective (e.row d)
end Evaluation
end Borel

namespace Prisms
open Borel
open scoped Classical
variable {B : Type} [TopologicalSpace B] {b : B} {p q i j : ℤ}
abbrev Page (b : B) (p q : ℤ) := (total b false).term 2 (p+q) p
abbrev Cycle (b : B) (p q : ℤ) := (total b false).Z (p+q) p (p+2)
def class₂ (p q : ℤ) (x : Co b) : Page b p q :=
  if h : x ∈ Cycle b p q then (total b false).cls 2 x h else 0
def rep₂ (x : Page b p q) : Co b := ((total b false).reps x).choose
def cup₂ (x : Page b p q) (y : Page b i j) : Page b (p+i) (q+j) :=
  class₂ _ _ (cup (rep₂ x) (rep₂ y))
def one₂ (b : B) : Page b 0 0 := class₂ 0 0 (one b)

structure Graded (b : B) where
  p : ℤ
  q : ℤ
  val : Page b p q
def mul₂ (x y : Graded b) : Graded b := ⟨_,_,cup₂ x.val y.val⟩
def unit₂ (b : B) : Graded b := ⟨0,0,one₂ b⟩
def pack (p q : ℤ) (x : Co b) : Graded b := ⟨p,q,class₂ p q x⟩
def Commutative₂ (b : B) : Prop := ∀ x y : Graded b, mul₂ x y = mul₂ y x

structure Laws (b : B) : Prop where
  formula : ∀ {p q i j : ℤ} {x y : Co b}, x ∈ Cycle b p q → y ∈ Cycle b i j →
    cup x y ∈ Cycle b (p+i) (q+j) ∧
    cup₂ (class₂ p q x) (class₂ i j y) = class₂ (p+i) (q+j) (cup x y)
  identity : one b ∈ Cycle b 0 0 ∧ one₂ b = class₂ 0 0 (one b)
  left : ∀ {p q i j : ℤ} (x y : Page b p q) (z : Page b i j),
    cup₂ (x+y) z = cup₂ x z + cup₂ y z
  right : ∀ {p q i j : ℤ} (x : Page b p q) (y z : Page b i j),
    cup₂ x (y+z) = cup₂ x y + cup₂ x z
  scalars : ∀ {p q i j : ℤ} (c : ZMod 2) (x : Page b p q) (y : Page b i j),
    cup₂ (c.val • x) y = c.val • cup₂ x y ∧ cup₂ x (c.val • y) = c.val • cup₂ x y
  assoc : ∀ x y z : Graded b, mul₂ (mul₂ x y) z = mul₂ x (mul₂ y z)
  units : ∀ x : Graded b, mul₂ (unit₂ b) x = x ∧ mul₂ x (unit₂ b) = x

def Expected.laws : Prop := ∀ {B : Type} [TopologicalSpace B] (b : B), Laws b
variable {I : Type} [DecidableEq I]
def letters (w : I → ℕ) (Y : I → Co b) : I ⊕ I → Graded b
  | .inl a => pack 0 (w a) (Y a)
  | .inr a => pack (↑(w a)+1) 0 (Prisms.D b (Y a))

def Formula (w : I → ℕ) (Y : I → Co b) (e : Evaluation w (total b false).pages) : Prop :=
  ∀ (p q : ℤ) (s : Fiber w q) (m : Base w p) (l : List (I ⊕ I)),
    (l : Multiset (I ⊕ I)) = s.val.val.map Sum.inl + m.val.map Sum.inr →
    (⟨p,q,e.f 0 p q (v (s.val.val + m.val) s.val)⟩ : Graded b) =
      (l.map (letters w Y)).foldr mul₂ (unit₂ b)

def Expected.evaluation : Prop := ∀ {B : Type} [TopologicalSpace B] {b : B}
    {I : Type} [DecidableEq I] (w : I → ℕ) (_ : ∀ a, 0 < w a) (Y : I → Co b),
    (∀ a, Y a ∈ pieces b false 0 (w a)) →
    (∀ a, Prisms.D b (Y a) ∈ pieces b false (↑(w a)+1) (↑(w a)+1)) →
    Commutative₂ b → ∃ e : Evaluation w (total b false).pages, Formula w Y e
end Prisms
end IndexGeometry.TOP05.UniversalSquareStep
