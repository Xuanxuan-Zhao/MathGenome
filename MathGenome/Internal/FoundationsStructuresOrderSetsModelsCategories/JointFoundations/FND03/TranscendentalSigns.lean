import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TranscendentalSigns
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AlgebraicValues
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

namespace JointFoundations.FND03.Valued
open Polynomial
universe u v w
noncomputable section

namespace SignTransfer

section Groups
variable {G H I : Type*} [AddCommGroup G]
  [AddCommGroup H] [LinearOrder H]
  [AddCommGroup I] [LinearOrder I]
  (f : G →+ H) (g : G →+ I) (x : H)

def Cut (y : I) (d : G) : Prop :=
  (x ≤ f d ↔ y ≤ g d) ∧ (f d ≤ x ↔ g d ≤ y)

/-- The condition holds as soon as the target matches finitely many cuts of x. -/
def Near (P : I → Prop) : Prop :=
  ∃ S : Finset G, ∀ y, (∀ d ∈ S, Cut f g x y d) → P y

variable {f g x} {P Q : I → Prop}

lemma Near.of_all (h : ∀ y, P y) : Near f g x P := ⟨∅, fun y _ => h y⟩

lemma Near.imp (h : Near f g x P) (k : ∀ y, P y → Q y) : Near f g x Q := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun y hy => k y (hs y hy)⟩

lemma Near.and (h : Near f g x P) (k : Near f g x Q) :
    Near f g x fun y => P y ∧ Q y := by
  classical
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  exact ⟨s ∪ t, fun y hy => ⟨hs y fun d hd => hy d (Finset.mem_union_left _ hd),
    ht y fun d hd => hy d (Finset.mem_union_right _ hd)⟩⟩

lemma near_all {α : Type*} (s : Finset α) (R : I → α → Prop)
    (h : ∀ a ∈ s, Near f g x fun y => R y a) :
    Near f g x fun y => ∀ a ∈ s, R y a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_all (by simp)
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

lemma near_cut (d : G) : Near f g x fun y => Cut f g x y d :=
  ⟨{d}, fun _ h => h d (Finset.mem_singleton_self d)⟩

variable [LinearOrder G] [IsOrderedAddMonoid I]

lemma Near.exists [Nontrivial I] (h : Near f g x P) (hf : StrictMono f)
    (hg : StrictMono g) (half : ∀ z : I, ∃ t, t + t = z) : ∃ y, P y := by
  classical
  obtain ⟨s, hs⟩ := h
  by_cases he : ∃ d, x = f d
  · obtain ⟨d,rfl⟩ := he
    exact ⟨g d, hs _ fun _ _ => ⟨hf.le_iff_le.trans hg.le_iff_le.symm,
      hf.le_iff_le.trans hg.le_iff_le.symm⟩⟩
  let l := s.filter fun d => f d < x
  let r := s.filter fun d => x < f d
  obtain ⟨y, hl, hr⟩ : ∃ y : I, (∀ d ∈ l, g d < y) ∧ ∀ d ∈ r, y < g d := by
    by_cases h₁ : l.Nonempty
    · obtain ⟨a, ha, ma⟩ := l.exists_max_image g h₁
      by_cases h₂ : r.Nonempty
      · obtain ⟨b, hb, mb⟩ := r.exists_min_image g h₂
        have hab := hg (hf.lt_iff_lt.mp (lt_trans (Finset.mem_filter.mp ha).2
          (Finset.mem_filter.mp hb).2))
        obtain ⟨t, ht⟩ := half (g b - g a)
        have ht' : 0 < t := by
          by_contra! hn
          exact (sub_pos.mpr hab).not_ge (ht ▸ add_nonpos hn hn)
        refine ⟨g a + t, fun d hd => (ma d hd).trans_lt (lt_add_of_pos_right _ ht'),
          fun d hd => lt_of_lt_of_le ?_ (mb d hd)⟩
        rw [add_comm, ← lt_sub_iff_add_lt, ← ht]
        exact lt_add_of_pos_right _ ht'
      · obtain ⟨y, hy⟩ := exists_gt (g a)
        exact ⟨y, fun d hd => (ma d hd).trans_lt hy, fun d hd => (h₂ ⟨d,hd⟩).elim⟩
    · by_cases h₂ : r.Nonempty
      · obtain ⟨b, hb, mb⟩ := r.exists_min_image g h₂
        obtain ⟨y, hy⟩ := exists_lt (g b)
        exact ⟨y, fun d hd => (h₁ ⟨d,hd⟩).elim, fun d hd => hy.trans_le (mb d hd)⟩
      exact ⟨0, fun d hd => (h₁ ⟨d,hd⟩).elim, fun d hd => (h₂ ⟨d,hd⟩).elim⟩
  refine ⟨y, hs _ fun d hd => ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ f d from fun e => he ⟨d,e⟩) with h'|h'
  · have hy := hr d (Finset.mem_filter.mpr ⟨hd,h'⟩)
    simp [Cut, h'.le, hy.le, h'.not_ge, hy.not_ge]
  · have hy := hl d (Finset.mem_filter.mpr ⟨hd,h'⟩)
    simp [Cut, h'.le, hy.le, h'.not_ge, hy.not_ge]


lemma affine [IsOrderedAddMonoid H] (hf : StrictMono f) (hg : StrictMono g)
    (div : ∀ d : G, ∀ n : ℕ, 0 < n → ∃ z, n • z = d)
    (a b : G) (n m : ℕ) :
    Near f g x fun y => (f a + n • x ≤ f b + m • x ↔ g a + n • y ≤ g b + m • y) := by
  rcases lt_trichotomy n m with h|rfl|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨d,hd⟩ := div (a-b) (k+1) (by omega)
    apply (near_cut d).imp
    intro y hy
    rw [Nat.add_assoc, add_smul _ (k+1) x, add_smul _ (k+1) y, add_comm (n • x) _, add_comm (n • y) _,
      ← add_assoc, ← add_assoc, add_le_add_iff_right, add_le_add_iff_right,
      ← sub_le_iff_le_add', ← sub_le_iff_le_add', ← map_sub, ← map_sub, ← hd,
      map_nsmul, map_nsmul, nsmul_le_nsmul_iff_right (Nat.succ_ne_zero _),
      nsmul_le_nsmul_iff_right (Nat.succ_ne_zero _)]
    exact hy.2
  · exact .of_all fun y => by simp [hf.le_iff_le, hg.le_iff_le]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨d,hd⟩ := div (b-a) (k+1) (by omega)
    apply (near_cut d).imp
    intro y hy
    rw [Nat.add_assoc, add_smul _ (k+1) x, add_smul _ (k+1) y, add_comm (m • x) _, add_comm (m • y) _,
      ← add_assoc, ← add_assoc, add_le_add_iff_right, add_le_add_iff_right,
      ← le_sub_iff_add_le', ← le_sub_iff_add_le', ← map_sub, ← map_sub, ← hd,
      map_nsmul, map_nsmul, nsmul_le_nsmul_iff_right (Nat.succ_ne_zero _),
      nsmul_le_nsmul_iff_right (Nat.succ_ne_zero _)]
    exact hy.1

end Groups

variable {A : Type u} {K : Type v} {B : Type w} [Field A] [Field K] [Field B]
  {V : ValuationSubring A} {W : ValuationSubring K} {U : ValuationSubring B}
  {i : A →+* K} {j : A →+* B}

def vm (h : IsValuedEmbedding V W i) : Gamma V →+ Gamma W where
  toFun := valueMap h
  map_zero' := (side_embeddings h).2.2.1
  map_add' := (side_embeddings h).2.2.2.2.1

lemma vm_strict (h : IsValuedEmbedding V W i) : StrictMono (vm h) :=
  fun a b hab => lt_of_not_ge fun e => hab.not_ge ((side_embeddings h).2.2.2.2.2.1 b a |>.mp e)

lemma vm_val (h : IsValuedEmbedding V W i) (a : A) (d : Gamma V)
    (hd : value V a = ↑d) : value W (i a) = ↑(vm h d) := by
  rw [← (side_embeddings h).2.2.2.2.2.2.1 a, hd]
  rfl

lemma finite_val (W : ValuationSubring K) {a : K} (ha : a ≠ 0) :
    ∃ d : Gamma W, value W a = ↑d :=
  ⟨_, value_unit W (Units.mk0 a ha)⟩


lemma unit_mem (U : ValuationSubring B) {u : B} (hu : value U u = 0) : u ∈ U := by
  apply U.mem_of_valuation_le_one
  rw [← map_one U.valuation, ← value_le_iff, hu]
  exact le_of_eq ((residue_ne_zero_iff U 1).mp (by rw [(residue_arithmetic U).2.1]; exact one_ne_zero))

lemma avoid (U : ValuationSubring B) {t u z : B} {y : Gamma U}
    (ht : value U t = ↑y) (hu : value U u = 0)
    (hne : residue U u ≠ residue U (z/t)) :
    value U (t*u - z) = min (↑y) (value U z) := by
  have ht0 : t ≠ 0 := fun e => WithTop.coe_ne_top (ht.symm.trans ((value_eq_top_iff U t).mpr e))
  by_cases hz : value U z = ↑y
  · have hzt : value U (z/t) = 0 := by
      rw [value_div, hz, ht, sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
        add_neg_cancel, WithTop.coe_zero]
    have hsub : value U (u - z/t) = 0 := by
      apply le_antisymm
      · exact le_of_not_gt fun h => hne ((residue_eq_iff U ⟨u, unit_mem U hu⟩
          ⟨z/t, unit_mem U hzt⟩).mpr h)
      · rw [sub_eq_add_neg]
        exact le_trans (by rw [hu, value_neg, hzt, min_self]) (value_add_ge U u (-(z/t)))
    rw [hz, min_self, show t*u - z = t*(u - z/t) by rw [mul_sub, mul_div_cancel₀ _ ht0],
      value_mul, ht, hsub, add_zero]
  · have hv : value U (t*u) = ↑y := by rw [value_mul, ht, hu, add_zero]
    rw [value_sub_eq_min U _ _ (by rw [hv]; exact Ne.symm hz), hv]

lemma realize [IsAlgClosed B] (U : ValuationSubring B) (j : A →+* B) (c : A)
    (S : Finset A) (y : Gamma U) :
    ∃ b : B, ∀ s ∈ S, value U (b - j s) = min (↑y) (value U (j (s-c))) := by
  classical
  have := residue_isAlgClosed U
  obtain ⟨t, rfl⟩ := finiteValue_surjective U y
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset
    (insert 0 (S.image fun s => residue U (j (s-c) / (t : B))))
  obtain ⟨u,rfl⟩ := residue_surj U r
  have hu := (residue_ne_zero_iff U u).mp (fun e => hr (Finset.mem_insert.mpr (.inl e)))
  refine ⟨j c + t*u, fun s hs => ?_⟩
  rw [show j c + t*u - j s = t*u - j (s-c) by rw [map_sub]; abel]
  apply avoid U (value_unit U t) hu
  exact fun e => hr (Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨s,hs,e.symm⟩)))

lemma nearest (W : ValuationSubring K) (a c s : K)
    (h : value W (a-s) ≤ value W (a-c)) :
    value W (a-s) = min (value W (a-c)) (value W (s-c)) := by
  by_cases e : value W (a-c) = value W (s-c)
  · apply le_antisymm (le_min h (e ▸ h))
    have := value_add_ge W (a-c) (-(s-c))
    rwa [value_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at this
  · simpa using value_sub_eq_min W (a-c) (s-c) e


variable (hi : IsValuedEmbedding V W i) (hj : IsValuedEmbedding V U j)
  (x : Gamma W) (a : K) (b : Gamma U → B)

/-- The two evaluations have the same affine value formula on a finite set of cut conditions. -/
def Form (p : A[X]) : Prop :=
  ∃ d : Gamma V, ∃ n : ℕ,
    value W (p.eval₂ i a) = ↑(vm hi d + n • x) ∧
    Near (vm hi) (vm hj) x fun y => value U (p.eval₂ j (b y)) = ↑(vm hj d + n • y)

variable {hi hj x a b}
lemma Form.mul {p q : A[X]} (hp : Form hi hj x a b p) (hq : Form hi hj x a b q) :
    Form hi hj x a b (p*q) := by
  obtain ⟨d,n,hd,hd'⟩ := hp
  obtain ⟨e,m,he,he'⟩ := hq
  refine ⟨d+e,n+m,?_,(hd'.and he').imp fun y hy => ?_⟩
  · rw [eval₂_mul, value_mul, hd, he, ← WithTop.coe_add, map_add, add_smul, add_add_add_comm]
  · rw [eval₂_mul, value_mul, hy.1, hy.2, ← WithTop.coe_add, map_add, add_smul, add_add_add_comm]

lemma constant_form {r : A} (hr : r ≠ 0) : Form hi hj x a b (C r) := by
  obtain ⟨d,hd⟩ := finite_val V hr
  refine ⟨d,0,?_,.of_all fun y => ?_⟩
  · rw [eval₂_C, zero_smul, add_zero, vm_val hi r d hd]
  · rw [eval₂_C, zero_smul, add_zero, vm_val hj r d hd]

lemma linear_form {s c : A}
    (ha : value W (a - i s) = min (↑x) (value W (i (s-c))))
    (hb : ∀ y, value U (b y - j s) = min (↑y) (value U (j (s-c)))) :
    Form hi hj x a b (X - C s) := by
  unfold Form
  simp only [eval₂_sub, eval₂_X, eval₂_C, ha, hb]
  by_cases e : s-c = 0
  · refine ⟨0,1,?_,.of_all fun y => ?_⟩ <;>
      simp [e, (value_eq_top_iff W 0).mpr rfl, (value_eq_top_iff U 0).mpr rfl]
  obtain ⟨d,hd⟩ := finite_val V e
  rw [vm_val hi _ d hd]
  by_cases h : x ≤ vm hi d
  · refine ⟨0,1,?_,(near_cut d).imp fun y hy => ?_⟩
    · rw [min_eq_left (WithTop.coe_le_coe.mpr h), map_zero, one_smul, zero_add]
    · rw [vm_val hj _ d hd, min_eq_left (WithTop.coe_le_coe.mpr (hy.1.mp h)),
        map_zero, one_smul, zero_add]
  · have h' := le_of_not_ge h
    refine ⟨d,0,?_,(near_cut d).imp fun y hy => ?_⟩
    · rw [min_eq_right (WithTop.coe_le_coe.mpr h'), zero_smul, add_zero]
    · rw [vm_val hj _ d hd, min_eq_right (WithTop.coe_le_coe.mpr (hy.2.mp h')),
        zero_smul, add_zero]

lemma poly_form [IsAlgClosed A] {p : A[X]} (hp : p ≠ 0)
    (h : ∀ s ∈ p.roots, Form hi hj x a b (X - C s)) : Form hi hj x a b p := by
  have prod (l : Multiset A) (hl : ∀ s ∈ l, Form hi hj x a b (X - C s)) :
      Form hi hj x a b (l.map fun s => X - C s).prod := by
    induction l using Multiset.induction_on with
    | empty => simpa using (constant_form (hi := hi) (hj := hj) (x := x)
        (a := a) (b := b) (one_ne_zero : (1 : A) ≠ 0))
    | @cons s l ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (hl s (by simp)).mul (ih fun t ht => hl t (Multiset.mem_cons_of_mem ht))
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact (constant_form (leadingCoeff_ne_zero.mpr hp)).mul (prod _ h)


lemma zero_test {p : A[X]} (hp : p ≠ 0 → Form hi hj x a b p) :
    Near (vm hi) (vm hj) x fun y => (p.eval₂ i a = 0 ↔ p.eval₂ j (b y) = 0) := by
  by_cases e : p = 0
  · exact .of_all (by simp [e])
  obtain ⟨d,n,hd,h⟩ := hp e
  apply h.imp
  intro y hy
  rw [← value_eq_top_iff W, ← value_eq_top_iff U, hd, hy]
  exact iff_of_false WithTop.coe_ne_top WithTop.coe_ne_top

lemma div_test [IsAlgClosed A] {p q : A[X]}
    (hp : p ≠ 0 → Form hi hj x a b p) (hq : q ≠ 0 → Form hi hj x a b q) :
    Near (vm hi) (vm hj) x fun y =>
      (Divides W (p.eval₂ i a) (q.eval₂ i a) ↔ Divides U (p.eval₂ j (b y)) (q.eval₂ j (b y))) := by
  by_cases ep : p = 0
  · simp only [ep, eval₂_zero, zero_divides_iff]
    exact zero_test hq
  by_cases eq : q = 0
  · exact .of_all fun y => by simp [eq, Divides]
  obtain ⟨d,n,hd,h⟩ := hp ep
  obtain ⟨e,m,he,k⟩ := hq eq
  have l := affine (x := x) (vm_strict hi) (vm_strict hj) (value_divisible V) d e n m
  apply ((h.and k).and l).imp
  intro y hy
  unfold Divides
  rw [← value_le_iff, ← value_le_iff, hd, he, hy.1.1, hy.1.2,
    WithTop.coe_le_coe, WithTop.coe_le_coe]
  exact hy.2

end SignTransfer

open SignTransfer

theorem transcendentalSigns : Laws.transcendentalSigns.{u,v,w} := by
  classical
  intro A K B _ _ _ _ _ _ V W U _ j hi hj a ha P
  let i := algebraMap A K
  let T := P ∪ (P ×ˢ P).image (fun z => z.1 - z.2)
  let S := insert 0 (T.biUnion fun p => p.roots.toFinset)
  obtain ⟨c, _, hc⟩ := S.exists_max_image (fun s => value W (a - i s))
    ⟨0, Finset.mem_insert_self _ _⟩
  have hn : a - i c ≠ 0 := by
    intro he
    have hz := transcendental_iff.mp ha (X - C c) (by
      rw [aeval_def, eval₂_sub, eval₂_X, eval₂_C]
      exact he)
    exact X_sub_C_ne_zero c hz
  obtain ⟨x,hx⟩ := finite_val W hn
  choose b hb using realize U j c S
  have forms : ∀ p ∈ T, p ≠ 0 → Form hi hj x a b p := by
    intro p hp hne
    apply poly_form hne
    intro s hs
    have hs' : s ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr hs⟩)
    apply linear_form (c := c) _ (fun y => hb y s hs')
    rw [← hx, map_sub]
    exact nearest W a (i c) (i s) (hc s hs')
  let R := fun y (p q : A[X]) =>
    (p.eval₂ i a = q.eval₂ i a ↔ p.eval₂ j (b y) = q.eval₂ j (b y)) ∧
    (Divides W (p.eval₂ i a) (q.eval₂ i a) ↔ Divides U (p.eval₂ j (b y)) (q.eval₂ j (b y)))
  have all : Near (vm hi) (vm hj) x fun y => ∀ p ∈ P, ∀ q ∈ P, R y p q := by
    apply near_all P (fun y p => ∀ q ∈ P, R y p q)
    intro p hp
    apply near_all P (fun y q => R y p q)
    intro q hq
    have hd : p-q ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩)
    have h := (zero_test (forms _ hd)).and
      (div_test (forms _ (Finset.mem_union_left _ hp)) (forms _ (Finset.mem_union_left _ hq)))
    apply h.imp
    intro y hy
    exact ⟨by simpa only [eval₂_sub, sub_eq_zero] using hy.1,hy.2⟩
  obtain ⟨y,hy⟩ := all.exists (vm_strict hi) (vm_strict hj) (fun z => by
    simpa only [two_nsmul] using value_divisible U z 2 (by decide))
  exact ⟨b y,hy⟩

end
end JointFoundations.FND03.Valued

