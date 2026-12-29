import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.DistinctInsertion
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace JointExpansions.AN13
open Finset

namespace DistinctKnots
private def D (s : Finset ℝ) (f : ℝ → ℝ) :=
  ∑ z ∈ s, f z / ∏ w ∈ s.erase z, (z-w)

private theorem removeNode {s : Finset ℝ} {a : ℝ} (ha : a ∈ s) (f : ℝ → ℝ) (x : ℝ) :
    D (s.erase a) f = D s (fun z => (z-x)*f z) + (x-a)*D s f := by
  unfold D
  rw [mul_sum, ← sum_add_distrib, ← add_sum_erase _ _ ha]
  have hzero : (a-x)*f a / (∏ w ∈ s.erase a, (a-w)) +
      (x-a)*(f a / ∏ w ∈ s.erase a, (a-w)) = 0 := by ring
  rw [hzero, zero_add]
  apply sum_congr rfl
  intro z hz
  have h := (mem_erase.mp hz).1
  have ha' : a ∈ s.erase z := mem_erase.mpr ⟨Ne.symm h,ha⟩
  rw [erase_right_comm, ← mul_prod_erase _ (fun w => z-w) ha']
  have hn : z-a ≠ 0 := sub_ne_zero.mpr h
  rw [div_mul_eq_div_div_swap]
  simp only [div_mul_eq_div_div_swap]
  field_simp
  ring

private def nodes (t : List ℝ) (i b : ℕ) := (Icc i b).image (knot t)
private theorem mem_nodes {t : List ℝ} {i b : ℕ} {z : ℝ} :
    z ∈ nodes t i b ↔ ∃ k, (i ≤ k ∧ k ≤ b) ∧ knot t k = z := by
  simp only [nodes, mem_image, mem_Icc]

private def Ordered (t : List ℝ) (i b : ℕ) :=
  ∀ a c : ℕ, i ≤ a → a < c → c ≤ b → knot t a < knot t c

private theorem ends {t : List ℝ} {i b : ℕ} (h : Ordered t i (b+1)) :
    (nodes t i (b+1)).erase (knot t i) = nodes t (i+1) (b+1) ∧
    (nodes t i (b+1)).erase (knot t (b+1)) = nodes t i b := by
  constructor
  · ext z
    simp only [mem_erase, mem_nodes]
    constructor
    · rintro ⟨hn,k,⟨hk,hb⟩,rfl⟩
      exact ⟨k,⟨by grind,hb⟩,rfl⟩
    · rintro ⟨k,⟨hk,hb⟩,rfl⟩
      exact ⟨(h i k le_rfl hk hb).ne',k,⟨by omega,hb⟩,rfl⟩
  · ext z
    simp only [mem_erase, mem_nodes]
    constructor
    · rintro ⟨hn,k,⟨hk,hb⟩,rfl⟩
      exact ⟨k,⟨hk,by grind⟩,rfl⟩
    · rintro ⟨k,⟨hk,hb⟩,rfl⟩
      exact ⟨(h k (b+1) hk (by omega) le_rfl).ne,k,⟨hk,by omega⟩,rfl⟩

private def F (x : ℝ) : ℕ → ℝ → ℝ
  | 0, z => if x < z then 1 else 0
  | r+1, z => (z-x)*F x r z

private theorem getKnot {t : List ℝ} {k : ℕ} (hk : k < t.length) :
    knot t k = t[k] := by simp [knot,List.getD,hk]

private theorem represent {t : List ℝ} {x : ℝ} (hx : x ∉ t) (r i : ℕ)
    (hv : validIndex t r i) (ho : Ordered t i (i+r+1)) :
    bspline t r i x = (knot t (i+r+1)-knot t i)*D (nodes t i (i+r+1)) (F x r) := by
  unfold validIndex at hv
  induction r generalizing i with
  | zero =>
    have hl : t.getLast? ≠ some x := by
      intro he
      obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp he
      simp at hx
    have ha := removeNode (s := nodes t i (i+1)) (a := knot t i)
      (mem_nodes.mpr ⟨i,⟨le_rfl,by omega⟩,rfl⟩) (F x 0) 0
    have hb := removeNode (s := nodes t i (i+1)) (a := knot t (i+1))
      (mem_nodes.mpr ⟨i+1,⟨by omega,le_rfl⟩,rfl⟩) (F x 0) 0
    rw [(ends ho).1] at ha
    rw [(ends ho).2] at hb
    have sing (k : ℕ) : D (nodes t k k) (F x 0) = F x 0 (knot t k) := by
      simp [D,nodes]
    rw [sing] at ha hb
    have hi := ho i (i+1) le_rfl (by omega) le_rfl
    calc
      _ = F x 0 (knot t (i+1)) - F x 0 (knot t i) := by
        simp only [bspline, hl, ite_false, F]
        split_ifs <;> grind
      _ = _ := by simp only [Nat.add_zero]; linear_combination ha - hb
  | succ r ih =>
    simp only [← Nat.add_assoc] at ho ⊢
    have hL := ih i (by omega) (fun a b ia ab hb => ho a b ia ab (by omega))
    have hR := ih (i+1) (by omega)
      (fun a b ia ab hb => ho a b (by omega) ab (by omega))
    rw [show i+1+r = i+r+1 by omega] at hR
    have ha := removeNode (s := nodes t i (i+r+1+1)) (a := knot t i)
      (mem_nodes.mpr ⟨i,⟨le_rfl,by omega⟩,rfl⟩) (F x r) x
    have hb := removeNode (s := nodes t i (i+r+1+1)) (a := knot t (i+r+1+1))
      (mem_nodes.mpr ⟨i+r+1+1,⟨by omega,le_rfl⟩,rfl⟩) (F x r) x
    rw [(ends ho).1] at ha
    rw [(ends ho).2] at hb
    have hl := sub_ne_zero.mpr (ho i (i+r+1) le_rfl (by omega) (by omega)).ne'
    have hr := sub_ne_zero.mpr (ho (i+1) (i+r+1+1) (by omega) (by omega) le_rfl).ne'
    rw [bspline,show i+r+2 = i+r+1+1 by omega,hL,hR,← mul_assoc,div_mul_cancel₀ _ hl,← mul_assoc _ _ (D _ _),
      div_mul_cancel₀ _ hr]
    rw [ha,hb]
    change _ = _ * D _ (fun z => (z-x)*F x r z)
    ring

private theorem splitD {s : Finset ℝ} {u v y : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) (hy : y ∈ s) (f : ℝ → ℝ) :
    (v-u)*D (s.erase y) f =
      (y-u)*D (s.erase v) f + (v-y)*D (s.erase u) f := by
  rw [removeNode hy f 0, removeNode hv f 0, removeNode hu f 0]
  ring

end DistinctKnots
open DistinctKnots

theorem distinctInsertion : distinctInsertionType := by
  intro t r i j y x hv ho hi hj hy hz hx hxy s
  unfold validIndex at hv
  have hjt : j+1 ≤ t.length := by omega
  have hs : s.length = t.length+1 := by simp [s,List.length_insertIdx,hjt]
  have hxs : x ∉ s := by simp [s,List.mem_insertIdx hjt,hxy,hx]
  have atK (k : ℕ) (hk : k ≤ i+r+2) :
      knot s k = if k ≤ j then knot t k else if k = j+1 then y else knot t (k-1) := by
    rw [getKnot (show k < s.length by omega)]
    unfold s
    rw [List.getElem_insertIdx]
    split_ifs <;> first | omega | rfl | exact (getKnot (by omega)).symm
  have ltY (k : ℕ) (a : i ≤ k) (b : k ≤ j) : knot t k < y := by
    rcases b.eq_or_lt with e|l
    · exact e.symm ▸ hy
    exact (ho k j a l (by omega)).trans hy
  have gtY (k : ℕ) (a : j < k) (b : k ≤ i+r+1) : y < knot t k := by
    rcases Nat.eq_or_lt_of_le a with e|l
    · rw [← e]; exact hz
    exact hz.trans (ho _ _ (by omega) l b)
  have ord : Ordered s i (i+r+1+1) := by
    intro a b ia ab hb
    rw [atK a (by omega),atK b hb]
    split_ifs <;> first
      | omega
      | exact ho _ _ (by omega) (by omega) (by omega)
      | exact ltY _ ia (by omega)
      | exact gtY _ (by omega) (by omega)
  have mid : knot s (j+1) = y := by simp [atK (j+1) (by omega)]
  have before (k : ℕ) (h : k ≤ j) : knot s k = knot t k := by
    rw [atK k (by omega), ite_eq_left h]
  have after (k : ℕ) (h : j < k) (hk : k ≤ i+r+1) : knot s (k+1) = knot t k := by
    simp [atK (k+1) (by omega),show ¬k+1 ≤ j by omega,h.ne']
  have eraseY : (nodes s i (i+r+1+1)).erase y = nodes t i (i+r+1) := by
    ext z
    simp only [mem_erase,mem_nodes]
    constructor
    · rintro ⟨hn,k,⟨ik,kb⟩,rfl⟩
      by_cases h : k ≤ j
      · exact ⟨k,⟨ik,by omega⟩,(before k h).symm⟩
      have kn : k ≠ j+1 := fun he => hn (he ▸ mid)
      refine ⟨k-1,⟨by omega,by omega⟩,?_⟩
      rw [← after (k-1) (by omega) (by omega),Nat.sub_add_cancel (by omega)]
    · rintro ⟨k,⟨ik,kb⟩,rfl⟩
      rcases le_or_gt k j with h|h
      · exact ⟨(ltY k ik h).ne,k,⟨ik,by omega⟩,before k h⟩
      exact ⟨(gtY k h kb).ne',k+1,⟨by omega,by omega⟩,after k h kb⟩
  have leftEnd : max y (knot t (i+r)) = knot s (i+r+1) := by
    rcases hj.eq_or_lt with e|l
    · rw [← e,mid,max_eq_left hy.le]
    rw [after _ l (by omega),max_eq_right (gtY _ l (by omega)).le]
  have rightStart : min y (knot t (i+1)) = knot s (i+1) := by
    rcases hi.eq_or_lt with e|l
    · rw [e,mid,min_eq_left hz.le]
    rw [before _ l,min_eq_right (ltY _ (by omega) l).le]
  have split := splitD (s := nodes s i (i+r+1+1)) (u := knot s i)
    (v := knot s (i+r+1+1)) (y := y)
    (mem_nodes.mpr ⟨i,⟨le_rfl,by omega⟩,rfl⟩)
    (mem_nodes.mpr ⟨_,⟨by omega,le_rfl⟩,rfl⟩)
    (mem_nodes.mpr ⟨j+1,⟨by omega,by omega⟩,mid⟩) (F x r)
  rw [eraseY,(ends ord).1,(ends ord).2] at split
  have hl := sub_ne_zero.mpr (ord i (i+r+1) le_rfl (by omega) (by omega)).ne'
  have hr := sub_ne_zero.mpr (ord (i+1) (i+r+1+1) (by omega) (by omega) le_rfl).ne'
  rw [represent hx r i hv ho,
      represent hxs r i (by unfold validIndex; omega)
        (fun a b ha ab hb => ord a b ha ab (by omega)),
      represent hxs r (i+1) (by unfold validIndex; omega)
        (fun a b ha ab hb => ord a b (by omega) ab (by omega)),
      show i+1+r = i+r+1 by omega,leftEnd,rightStart,← before i hi,
      ← after (i+r+1) (by omega) le_rfl,
      ← mul_assoc _ _ (D (nodes s i _) _),div_mul_cancel₀ _ hl,
      ← mul_assoc _ _ (D (nodes s (i+1) _) _),div_mul_cancel₀ _ hr]
  exact split

end JointExpansions.AN13
