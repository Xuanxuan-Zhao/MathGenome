import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineRefine
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.DistinctInsertion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineLimit
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13
open Filter Topology SplineLimit Finset
open private atKnot ordered from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineLimit

namespace Refinement

private theorem ins {t : List ℝ} {j : ℕ} {y : ℝ} (hj : j+1 < t.length)
    (k : ℕ) (hk : k < t.length+1) :
    knot (t.insertIdx (j+1) y) k =
      if k ≤ j then knot t k else if k = j+1 then y else knot t (k-1) := by
  have len : (t.insertIdx (j+1) y).length = t.length+1 := by
    simp [List.length_insertIdx,hj.le]
  rw [atKnot (by omega : k < (t.insertIdx (j+1) y).length), List.getElem_insertIdx]
  split_ifs <;> first | omega | rfl | exact (atKnot (by omega)).symm

private theorem last {t : List ℝ} {j : ℕ} {y : ℝ} (hj : j+1 < t.length) :
    (t.insertIdx (j+1) y).getLast? = t.getLast? := by
  have len : (t.insertIdx (j+1) y).length = t.length+1 := by
    simp [List.length_insertIdx,hj.le]
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, len, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (show t.length < (t.insertIdx (j+1) y).length by omega),
    List.getElem?_eq_getElem (show t.length-1 < t.length by omega),
    ← atKnot, ← atKnot, ins hj _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem same {t s : List ℝ} {x : ℝ} (he : s.getLast? = t.getLast?)
    (r i k : ℕ) (h : ∀ l ≤ r+1, knot s (k+l) = knot t (i+l)) :
    bspline t r i x = bspline s r k x := by
  induction r generalizing i k with
  | zero => simp only [bspline, he, show knot s k = knot t i from h 0 (by omega), h 1 (by omega)]
  | succ r ih =>
    have a := ih i k (fun l hl => h l (by omega))
    have b := ih (i+1) (k+1) (fun l hl => by
      rw [add_assoc, add_assoc, h _ (by omega)])
    simp only [bspline, a, b, show knot s k = knot t i from h 0 (by omega), h 1 (by omega),
      show knot s (k+r+1) = knot t (i+r+1) from h (r+1) (by omega),
      show knot s (k+r+2) = knot t (i+r+2) from h (r+2) (by omega)]

private theorem strictSplit {t : List ℝ} {j r i : ℕ} {x y : ℝ}
    (ht : t.Pairwise (· < ·)) (hi : i+r+1 < t.length)
    (hj : j+1 < t.length) (hl : ∀ k ≤ j, knot t k < y)
    (hr : ∀ k, j < k → k < t.length → y < knot t k) (hx : x ∉ t) (hne : x ≠ y) :
    bspline t r i x =
      insertionWeight t r j y i * bspline (t.insertIdx (j+1) y) r i x +
      (1 - insertionWeight t r j y (i+1)) * bspline (t.insertIdx (j+1) y) r (i+1) x := by
  by_cases a : i+r < j
  · simp only [insertionWeight, ite_eq_left a.le, ite_eq_left (show i+1+r ≤ j by omega),
      sub_self, zero_mul, one_mul, add_zero]
    apply same (last hj)
    intro l h
    rw [ins hj _ (by omega), ite_eq_left (by omega)]
  by_cases b : j < i
  · simp only [insertionWeight, ite_eq_right (show ¬ i+r ≤ j by omega),
      ite_eq_right (show ¬ i+1+r ≤ j by omega), ite_eq_right b.not_ge,
      ite_eq_right (show ¬ i+1 ≤ j by omega), sub_zero, zero_mul, one_mul, zero_add]
    apply same (last hj)
    intro l h
    rw [ins hj _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show i+1+l-1 = i+l by omega]
  have ho (u v : ℕ) (_ : i ≤ u) (hu : u < v) (hv : v ≤ i+r+1) : knot t u < knot t v := by
    rw [atKnot (show u < t.length by omega), atKnot (show v < t.length by omega)]
    exact List.pairwise_iff_getElem.mp ht u v _ _ hu
  rw [distinctInsertion t r i j y x hi ho (by omega) (by omega) (hl _ le_rfl)
    (hr _ (by omega) hj) hx hne]
  congr 2
  · unfold insertionWeight
    split
    · next h => rw [max_eq_left (hl _ h).le, div_self (sub_ne_zero.mpr (hl i (by omega)).ne')]
    · next h => rw [ite_eq_left (by omega), max_eq_right (hr _ (by omega) (by omega)).le]
  · unfold insertionWeight
    rw [ite_eq_right (show ¬ i+1+r ≤ j by omega)]
    split
    · next h =>
      have hn := sub_ne_zero.mpr ((hl _ h).trans (hr (i+r+1) (by omega) hi)).ne'
      rw [min_eq_right (hl _ h).le, show i+1+r = i+r+1 by omega]
      field_simp
      ring
    · next h =>
      rw [min_eq_left (hr _ (by omega) (by omega)).le, sub_zero,
        div_self (sub_ne_zero.mpr (hr _ (by omega) hi).ne')]

/-- Take the knot limit first, then approach x from the prescribed side. -/
private def traceFilter (x : ℝ) (b : Option ℝ) : Filter (ℝ × ℕ) :=
  (if b = some x then 𝓝[<] x else 𝓝[>] x).bind fun z =>
    Filter.map (Prod.mk z) atTop

private instance (x : ℝ) (b : Option ℝ) : (traceFilter x b).NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have he : ∀ᶠ _ in traceFilter x b, False := by simp [h]
  simp only [traceFilter, eventually_bind, eventually_map] at he
  split at he <;> exact he.exists.choose_spec.exists.choose_spec

variable {x : ℝ} {b : Option ℝ}

private theorem traceX : Tendsto Prod.fst (traceFilter x b) (𝓝 x) := by
  intro s hs
  change ∀ᶠ p in traceFilter x b, p.1 ∈ s
  simp only [traceFilter, eventually_bind, eventually_map]
  split <;> filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with z hz <;> exact Eventually.of_forall fun _ => hz

private theorem traceN : Tendsto Prod.snd (traceFilter x b) atTop := by
  intro s hs
  exact eventually_bind.mpr (Eventually.of_forall fun z => eventually_map.mpr hs)

private theorem compareLimit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ p in traceFilter x b, p.1 ≠ u p.2 ∧
      (u p.2 ≤ p.1 ↔ if b = some x then a < x else a ≤ x) := by
  unfold traceFilter
  rw [eventually_bind]
  have left (z : ℝ) (hz : a < z) : ∀ᶠ n in atTop, z ≠ u n ∧ u n ≤ z := by
    filter_upwards [h.eventually (gt_mem_nhds hz)] with n hn
    exact ⟨(show u n < z from hn).ne',le_of_lt hn⟩
  have right (z : ℝ) (hz : z < a) : ∀ᶠ n in atTop, z ≠ u n ∧ ¬ u n ≤ z := by
    filter_upwards [h.eventually (lt_mem_nhds hz)] with n hn
    exact ⟨(show z < u n from hn).ne,not_le.mpr hn⟩
  simp only [eventually_map]
  by_cases hb : b = some x
  · simp only [hb, ↓reduceIte]
    by_cases ha : a < x
    · simp only [ha, iff_true]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with z hz
      exact left z hz
    · simp only [ha, iff_false]
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact right z (lt_of_lt_of_le hz (le_of_not_gt ha))
  · simp only [hb, ↓reduceIte]
    by_cases ha : a ≤ x
    · simp only [ha, iff_true]
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact left z (ha.trans_lt hz)
    · simp only [ha, iff_false]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge ha))] with z hz
      exact right z hz

private theorem avoid {t : List ℝ} {T : ℕ → List ℝ}
    (len : ∀ n, (T n).length = t.length)
    (lim : ∀ k, k < t.length → Tendsto (fun n => knot (T n) k) atTop (𝓝 (knot t k))) :
    ∀ᶠ p in traceFilter x b, p.1 ∉ T p.2 := by
  have all := (eventually_all_finset (range t.length)).mpr fun k hk =>
    (compareLimit (x := x) (b := b) (lim k (mem_range.mp hk))).mono fun p hp => hp.1
  filter_upwards [all] with p hp hm
  obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp hm
  exact hp k (mem_range.mpr (by rwa [← len p.2])) ((atKnot hk).trans e).symm

private theorem zeroOfBase (s : List ℝ) (z : ℝ) (r i : ℕ)
    (h : ∀ k, i ≤ k → k ≤ i+r → bspline s 0 k z = 0) :
    bspline s r i z = 0 := by
  induction r generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ r ih =>
    rw [bspline, ih i (fun k a b => h k a (by omega)),
      ih (i+1) (fun k a b => h k (by omega) (by omega))]
    simp

private theorem basisLimit {t : List ℝ} {T : ℕ → List ℝ}
    (ht : t.Pairwise (· ≤ ·)) (len : ∀ n, (T n).length = t.length)
    (lim : ∀ k, k < t.length → Tendsto (fun n => knot (T n) k) atTop (𝓝 (knot t k)))
    (r i : ℕ) (hi : i+r+1 < t.length) :
    Tendsto (fun p : ℝ × ℕ => bspline (T p.2) r i p.1) (traceFilter x t.getLast?)
      (𝓝 (bspline t r i x)) := by
  let L := traceFilter x t.getLast?
  have base (k : ℕ) (hk : k+1 < t.length) :
      ∀ᶠ p in L, bspline (T p.2) 0 k p.1 = bspline t 0 k x := by
    filter_upwards [avoid len lim, compareLimit (lim k (by omega)),
      compareLimit (lim _ hk)] with p hp a b
    have hn : (T p.2).getLast? ≠ some p.1 := fun e => hp (List.mem_of_getLast? e)
    rw [bspline, bspline, ite_eq_right hn]
    have hb := not_congr b.2
    rw [not_le] at hb
    by_cases he : t.getLast? = some x
    · simp only [he, ↓reduceIte, not_lt] at a b hb ⊢
      simp only [a.2,hb]
    · simp only [he, ↓reduceIte, not_le] at a b hb ⊢
      simp only [a.2,hb]
  have coord (k : ℕ) (hk : k < t.length) :
      Tendsto (fun p : ℝ × ℕ => knot (T p.2) k) L (𝓝 (knot t k)) :=
    (lim k hk).comp traceN
  have tx : Tendsto Prod.fst L (𝓝 x) := traceX
  induction r generalizing i with
  | zero => exact tendsto_const_nhds.congr' ((base i hi).mono fun _ h => h.symm)
  | succ r ih =>
    have child (k : ℕ) (hk : k+r+1 < t.length) {f : ℝ × ℕ → ℝ} {a : ℝ}
        (hf : Tendsto f L (𝓝 a)) :
        Tendsto (fun p => f p / (knot (T p.2) (k+r+1) - knot (T p.2) k) *
          bspline (T p.2) r k p.1) L
          (𝓝 (a / (knot t (k+r+1) - knot t k) * bspline t r k x)) := by
      by_cases he : knot t (k+r+1) = knot t k
      · rw [he, sub_self, div_zero, zero_mul]
        apply tendsto_const_nhds.congr'
        have ev := (eventually_all_finset (range (k+r+1))).mpr fun l hl =>
          base l (by have := mem_range.mp hl; omega)
        filter_upwards [ev] with p hp
        rw [zeroOfBase (T p.2) p.1 r k, mul_zero]
        intro l hkl hl
        have e : knot t (l+1) ≤ knot t l :=
          (ordered ht (show l+1 ≤ k+r+1 by omega) hk).trans
            (he.symm ▸ ordered ht hkl (by omega) : knot t (k+r+1) ≤ knot t l)
        rw [hp l (mem_range.mpr (by omega)), bspline]
        split_ifs <;> first | rfl | linarith
      exact (hf.div ( (coord _ hk).sub (coord k (by omega))) (sub_ne_zero.mpr he)).mul (ih k hk)
    simp only [bspline]
    apply Tendsto.add
    · exact child i (by omega) (tx.sub (coord i (by omega)))
    · rw [show i+r+2 = i+1+r+1 by omega]
      exact child (i+1) (by omega) ((coord (i+1+r+1) (by omega)).sub tx)

theorem splitBasis {t : List ℝ} {j r i : ℕ} {y : ℝ}
    (ht : t.Pairwise (· ≤ ·)) (hi : i+r+1 < t.length)
    (hj : j+1 < t.length) (hy : knot t j ≤ y) (hz : y < knot t (j+1)) (x : ℝ) :
    bspline t r i x =
      insertionWeight t r j y i * bspline (t.insertIdx (j+1) y) r i x +
      (1 - insertionWeight t r j y (i+1)) * bspline (t.insertIdx (j+1) y) r (i+1) x := by
  have left (k : ℕ) (h : k ≤ j) := (ordered ht h (by omega)).trans hy
  have right (k : ℕ) (h : j+1 ≤ k) (hk : k < t.length) :=
    hz.trans_le (ordered ht h hk)
  obtain ⟨T,hT,sep⟩ := prove_perturbation t (j+1) y ht hj.le
    (fun k h => left k (by omega)) (fun k h hk => (right k h hk).le)
  let s := t.insertIdx (j+1) y
  let S (n : ℕ) := (T n).insertIdx (j+1) y
  have len (n : ℕ) := (hT.1 n).1
  have ls : s.length = t.length+1 := by simp [s,List.length_insertIdx,hj.le]
  have jn (n : ℕ) : j+1 < (T n).length := by rwa [len]
  have lens (n : ℕ) : (S n).length = s.length := by
    simp [S,List.length_insertIdx,(jn n).le,len,ls,hj.le]
  have ord : s.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro u v hu hv huv
    rw [← atKnot hu, ← atKnot hv, ins hj _ (by omega), ins hj _ (by omega)]
    split_ifs <;> first
      | omega
      | exact ordered ht (by omega) (by omega)
      | exact left _ (by omega)
      | exact (right _ (by omega) (by omega)).le
  have lims (k : ℕ) (hk : k < s.length) :
      Tendsto (fun n => knot (S n) k) atTop (𝓝 (knot s k)) := by
    have e (n : ℕ) := ins (y := y) (jn n) k (by rw [len]; omega)
    simp only [S,s,e,ins hj k (by omega)]
    split_ifs <;> first | exact tendsto_const_nhds | exact hT.2 _ (by omega)
  let L := traceFilter x t.getLast?
  have w (k : ℕ) (hk : k+r < t.length) :
      Tendsto (fun p : ℝ × ℕ => insertionWeight (T p.2) r j y k) L
        (𝓝 (insertionWeight t r j y k)) := by
    unfold insertionWeight
    split_ifs <;> try exact tendsto_const_nhds
    have a := (hT.2 k (by omega)).comp (traceN (x := x) (b := t.getLast?))
    have b := (hT.2 _ hk).comp (traceN (x := x) (b := t.getLast?))
    exact (tendsto_const_nhds.sub a).div (b.sub a)
      (sub_ne_zero.mpr ((left k (by omega)).trans_lt (right _ (by omega) hk)).ne')
  have basis (k : ℕ) (hk : k+r+1 < s.length) :=
    basisLimit (x := x) ord lens lims r k hk
  rw [show s.getLast? = t.getLast? from last hj] at basis
  refine tendsto_nhds_unique_of_eventuallyEq (basisLimit (x := x) ht len hT.2 r i hi)
    (((w i (by omega)).mul (basis i (by omega))).add
      ((tendsto_const_nhds.sub (w (i+1) (by omega))).mul (basis (i+1) (by omega)))) ?_
  filter_upwards [avoid len hT.2, compareLimit (tendsto_const_nhds (x := y))] with p hp hpy
  exact strictSplit (r := r) (i := i) (hT.1 p.2).2 (by rw [len]; omega) (jn p.2)
    (fun k h => (sep p.2).1 k (by omega))
    (fun k h hk => (sep p.2).2 k h (by rwa [← len p.2])) hp hpy.1

end Refinement

private theorem collect (n : ℕ) (w c B : ℕ → ℝ) (h0 : w 0 = 1) (hn : w n = 0) :
    (∑ i ∈ range n, c i * (w i * B i + (1 - w (i+1)) * B (i+1))) =
    ∑ i ∈ range (n+1), ((1 - w i) * c (i-1) + w i * c i) * B i := by
  simp only [add_mul, sum_add_distrib]
  rw [sum_range_succ', sum_range_succ (fun i => w i * c i * B i), h0, hn]
  simp only [Nat.add_sub_cancel, sub_self, zero_mul, add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem splineRefine : splineRefineType := by
  intro t r j y ht hr hj hy hz c x
  have hjt : j+1 < t.length := by omega
  let n := t.length - (r+1)
  have h0 : insertionWeight t r j y 0 = 1 := by simp [insertionWeight,hr]
  have hn : insertionWeight t r j y n = 0 := by
    unfold insertionWeight n
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold refinedCoeff
  rw [← collect n (insertionWeight t r j y) c
    (fun i => bspline (t.insertIdx (j+1) y) r i x) h0 hn]
  apply sum_congr rfl
  intro i h
  have := mem_range.mp h
  rw [Refinement.splitBasis (r := r) (i := i) ht (by omega) hjt hy hz x]

end JointExpansions.AN13
