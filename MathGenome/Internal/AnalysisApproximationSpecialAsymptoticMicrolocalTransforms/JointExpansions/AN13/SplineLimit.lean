import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineLimit
import Mathlib.Topology.Algebra.Field
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointExpansions.AN13.SplineLimit
open Filter Topology Polynomial Set

private theorem atKnot {t : List ℝ} {i : ℕ} (h : i < t.length) : knot t i = t[i] := by
  simp [knot, List.getD, List.getElem?_eq_getElem h]

private theorem ordered {t : List ℝ} (ht : t.Pairwise (· ≤ ·)) {i j : ℕ}
    (h : i ≤ j) (hj : j < t.length) : knot t i ≤ knot t j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  rw [atKnot (h.trans hj), atKnot hj]
  exact List.pairwise_iff_getElem.mp ht i j _ _ h

private theorem outside (t : List ℝ) (j r i : ℕ) (h : j < i ∨ i+r < j) :
    piece t j r i = 0 := by
  induction r generalizing i with
  | zero => simp [piece, show i ≠ j by omega]
  | succ r ih => simp [piece, ih i (by omega), ih (i+1) (by omega)]

private theorem deg (t : List ℝ) (j r i : ℕ) : (piece t j r i).natDegree ≤ r := by
  induction r generalizing i with
  | zero => simp only [piece]; split <;> simp
  | succ r ih =>
    rw [piece, Nat.add_comm r]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_mul_le).trans
      apply Nat.add_le_add _ (ih i)
      exact natDegree_mul_le.trans (by
        rw [natDegree_C, Nat.add_zero]
        exact (natDegree_sub_le _ _).trans (by simp))
    · apply natDegree_mul_le.trans
      apply Nat.add_le_add _ (ih (i+1))
      exact natDegree_mul_le.trans (by
        rw [natDegree_C, Nat.add_zero]
        exact (natDegree_sub_le _ _).trans (by simp))

theorem prove_represents : represents := by
  intro t j r i ht hj hi
  refine ⟨deg _ _ _ _, ?_⟩
  intro x hx
  unfold validIndex at hi
  induction r generalizing i with
  | zero =>
    have last : t.getLast? ≠ some x := by
      have hl : t.length - 1 < t.length := by omega
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, ← atKnot hl]
      exact fun e => (hx.2.trans_le (ordered ht (by omega) hl)).ne
        (Option.some.inj e).symm
    have iffij : knot t i ≤ x ∧ x < knot t (i+1) ↔ i = j := by
      constructor
      · rintro ⟨h1,h2⟩
        rcases lt_trichotomy i j with h|h|h
        · exact False.elim ((h2.trans_le (ordered ht h (by omega))).not_ge hx.1.le)
        · exact h
        · exact False.elim ((hx.2.trans_le (ordered ht h (by omega))).not_ge h1)
      · rintro rfl
        exact ⟨hx.1.le,hx.2⟩
    simp only [piece, bspline, ite_eq_right last, iffij]
    split <;> simp
  | succ r ih =>
    simp only [piece, bspline, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      ih i (by omega), ih (i+1) (by omega), div_eq_mul_inv]

private def Conv (P : ℕ → ℝ[X]) (p : ℝ[X]) : Prop :=
  ∀ k, Tendsto (fun n => (P n).coeff k) atTop (𝓝 (p.coeff k))

private theorem convC {u : ℕ → ℝ} {x : ℝ} (h : Tendsto u atTop (𝓝 x)) :
    Conv (fun n => C (u n)) (C x) := by
  intro k
  simp only [coeff_C]
  split
  · exact h
  · exact tendsto_const_nhds

variable {P Q : ℕ → ℝ[X]} {p q : ℝ[X]}

private theorem Conv.add (hp : Conv P p) (hq : Conv Q q) :
    Conv (fun n => P n + Q n) (p + q) := by
  intro k
  simp only [coeff_add]
  exact (hp k).add (hq k)

private theorem Conv.sub (hp : Conv P p) (hq : Conv Q q) :
    Conv (fun n => P n - Q n) (p - q) := by
  intro k
  simp only [coeff_sub]
  exact (hp k).sub (hq k)

private theorem Conv.mul (hp : Conv P p) (hq : Conv Q q) :
    Conv (fun n => P n * Q n) (p * q) := by
  intro k
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun z _ => (hp z.1).mul (hq z.2)

private theorem offSpan {t : List ℝ} {j i r : ℕ} (ht : t.Pairwise (· ≤ ·))
    (hj : j+1 < t.length) (hi : i+r+1 < t.length) (hs : knot t j < knot t (j+1))
    (he : knot t i = knot t (i+r+1)) : j < i ∨ i+r < j := by
  by_contra! h
  exact hs.not_ge ((ordered ht (Nat.succ_le_succ h.2) hi).trans
    (he ▸ ordered ht h.1 (by omega) : knot t (i+r+1) ≤ knot t j))

private theorem convPiece {t : List ℝ} {T : ℕ → List ℝ} {j r i : ℕ}
    (ht : t.Pairwise (· ≤ ·)) (hT : Approaches T t) (hj : j+1 < t.length)
    (hi : i+r+1 < t.length) (hs : knot t j < knot t (j+1)) :
    Conv (fun n => piece (T n) j r i) (piece t j r i) := by
  have hX : Conv (fun _ => X) X := fun _ => tendsto_const_nhds
  induction r generalizing i with
  | zero =>
    intro k
    simp only [piece]
    exact tendsto_const_nhds
  | succ r ih =>
    have child (l : ℕ) (hl : l+r+1 < t.length) {F : ℕ → ℝ[X]} {f : ℝ[X]}
        (hf : Conv F f) :
        Conv (fun n => F n * C (knot (T n) (l+r+1) - knot (T n) l)⁻¹ * piece (T n) j r l)
          (f * C (knot t (l+r+1) - knot t l)⁻¹ * piece t j r l) := by
      by_cases he : knot t l = knot t (l+r+1)
      · have hz := offSpan ht hj hl hs he
        intro k
        simp only [outside _ j r l hz, mul_zero]
        exact tendsto_const_nhds
      exact (hf.mul (convC (((hT.2 _ hl).sub (hT.2 l (by omega))).inv₀
        (sub_ne_zero.mpr (Ne.symm he))))).mul (ih hl)
    simp only [piece]
    apply Conv.add
    · exact child i (by omega) (hX.sub (convC (hT.2 i (by omega))))
    · rw [show i+r+2 = i+1+r+1 by omega]
      exact child (i+1) (by omega) ((convC (hT.2 (i+1+r+1) (by omega))).sub hX)

private theorem Conv.uniform (hp : Conv P p) (r : ℕ) (hd : p.natDegree ≤ r)
    (hD : ∀ n, (P n).natDegree ≤ r) (a b : ℝ) :
    TendstoUniformlyOn (fun n x => (P n).eval x) (fun x => p.eval x) atTop (Icc a b) := by
  let M := max |a| |b|
  have h : Tendsto (fun n => ∑ k ∈ Finset.range (r+1),
      |p.coeff k - (P n).coeff k| * M^k) atTop (𝓝 0) := by
    have aux (k : ℕ) : Tendsto (fun n => |p.coeff k - (P n).coeff k| * M^k)
        atTop (𝓝 ((0 : ℝ) * M^k)) := by
      simpa using ((tendsto_const_nhds (x := p.coeff k)).sub (hp k)).abs.mul_const (M^k)
    simpa using tendsto_finsetSum (Finset.range (r+1)) (fun k _ => aux k)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  rw [Real.dist_eq, eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    eval_eq_sum_range' (Nat.lt_succ_of_le (hD n)), ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt _ hn
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [← sub_mul, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x)
    (abs_le_max_abs_abs hx.1 hx.2) k) (abs_nonneg _)

theorem prove_convergence : convergence := by
  intro t T j r i a b ht hT hj hi ha hab hb
  unfold validIndex at hi
  have hs := (ha.trans_le hab).trans hb
  have hm (n : ℕ) : (T n).Pairwise (· ≤ ·) :=
    (hT.1 n).2.imp fun h => le_of_lt h
  have len (n : ℕ) := (hT.1 n).1
  have ev : ∀ᶠ n in atTop, Icc a b ⊆ Ioo (knot (T n) j) (knot (T n) (j+1)) := by
    filter_upwards [(hT.2 j (by omega)).eventually (gt_mem_nhds ha),
      (hT.2 _ hj).eventually (lt_mem_nhds hb)] with n hn hn' x hx
    exact ⟨lt_of_lt_of_le hn hx.1, lt_of_le_of_lt hx.2 hn'⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ev] with n hn
    exact ⟨hn, fun x hx => (prove_represents _ j r i (hm n) (by rwa [len])
      (by unfold validIndex; rwa [len])).2 x (hn hx)⟩
  · intro he
    have hz := offSpan ht hj hi hs he
    filter_upwards [ev] with n hn
    refine ⟨Set.disjoint_left.mpr ?_, outside _ _ _ _ hz⟩
    intro x hx hx'
    rcases hz with hij | hij
    · exact (hn hx).2.not_ge ((ordered (hm n) hij (by rw [len]; omega)).trans hx'.1)
    · exact (hn hx).1.not_ge (hx'.2.trans (ordered (hm n) hij (by rw [len]; omega)))
  · intro d
    have hc := convPiece ht hT hj hi hs
    have hd : Conv (fun n => derivative^[d] (piece (T n) j r i))
        (derivative^[d] (piece t j r i)) := by
      intro k
      simp only [coeff_iterate_derivative, nsmul_eq_mul]
      exact tendsto_const_nhds.mul (hc (k+d))
    have bound (u : List ℝ) : (derivative^[d] (piece u j r i)).natDegree ≤ r :=
      (natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans (deg _ _ _ _))
    exact ⟨hd, hd.uniform r (bound t) (fun n => bound (T n)) a b⟩

theorem prove_perturbation : perturbation := by
  intro t k y ht hk hleft hright
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let T (n : ℕ) := List.ofFn fun i : Fin t.length =>
    knot t i.val + ((i.val : ℝ) - k + 1/2) * δ n
  have len (n : ℕ) : (T n).length = t.length := List.length_ofFn
  have value (n i : ℕ) (hi : i < t.length) :
      knot (T n) i = knot t i + ((i : ℝ) - k + 1/2) * δ n := by
    rw [atKnot (show i < (T n).length by rwa [len])]
    unfold T
    rw [List.getElem_ofFn]
  refine ⟨T, ⟨fun n => ⟨len n, ?_⟩, ?_⟩, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [← atKnot hi, ← atKnot hj]
    rw [len] at hi hj
    rw [value n i hi, value n j hj]
    exact add_lt_add_of_le_of_lt (ordered ht hij.le hj)
      (mul_lt_mul_of_pos_right (add_lt_add_left (sub_lt_sub_right
        (Nat.cast_lt.mpr hij) _) _) (pos n))
  · intro i hi
    simp only [value _ _ hi]
    have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hδ.const_mul ((i : ℝ) - k + 1/2)).const_add (knot t i)
  · intro n
    constructor
    · intro i hi
      rw [value n i (hi.trans_le hk)]
      have h : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      exact lt_of_lt_of_le (add_lt_of_neg_right _
        (mul_neg_of_neg_of_pos (by linarith) (pos n))) (hleft i hi)
    · intro i hi hil
      rw [value n i hil]
      have h : (k : ℝ) ≤ i := by exact_mod_cast hi
      exact lt_of_le_of_lt (hright i hi hil)
        (lt_add_of_pos_right _ (mul_pos (by linarith) (pos n)))

end JointExpansions.AN13.SplineLimit
