import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_SPLINE_SPACE
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace JointExpansions.AN13.KnotData
open Polynomial
variable (d : KnotData)

private theorem endpoints (i : Fin (d.k+1)) :
    d.a ≤ d.left i ∧ d.left i < d.right i ∧ d.right i ≤ d.b := by
  have l : d.a ≤ d.left i ∧ d.left i < d.b := by
    cases i using Fin.cases with
    | zero => simpa [left] using d.ab
    | succ j => simpa [left] using And.intro (d.interior j).1.le (d.interior j).2
  refine ⟨l.1, ?_⟩
  cases i using Fin.lastCases with
  | last => simpa [right] using l.2
  | cast j =>
    simp only [right, Fin.snoc_castSucc]
    refine ⟨?_, (d.interior j).2.le⟩
    generalize he : j.castSucc = i
    cases i using Fin.cases with
    | zero => simpa [left] using (d.interior j).1
    | succ u =>
      simp only [left, Fin.cons_succ]
      exact d.ordered (by have hh := congrArg Fin.val he; simp at hh; omega)

private theorem cover (x : Set.Icc d.a d.b) : ∃ i, d.onPiece i x := by
  by_contra h
  have aux (i : Fin (d.k+1)) : d.left i ≤ x.val := by
    induction i using Fin.induction with
    | zero => simpa [left] using x.property.1
    | succ j ih =>
      have e : d.right j.castSucc ≤ x.val :=
        le_of_not_gt fun ht => h ⟨_, ih, .inl ht⟩
      simpa [left,right] using e
  apply h
  refine ⟨_, aux (Fin.last d.k), ?_⟩
  rcases x.property.2.lt_or_eq with hl | he
  · exact .inl (by simpa [right] using hl)
  · exact .inr ⟨rfl, he⟩

private theorem active (i : Fin (d.k+1)) (x : ℝ) (hx : d.onPiece i x) (j : Fin d.k) :
    d.ξ j ≤ x ↔ j.val < i.val := by
  constructor
  · intro hj
    cases i using Fin.lastCases with
    | last => exact j.isLt
    | cast u =>
      have ht := hx.2.resolve_right (fun h => Fin.castSucc_ne_last u h.1)
      simp only [right, Fin.snoc_castSucc] at ht
      exact d.ordered.lt_iff_lt.mp (hj.trans_lt ht)
  · intro hj
    cases i using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero _ hj)
    | succ u =>
      have hl := hx.1
      simp only [left, Fin.cons_succ] at hl
      exact (d.ordered.monotone (show j ≤ u from Nat.le_of_lt_succ hj)).trans hl

private theorem jet (P : ℝ[X]) (x : ℝ) (q : ℕ) :
    (derivative^[q] P).eval x = (q.factorial : ℝ) * (taylor x P).coeff q := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
    taylor_coeff]

private def atom : d.PowerIndex → Fin (d.k+1) → ℝ[X]
  | .inl q, _ => X ^ q.val
  | .inr ⟨j,r⟩, i =>
    if j.val < i.val then (X - C (d.ξ j)) ^ d.exponent j r else 0

private def jump (P : Fin (d.k+1) → ℝ[X]) (j : Fin d.k) :=
  taylor (d.ξ j) (P j.succ - P j.castSucc)

private theorem jump_atom (j u : Fin d.k) (r : Fin (d.mult u)) :
    d.jump (d.atom (.inr ⟨u,r⟩)) j =
      if j = u then X ^ d.exponent u r else 0 := by
  by_cases h : j = u
  · subst u
    simp [jump, atom, taylor_pow, taylor_X, taylor_C]
  · have e : u.val < j.val+1 ↔ u.val < j.val := by omega
    simp [jump, atom, h, e]

private theorem low_iff (P : Fin (d.k+1) → ℝ[X]) :
    d.matchingJets P ↔ ∀ j q, q + d.mult j ≤ d.p → (d.jump P j).coeff q = 0 := by
  unfold matchingJets
  apply forall_congr'
  intro j
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  have hn : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [jet, jet, mul_right_inj' hn, jump, map_sub, coeff_sub, sub_eq_zero, eq_comm]

private theorem atom_deg (t : d.PowerIndex) (i : Fin (d.k+1)) :
    (d.atom t i).natDegree ≤ d.p := by
  rcases t with q | ⟨j,r⟩
  · simpa [atom] using Nat.le_of_lt_succ q.isLt
  · simp only [atom]
    split
    · simp only [natDegree_pow, natDegree_X_sub_C, mul_one, exponent]
      have := d.bounds j
      omega
    · simp

private theorem atom_low (t : d.PowerIndex) (j : Fin d.k) (q : ℕ)
    (h : q + d.mult j ≤ d.p) : (d.jump (d.atom t) j).coeff q = 0 := by
  rcases t with u | ⟨u,r⟩
  · simp [jump,atom]
  rw [jump_atom]
  split
  · subst u
    rw [coeff_X_pow, ite_eq_right (by unfold exponent; omega)]
  · simp

private theorem atom_eval (t : d.PowerIndex) (i : Fin (d.k+1))
    (x : Set.Icc d.a d.b) (hx : d.onPiece i x) :
    d.powerFamily t x = (d.atom t i).eval x.val := by
  rcases t with u | ⟨u,r⟩
  · simp [powerFamily, atom]
  · simp only [powerFamily, atom, d.active i _ hx u]
    split <;> simp

private def coord (P : Fin (d.k+1) → ℝ[X]) : d.PowerIndex → ℝ
  | .inl q => (P 0).coeff q.val
  | .inr ⟨j,r⟩ => (d.jump P j).coeff (d.exponent j r)

private theorem dual (t s : d.PowerIndex) :
    d.coord (d.atom s) t = if t = s then 1 else 0 := by
  rcases t with q | ⟨j,r⟩ <;> rcases s with v | ⟨u,w⟩
  · simp [coord, atom, coeff_X_pow, Fin.ext_iff]
  · simp [coord, atom]
  · simp [coord, jump, atom]
  · rw [coord, jump_atom]
    by_cases h : j = u
    · subst u
      simp [coeff_X_pow, exponent, Fin.ext_iff]
    · simp [h]

private def combine (c : d.PowerIndex → ℝ) (i : Fin (d.k+1)) : ℝ[X] :=
  ∑ t, c t • d.atom t i

private theorem combine_jump (c : d.PowerIndex → ℝ) (j : Fin d.k) (q : ℕ) :
    (d.jump (d.combine c) j).coeff q =
      ∑ t, c t • (d.jump (d.atom t) j).coeff q := by
  simp only [jump, combine, ← Finset.sum_sub_distrib, ← smul_sub, map_sum,
    map_smul, finsetSum_coeff, coeff_smul]

private theorem recover (c : d.PowerIndex → ℝ) (t : d.PowerIndex) :
    d.coord (d.combine c) t = c t := by
  calc
    _ = ∑ s, c s • d.coord (d.atom s) t := by
      rcases t with q | ⟨j,r⟩
      · simp only [coord, combine, finsetSum_coeff, coeff_smul]
      · exact d.combine_jump c j _
    _ = _ := by simp [dual]

private theorem combine_eval (c : d.PowerIndex → ℝ) (i : Fin (d.k+1))
    (x : Set.Icc d.a d.b) (hx : d.onPiece i x) :
    (∑ t, c t • d.powerFamily t) x = (d.combine c i).eval x.val := by
  simp only [Finset.sum_apply, Pi.smul_apply, combine, eval_finsetSum, eval_smul,
    d.atom_eval _ i x hx]

private theorem independent : LinearIndependent ℝ d.powerFamily := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc t
  have hz : d.combine c = 0 := by
    funext i
    obtain ⟨ha,hi,hb⟩ := d.endpoints i
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite hi).mono
    intro x hx
    let y : Set.Icc d.a d.b := ⟨x, ha.trans hx.1.le, hx.2.le.trans hb⟩
    have he := d.combine_eval c i y ⟨hx.1.le, .inl hx.2⟩
    rw [hc] at he
    change (d.combine c i).eval x = eval x 0
    rw [eval_zero]
    exact he.symm
  rw [← d.recover c t, hz]
  rcases t with q | ⟨j,r⟩ <;> simp [coord,jump]

private theorem reconstruct (P : Fin (d.k+1) → ℝ[X])
    (deg : ∀ i, (P i).natDegree ≤ d.p) (jets : d.matchingJets P) :
    d.combine (d.coord P) = P := by
  let Q := d.combine (d.coord P)
  have dq (i) : (Q i).natDegree ≤ d.p :=
    natDegree_sum_le_of_forall_le _ _ fun t _ =>
      (natDegree_smul_le _ _).trans (d.atom_deg t i)
  have eq (t) : d.coord Q t = d.coord P t := d.recover _ _
  have high (R : Fin (d.k+1) → ℝ[X]) (dr : ∀ i, (R i).natDegree ≤ d.p)
      (j : Fin d.k) (q : ℕ) (h : d.p < q) : (d.jump R j).coeff q = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [jump, natDegree_taylor]
    exact ((natDegree_sub_le _ _).trans (max_le (dr _) (dr _))).trans_lt h
  funext i
  change Q i = P i
  induction i using Fin.induction with
  | zero =>
    apply Polynomial.ext
    intro q
    by_cases h : q ≤ d.p
    · exact eq (.inl ⟨q, Nat.lt_succ_of_le h⟩)
    · rw [coeff_eq_zero_of_natDegree_lt ((dq _).trans_lt (lt_of_not_ge h)),
          coeff_eq_zero_of_natDegree_lt ((deg _).trans_lt (lt_of_not_ge h))]
  | succ j ih =>
    have he : d.jump Q j = d.jump P j := by
      apply Polynomial.ext
      intro q
      by_cases h : d.p < q
      · rw [high Q dq j q h, high P deg j q h]
      by_cases hl : q + d.mult j ≤ d.p
      · rw [(d.low_iff P).mp jets j q hl]
        unfold Q
        rw [combine_jump]
        exact Finset.sum_eq_zero fun t _ => by rw [d.atom_low t j q hl, smul_zero]
      let r : Fin (d.mult j) := ⟨q - (d.p + 1 - d.mult j), by omega⟩
      have hr : d.exponent j r = q := by unfold exponent r; simp only; omega
      rw [← hr]
      exact eq (.inr ⟨j,r⟩)
    unfold jump at he
    rw [ih] at he
    exact sub_left_inj.mp (taylor_injective _ he)

private theorem span_power :
    Submodule.span ℝ (Set.range d.powerFamily) = d.space := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact ⟨d.atom t, d.atom_deg t, (d.low_iff _).mpr (d.atom_low t), d.atom_eval t⟩
  · rintro f ⟨P,hp,hj,hf⟩
    have he : f = ∑ t, d.coord P t • d.powerFamily t := by
      funext x
      obtain ⟨i,hi⟩ := d.cover x
      rw [hf i x hi, d.combine_eval _ i x hi, d.reconstruct P hp hj]
    rw [he]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))

theorem splineDimension (D : KnotData) : LinearIndependent ℝ D.powerFamily ∧
    Submodule.span ℝ (Set.range D.powerFamily) = D.space ∧
    Module.finrank ℝ D.space = D.n := by
  refine ⟨D.independent, D.span_power, ?_⟩
  rw [← D.span_power, finrank_span_eq_card D.independent]
  simp [PowerIndex, Fintype.card_sigma, n]

end JointExpansions.AN13.KnotData
