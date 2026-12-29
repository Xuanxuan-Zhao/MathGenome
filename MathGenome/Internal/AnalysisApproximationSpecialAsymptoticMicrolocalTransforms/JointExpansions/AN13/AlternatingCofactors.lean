import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.AlternatingCofactors
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HAAR_DEFINITION
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace JointExpansions.AN13
open Set Real
variable {K : Type*} [TopologicalSpace K] {V : Submodule ℝ C(K, ℝ)} {d : ℕ}
  (B : Module.Basis (Fin d) ℝ V)

private theorem det_nonzero (h : Haar V d) (x : Fin d → K) (hx : Function.Injective x) :
    evalDet B x ≠ 0 := by
  unfold evalDet
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  exact B.linearIndependent.map' (nodeEval V x) (LinearMap.ker_eq_bot.mpr (h x hx).1)

theorem signedMinor_relation (x : Fin (d+1) → K) (v : V) :
    ∑ i, signedMinor B x i * v.val (x i) = 0 := by
  have hz : (∑ i, signedMinor B x i • pointEval V (x i)) = 0 := by
    apply B.ext
    intro j
    let w : Fin (d+1) → V := Fin.cons (B j) (fun k => B k)
    let A := Matrix.of fun i k => (w k).val (x i)
    have he : A.det = 0 := by
      apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j)
      intro i
      simp [A, w]
    rw [Matrix.det_succ_column_zero] at he
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    have hm : A.submatrix i.succAbove Fin.succ =
        Matrix.of (fun k l => (B l).val (x (i.succAbove k))) := by
      ext k l
      simp [A, w]
    rw [hm, mul_right_comm]
    rfl
  simpa [LinearMap.sum_apply, pointEval] using DFunLike.congr_fun hz v

private theorem relation_iff (h : Haar V d) (x : Fin (d+1) → K) (hx : Function.Injective x)
    (hn : signedMinor B x 0 ≠ 0) (c : Fin (d+1) → ℝ) :
    (∀ v : V, ∑ i, c i * v.val (x i) = 0) ↔ ∃ r : ℝ, ∀ i, c i = r * signedMinor B x i := by
  constructor
  · intro hc
    let r := c 0 / signedMinor B x 0
    let z := fun i => c i - r * signedMinor B x i
    have h0 : z 0 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
    have hz (v : V) : ∑ i, z i * v.val (x i) = 0 := by
      simp only [z, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hc,
        signedMinor_relation, mul_zero, sub_zero]
    refine ⟨r, fun i => sub_eq_zero.mp (show z i = 0 from ?_)⟩
    cases i using Fin.cases with
    | zero => exact h0
    | succ j =>
      obtain ⟨v,hv⟩ := (h (x ∘ Fin.succ) (hx.comp (Fin.succ_injective d))).2
        (fun k => if k = j then 1 else 0)
      have hv' (k : Fin d) : v.val (x k.succ) = if k = j then 1 else 0 := congrFun hv k
      simpa [Fin.sum_univ_succ, h0, hv'] using hz v
  · rintro ⟨r, hr⟩ v
    simp only [hr, mul_assoc, ← Finset.mul_sum, signedMinor_relation, mul_zero]

variable {S : Set ℝ} (hS : Convex ℝ S) (q : S → K)
  (hq : Continuous q) (hi : Function.Injective q)

include hS hq hi in
private theorem no_crossing (h : Haar V d) (x y : Fin d → S)
    (hx : StrictMono x) (hy : StrictMono y)
    (hn : evalDet B (q ∘ x) < 0) (hp : 0 ≤ evalDet B (q ∘ y)) : False := by
  let z (t : Icc (0 : ℝ) 1) (i : Fin d) : S :=
    ⟨(1-t.val) * (x i).val + t.val * (y i).val,
      hS (x i).property (y i).property (sub_nonneg.mpr t.property.2) t.property.1
        (sub_add_cancel _ _)⟩
  have hz (t : Icc (0 : ℝ) 1) : StrictMono (z t) := by
    intro i j hij
    have hx' : (x i).val < (x j).val := hx hij
    have hy' : (y i).val < (y j).val := hy hij
    change (1-t.val) * (x i).val + t.val * (y i).val <
      (1-t.val) * (x j).val + t.val * (y j).val
    rcases t.property.2.eq_or_lt with ht | ht
    · simpa [ht] using hy'
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' (sub_pos.mpr ht))
      (mul_le_mul_of_nonneg_left hy'.le t.property.1)
  have hc : Continuous (fun t => evalDet B (q ∘ z t)) := by
    unfold evalDet
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    apply (B j).val.continuous.comp
    apply hq.comp
    exact Continuous.subtype_mk (by fun_prop) _
  let a : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let b : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have ha : z a = x := by funext i; apply Subtype.ext; simp [z, a]
  have hb : z b = y := by funext i; apply Subtype.ext; simp [z, b]
  obtain ⟨t, ht⟩ := intermediate_value_univ a b hc (show (0 : ℝ) ∈
      Icc (evalDet B (q ∘ z a)) (evalDet B (q ∘ z b)) by
        rw [ha, hb]; exact ⟨hn.le, hp⟩)
  exact det_nonzero B h _ (hi.comp (hz t).injective) ht

include hS hq hi in
theorem orderedCofactors_of_convex (h : Haar V d) : OrderedCofactors q B := by
  have hs : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x : Fin d → S, StrictMono x → 0 < ε * evalDet B (q ∘ x) := by
    by_cases hn : ∃ x : Fin d → S, StrictMono x ∧ evalDet B (q ∘ x) < 0
    · obtain ⟨x, hx, hn⟩ := hn
      refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
      rw [neg_one_mul, neg_pos]
      exact lt_of_not_ge (no_crossing B hS q hq hi h x y hx hy hn)
    refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    rw [one_mul]
    exact lt_of_le_of_ne (le_of_not_gt fun hneg => hn ⟨x, hx, hneg⟩)
      (det_nonzero B h _ (hi.comp hx.injective)).symm
  obtain ⟨ε, he, hs⟩ := hs
  refine ⟨ε, he, hs, fun x hx => ?_⟩
  have halt (i : Fin (d+1)) : 0 < ε * (-1 : ℝ) ^ i.val * signedMinor B (q ∘ x) i := by
    unfold signedMinor
    rw [← mul_assoc, mul_assoc ε, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
    exact hs (x ∘ i.succAbove) (hx.comp (Fin.strictMono_succAbove i))
  refine ⟨halt, relation_iff B h (q ∘ x) (hi.comp hx.injective) ?_⟩
  exact right_ne_zero_of_mul (halt 0).ne'

theorem intervalCofactors {a b : ℝ} (_hab : a < b)
    {V : Submodule ℝ C(Icc a b, ℝ)} {d : ℕ} (_hd : 1 ≤ d) (h : IsHaar V d)
    (B : Module.Basis (Fin d) ℝ V) : OrderedCofactors id B :=
  orderedCofactors_of_convex B (convex_Icc a b) id continuous_id Function.injective_id h

theorem circleCofactors {V : Submodule ℝ C(AddCircle (2 * π), ℝ)} {d : ℕ}
    (_hd : 1 ≤ d) (h : IsHaar V d) (B : Module.Basis (Fin d) ℝ V) :
    OrderedCofactors (fun t : Ico 0 (2 * π) => (t.val : AddCircle (2 * π))) B := by
  refine orderedCofactors_of_convex B (convex_Ico _ _) _
    ((AddCircle.continuous_mk' _).comp continuous_subtype_val) ?_ h
  intro x y he
  letI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  apply Subtype.ext
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * π) (a := 0)
    (by simpa using x.property) (by simpa using y.property)).mp he

end JointExpansions.AN13
