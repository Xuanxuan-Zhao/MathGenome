import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ChangeOfScale
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Down
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Factorization.Basic

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OperatorIdentities
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ops
open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.ChangeOfScale

open DownSpec OpsSpec QuantSpec OperatorIdentitiesSpec

noncomputable section

/-- The difference with step m, iterated r times along the residual index. -/
private def strideDifference (x : ℕ → ℂ) (m : ℕ) : ℕ → ℕ → ℂ
  | 0, k => x k
  | r + 1, k => strideDifference x m r k - strideDifference x m r (k + m)

private theorem strideDifference_sub (x y : ℕ → ℂ) (m r k : ℕ) :
    strideDifference (fun j => x j - y j) m r k =
      strideDifference x m r k - strideDifference y m r k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [strideDifference, ih]
    ring

private theorem strideDifference_sum (n m r k : ℕ) (x : ℕ → ℕ → ℂ) :
    strideDifference (fun j => ∑ i ∈ Finset.range n, x i j) m r k =
      ∑ i ∈ Finset.range n, strideDifference (x i) m r k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [strideDifference, ih, Finset.sum_sub_distrib]

private theorem strideDifference_shift (x : ℕ → ℂ) (m r k h : ℕ) :
    strideDifference (fun j => x (j + h)) m r k = strideDifference x m r (k + h) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [strideDifference, ih]
    rw [show k + m + h = k + h + m by omega]

private theorem sum_residual (x : ℕ → ℕ → ℂ)
    (hx : ∀ k j, x (k + 1) j = x k j - x k (j + 1)) (m k j : ℕ) :
    x k j - x (k + m) j = ∑ i ∈ Finset.range m, x (k + i) (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.add_succ, hx]
    ring

private theorem strideDifference_residual (x : ℕ → ℕ → ℂ)
    (hx : ∀ k j, x (k + 1) j = x k j - x k (j + 1)) (m r k j : ℕ) :
    strideDifference (fun i => x i j) m (r + 1) k =
      ∑ i ∈ Finset.range m, strideDifference (fun h => x h (j + 1)) m r (k + i) := by
  have h : (fun h => x h j - x (h + m) j) =
      (fun h => ∑ i ∈ Finset.range m, x (h + i) (j + 1)) :=
    funext fun h => sum_residual x hx m h j
  have he := congrArg (fun f => strideDifference f m r k) h
  simp only [strideDifference_sub, strideDifference_sum] at he
  rw [strideDifference_shift (x := fun i => x i j)] at he
  simp_rw [strideDifference_shift (x := fun i => x i (j + 1))] at he
  exact he

private theorem residual_bound (x : ℕ → ℕ → ℂ)
    (hx : ∀ k j, x (k + 1) j = x k j - x k (j + 1))
    (η : ℝ) (k j : ℕ) (h : ∀ i ≤ k, ‖x 0 (j + i)‖ ≤ η) :
    ‖x k j‖ ≤ 2 ^ k * η := by
  induction k generalizing j with
  | zero => simpa using h 0 (by omega)
  | succ k ih =>
    rw [hx]
    have h₁ := ih j (fun i hi => h i (by omega))
    have h₂ := ih (j + 1) (fun i hi => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by omega))
    have hnorm := norm_sub_le (x k j) (x k (j + 1))
    rw [pow_succ]
    linarith

private theorem strideDifference_bound (x : ℕ → ℕ → ℂ)
    (hx : ∀ k j, x (k + 1) j = x k j - x k (j + 1))
    (η : ℝ) (hη : 0 ≤ η) (m r k j : ℕ)
    (h : ∀ i ≤ k + r * m, ‖x 0 (j + r + i)‖ ≤ η) :
    ‖strideDifference (fun i => x i j) m r k‖ ≤
      (m : ℝ) ^ r * (2 : ℝ) ^ (k + r * m) * η := by
  induction r generalizing k j with
  | zero =>
    simpa [strideDifference] using residual_bound x hx η k j (by simpa using h)
  | succ r ih =>
    rw [strideDifference_residual x hx]
    calc
      _ ≤ ∑ i ∈ Finset.range m,
          ‖strideDifference (fun h => x h (j + 1)) m r (k + i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range m,
          (m : ℝ) ^ r * (2 : ℝ) ^ (k + (r + 1) * m) * η := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hik : k + i + r * m ≤ k + (r + 1) * m := by
          rw [Nat.succ_mul]
          omega
        calc
          _ ≤ (m : ℝ) ^ r * (2 : ℝ) ^ (k + i + r * m) * η :=
            ih (k + i) (j + 1) (fun d hd => by
              simpa only [Nat.add_assoc, Nat.add_comm 1 r] using h d (hd.trans hik))
          _ ≤ _ := by
            gcongr
            norm_num
      _ = _ := by simp [pow_succ]; ring

private theorem strideDifference_close (x : ℕ → ℂ) (m r k : ℕ) (ε : ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ r → ‖x (k + i * m)‖ ≤ ε) :
    ‖x k - strideDifference x m r k‖ ≤ ((2 : ℝ) ^ r - 1) * ε := by
  have hall : ∀ r k, (∀ i ≤ r, ‖x (k + i * m)‖ ≤ ε) →
      ‖strideDifference x m r k‖ ≤ (2 : ℝ) ^ r * ε := by
    intro r
    induction r with
    | zero => intro k hk; simpa [strideDifference] using hk 0 (by omega)
    | succ r ih =>
      intro k hk
      have h₁ := ih k (fun i hi => hk i (by omega))
      have h₂ := ih (k + m) (fun i hi => by
        simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm m (i * m)] using
          hk (i + 1) (by omega))
      have hnorm := norm_sub_le (strideDifference x m r k) (strideDifference x m r (k + m))
      rw [strideDifference, pow_succ]
      linarith
  induction r generalizing k with
  | zero => simp [strideDifference]
  | succ r ih =>
    have h₁ := ih k (fun i hi₁ hi₂ => h i hi₁ (by omega))
    have h₂ := hall r (k + m) (fun i hi => by
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm m (i * m)] using
        h (i + 1) (by omega) (by omega))
    have hnorm := norm_add_le (x k - strideDifference x m r k)
      (strideDifference x m r (k + m))
    rw [strideDifference, pow_succ]
    rw [show x k - (strideDifference x m r k - strideDifference x m r (k + m)) =
      x k - strideDifference x m r k + strideDifference x m r (k + m) by ring]
    linarith

/-- Averaging over m, while counting at most one multiple per fixed stride and
index, gives a common choice at which the finitely many residuals are small. -/
private theorem choose_residual_steps (e : ℕ → ℝ) (m r : ℕ) (hm : 0 < m)
    (he : ∀ k, 0 ≤ e k) (E : ℝ)
    (ht : ∑ k ∈ Finset.range (r * m + 1), e k ≤ E) :
    ∃ n, 0 < n ∧ n ≤ m ∧
      ∀ j, 1 ≤ j → j ≤ r → e (j * n) ≤ (r : ℝ) * E / m := by
  classical
  let f (n : ℕ) := ∑ j ∈ Finset.Icc 1 r, e (j * n)
  have hf : ∑ n ∈ Finset.Icc 1 m, f n ≤ (r : ℝ) * E := by
    simp only [f, Finset.sum_comm (s := Finset.Icc 1 m)]
    calc
      _ ≤ ∑ _j ∈ Finset.Icc 1 r, E := by
        apply Finset.sum_le_sum
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hj2 := (Finset.mem_Icc.mp hj).2
        let g : ℕ ↪ ℕ := ⟨fun n => j * n, fun a b hab => by
          exact Nat.eq_of_mul_eq_mul_left (by omega) hab⟩
        change (∑ n ∈ Finset.Icc 1 m, e (g n)) ≤ E
        rw [← Finset.sum_map (f := e) (e := g)]
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => he _)).trans ht
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk
        have hn2 := (Finset.mem_Icc.mp hn).2
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul hj2 hn2))
      _ = _ := by simp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra! hn
  have hgt : (∑ _n ∈ Finset.Icc 1 m, (r : ℝ) * E / m) <
      ∑ n ∈ Finset.Icc 1 m, f n := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    · intro n hmem
      have hmem' := Finset.mem_Icc.mp hmem
      obtain ⟨j, hj₁, hj₂, hj⟩ := hn n (by omega) hmem'.2
      exact hj.trans_le (Finset.single_le_sum (fun k _ => he (k * n))
        (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩))
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hgt
  have heq : (m : ℝ) * ((r : ℝ) * E / m) = (r : ℝ) * E := by field_simp
  linarith


private theorem residual_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v tv uv dv : H) (δ : ℝ)
    (ha : |(inner (𝕜 := ℂ) v tv).re - ‖uv‖ ^ 2| ≤ δ)
    (hn : |‖dv‖ ^ 2 - ‖uv‖ ^ 2| ≤ δ)
    (ht : ‖tv‖ ^ 2 ≤ ‖uv‖ ^ 2 + δ) :
    ‖v - tv‖ ^ 2 + ‖dv‖ ^ 2 ≤ ‖v‖ ^ 2 + 4 * δ := by
  have ha' := (abs_le.mp ha).1
  have hn' := (abs_le.mp hn).2
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖v‖ ^ 2 - 2 * (inner (𝕜 := ℂ) v tv).re + ‖tv‖ ^ 2 + ‖dv‖ ^ 2 ≤ _
  linarith

/-- The scalar part of amplification. The first column records residual
correlations and the zeroth row records correlations with ordinary powers.
Finite differences recover the zeroth entry from these two sets of data. -/
private theorem correlation_bounds (x : ℕ → ℕ → ℂ)
    (hx : ∀ k j, x (k + 1) j = x k j - x k (j + 1))
    (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (m r : ℕ) (hm : 0 < m)
    (E L η : ℝ) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (henergy : ∑ k ∈ Finset.range (r * m + 1), e k ≤ E)
    (hres : ∀ k ≤ r * m, ‖x k 0‖ ≤ L * Real.sqrt (e k))
    (hpow : ∀ j, r ≤ j → j ≤ r + r * m → ‖x 0 j‖ ≤ η) :
    ‖x 0 0‖ ≤ ((2 : ℝ) ^ r - 1) * (L * Real.sqrt ((r : ℝ) * E / m)) +
      (m : ℝ) ^ r * (2 : ℝ) ^ (r * m) * η := by
  obtain ⟨n, hn, hnm, hne⟩ := choose_residual_steps e m r hm he E henergy
  let B := strideDifference (fun k => x k 0) n r 0
  have hclose : ‖x 0 0 - B‖ ≤ (2 ^ r - 1) * (L * Real.sqrt ((r : ℝ) * E / m)) := by
    refine strideDifference_close (fun k => x k 0) n r 0 _ ?_
    intro j hj₁ hj₂
    simp only [zero_add]
    exact (hres _ (Nat.mul_le_mul hj₂ hnm)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hne j hj₁ hj₂)) hL)
  have hB : ‖B‖ ≤ (m : ℝ) ^ r * (2 : ℝ) ^ (r * m) * η := by
    have h := strideDifference_bound x hx η hη n r 0 0
    simp only [zero_add] at h
    refine (h (fun i hi => hpow (r + i) (by omega) ?_)).trans ?_
    · exact Nat.add_le_add_left (hi.trans (Nat.mul_le_mul_left _ hnm)) _
    · gcongr
      norm_num
  have htri := norm_add_le (x 0 0 - B) B
  rw [sub_add_cancel] at htri
  exact htri.trans (add_le_add hclose hB)


private def negateExpression (a : Expression) : Expression :=
  a.map fun (c, v) => (-c, v)

private theorem mem_negateExpression {a : Expression} {c : ℂ} {v : Representative}
    (h : (c, v) ∈ negateExpression a) : (-c, v) ∈ a := by
  obtain ⟨⟨d, b⟩, hd, hh⟩ := List.mem_map.mp h
  cases hh
  simpa using hd

private theorem evaluate_append (a b : Expression) :
    evaluate (a ++ b) = evaluate a + evaluate b := by
  simp [evaluate]

private theorem evaluate_negate (a : Expression) :
    evaluate (negateExpression a) = -evaluate a := by
  induction a with
  | nil => simp [negateExpression, evaluate]
  | cons x xs ih =>
    rcases x with ⟨c, v⟩
    simpa only [negateExpression, evaluate, List.map_cons, List.sum_cons, neg_smul, neg_add]
      using congrArg (fun b => -(c • v) + b) ih

private theorem cost_append (a b : Expression) : cost (a ++ b) = cost a + cost b := by
  simp [cost]

private theorem cost_negate (a : Expression) : cost (negateExpression a) = cost a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨c, v⟩
    simpa only [cost, negateExpression, List.map_cons, List.sum_cons, norm_neg]
      using congrArg (fun b => ‖c‖ + b) ih

private theorem applyTermwise_comp (S T : Representative → Representative) (a : Expression) :
    applyTermwise S (applyTermwise T a) = applyTermwise (S ∘ T) a := by
  simp [applyTermwise, List.map_map, Function.comp_def]

private theorem evaluate_linear (D : Representative →ₗ[ℂ] Representative) (a : Expression) :
    evaluate (applyTermwise D a) = D (evaluate a) := by
  induction a with
  | nil => simp [applyTermwise, evaluate]
  | cons x xs ih =>
    rcases x with ⟨c, v⟩
    simpa only [applyTermwise, evaluate, List.map_cons, List.sum_cons, map_add, map_smul]
      using congrArg (fun b => c • D v + b) ih

/-- The residual recursion is performed on formal lists, so T can apply a
nonlinear selection to each representative. -/
private def residualExpression (T : Representative → Representative) : ℕ → Expression → Expression
  | 0, a => a
  | k + 1, a => residualExpression T k a ++
      negateExpression (applyTermwise T (residualExpression T k a))

private theorem residualExpression_apply (T : Representative → Representative) (k : ℕ)
    (a : Expression) : applyTermwise T (residualExpression T k a) =
      residualExpression T k (applyTermwise T a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold residualExpression
    have happ (a b : Expression) : applyTermwise T (a ++ b) =
        applyTermwise T a ++ applyTermwise T b := List.map_append ..
    have hneg (a : Expression) : applyTermwise T (negateExpression a) =
        negateExpression (applyTermwise T a) := by
      simp [applyTermwise, negateExpression, List.map_map, Function.comp_def]
    rw [happ, hneg, ih]

private theorem residualExpression_eval (T : Representative → Representative) (k : ℕ)
    (a : Expression) : evaluate (residualExpression T (k + 1) a) =
      evaluate (residualExpression T k a) -
        evaluate (residualExpression T k (applyTermwise T a)) := by
  rw [residualExpression, evaluate_append, evaluate_negate, residualExpression_apply, sub_eq_add_neg]

private theorem residualExpression_cost (hc : costTermwiseStatement)
    (T : Representative → Representative) (k : ℕ) (a : Expression) :
    cost (residualExpression T k a) = (2 : ℝ) ^ k * cost a := by
  induction k with
  | zero => simp [residualExpression]
  | succ k ih =>
    rw [residualExpression, cost_append, cost_negate, hc T, ih, pow_succ]
    ring

private theorem residualExpression_mem (T : Representative → Representative)
    (k : ℕ) (a : Expression) (v : ℂ × Representative) (hv : v ∈ residualExpression T k a) :
    ∃ j ≤ k, ∃ z ∈ a, v.2 = T^[j] z.2 := by
  induction k generalizing v with
  | zero =>
    exact ⟨0, le_rfl, v, hv, rfl⟩
  | succ k ih =>
    rw [residualExpression, List.mem_append] at hv
    rcases hv with h | h
    · obtain ⟨j, hj, z, hz, heq⟩ := ih v h
      exact ⟨j, by omega, z, hz, heq⟩
    · rcases v with ⟨c, v⟩
      obtain ⟨⟨d, b⟩, hd, hdb⟩ := List.mem_map.mp (mem_negateExpression h)
      have hb : T b = v := congrArg Prod.snd hdb
      obtain ⟨j, hj, z, hz, heq⟩ := ih (d, b) hd
      refine ⟨j + 1, by omega, z, hz, ?_⟩
      simpa only [Function.iterate_succ_apply', ← heq] using hb.symm


private def sampleLinear (θ : ℝ) (W : ℤ → ℝ) : Representative →ₗ[ℂ] (ℝ × ℤ → ℂ) where
  toFun := weightedSample θ W
  map_add' a b := by
    funext x
    by_cases hx : 0 < x.1 ∧ x.2 ∈ (window θ x.1).integers <;>
      simp [weightedSample, hx, mul_add]
  map_smul' c a := by
    funext x
    by_cases hx : 0 < x.1 ∧ x.2 ∈ (window θ x.1).integers <;>
      simp [weightedSample, hx, mul_left_comm]

private def finiteSamples (θ : ℝ) (W : ℤ → ℝ) : Submodule ℂ Representative where
  carrier := {a | finiteNorm θ W a}
  zero_mem' := by
    exact ⟨fun _ => measurable_const, by
      change MemLp (sampleLinear θ W 0) 2 sampleMeasure
      rw [map_zero]
      exact MemLp.zero⟩
  add_mem' {a b} ha hb := by
    refine ⟨fun n => (ha.1 n).add (hb.1 n), ?_⟩
    change MemLp (sampleLinear θ W (a + b)) 2 sampleMeasure
    rw [map_add]
    exact ha.2.add hb.2
  smul_mem' c a ha := by
    refine ⟨fun n => (ha.1 n).const_smul c, ?_⟩
    change MemLp (sampleLinear θ W (c • a)) 2 sampleMeasure
    rw [map_smul]
    exact ha.2.const_smul c

private def toHilbert (θ : ℝ) (W : ℤ → ℝ) :
    finiteSamples θ W →ₗ[ℂ] Lp ℂ 2 sampleMeasure where
  toFun a := asL2 θ W a.val a.property
  map_add' a b := by
    have ha : MemLp (sampleLinear θ W a.val) 2 sampleMeasure := a.property.2
    have hb : MemLp (sampleLinear θ W b.val) 2 sampleMeasure := b.property.2
    change (a + b).property.2.toLp (sampleLinear θ W (a.val + b.val)) =
      ha.toLp _ + hb.toLp _
    simp only [map_add]
    exact MemLp.toLp_add ha hb
  map_smul' c a := by
    have ha : MemLp (sampleLinear θ W a.val) 2 sampleMeasure := a.property.2
    change (c • a).property.2.toLp (sampleLinear θ W (c • a.val)) = c • ha.toLp _
    simp only [map_smul]
    exact MemLp.toLp_const_smul c ha

private theorem finite_evaluate {θ : ℝ} {W : ℤ → ℝ} (a : Expression)
    (ha : ∀ v ∈ a, finiteNorm θ W v.2) : finiteNorm θ W (evaluate a) := by
  induction a with
  | nil => exact (finiteSamples θ W).zero_mem
  | cons x xs ih =>
    have h₁ := ha x List.mem_cons_self
    have h₂ := ih (fun v hv => ha v (List.mem_cons_of_mem x hv))
    exact (finiteSamples θ W).add_mem ((finiteSamples θ W).smul_mem x.1 h₁) h₂

private theorem norm_sub_of_finite {θ : ℝ} {W : ℤ → ℝ} (hθ : 0 < θ)
    (hW : ∀ n > 0, 0 ≤ W n) (a b : finiteSamples θ W) :
    sampleNorm θ W (a.val - b.val) = ‖toHilbert θ W a - toHilbert θ W b‖ := by
  rw [← map_sub]
  exact Down.normL2 θ W (a.val - b.val) (a - b).property hθ hW

private theorem sample_correlation {θ : ℝ} {W : ℤ → ℝ} (hθ : 0 < θ)
    (hW : ∀ n > 0, 0 ≤ W n) (a b : finiteSamples θ W) :
    ‖pairing θ W a.val b.val‖ ≤ sampleNorm θ W a.val * sampleNorm θ W b.val := by
  rw [Down.pairingL2 θ W a.val b.val a.property b.property hθ hW,
    Down.normL2 θ W a.val a.property hθ hW, Down.normL2 θ W b.val b.property hθ hW,
    mul_comm]
  exact norm_inner_le_norm _ _

private theorem operator_energy {θ : ℝ} {W : ℤ → ℝ} (hθ : 0 < θ)
    (hW : ∀ n > 0, 0 ≤ W n) (v tv uv dv : finiteSamples θ W) (δ : ℝ)
    (ha : ‖pairing θ W v.val tv.val - pairing θ W uv.val uv.val‖ ≤ δ)
    (hn : ‖pairing θ W dv.val dv.val - pairing θ W uv.val uv.val‖ ≤ δ)
    (ht : sampleNorm θ W tv.val ^ 2 ≤ sampleNorm θ W uv.val ^ 2 + δ) :
    sampleNorm θ W (v.val - tv.val) ^ 2 + sampleNorm θ W dv.val ^ 2 ≤
      sampleNorm θ W v.val ^ 2 + 4 * δ := by
  rw [norm_sub_of_finite hθ hW, Down.normL2 θ W dv.val dv.property hθ hW,
    Down.normL2 θ W v.val v.property hθ hW]
  refine residual_energy (toHilbert θ W v) (toHilbert θ W tv)
    (toHilbert θ W uv) (toHilbert θ W dv) δ ?_ ?_ ?_
  · rw [Down.pairingL2 θ W v.val tv.val v.property tv.property hθ hW,
      Down.pairingL2 θ W uv.val uv.val uv.property uv.property hθ hW,
      inner_self_eq_norm_sq_to_K] at ha
    have hr := (Complex.abs_re_le_norm _).trans ha
    rw [Complex.sub_re] at hr
    change |(inner (𝕜 := ℂ) (toHilbert θ W tv) (toHilbert θ W v)).re -
      ((‖toHilbert θ W uv‖ : ℂ) ^ 2).re| ≤ δ at hr
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hr
    rw [← inner_conj_symm (𝕜 := ℂ) (toHilbert θ W v) (toHilbert θ W tv), Complex.conj_re]
    exact hr
  · rw [Down.pairingL2 θ W dv.val dv.val dv.property dv.property hθ hW,
      Down.pairingL2 θ W uv.val uv.val uv.property uv.property hθ hW,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hn
    have hr := (Complex.abs_re_le_norm _).trans hn
    rw [Complex.sub_re] at hr
    change |((‖toHilbert θ W dv‖ : ℂ) ^ 2).re -
      ((‖toHilbert θ W uv‖ : ℂ) ^ 2).re| ≤ δ at hr
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hr
  · exact (Down.normL2 θ W tv.val tv.property hθ hW ▸
      Down.normL2 θ W uv.val uv.property hθ hW ▸ ht)


private def ascend (U : ℕ → Representative → Representative) (j : ℕ) :
    ℕ → Representative → Representative
  | 0, a => a
  | r + 1, a => U (j + r) (ascend U j r a)

private theorem ascend_first (U : ℕ → Representative → Representative)
    (j r : ℕ) (a : Representative) :
    ascend U j (r + 1) a = ascend U (j + 1) r (U j a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change U (j + (r + 1)) (ascend U j (r + 1) a) =
      U (j + 1 + r) (ascend U (j + 1) r (U j a))
    rw [ih, show j + (r + 1) = j + 1 + r by omega]

/-- A representative at the end of a legal path, together with the path
length and current level. This is used to apply the same estimates to both
words during a commutation. -/
private def Reachable (D : Representative → Representative)
    (U : ℕ → Representative → Representative) (J : ℕ) (a : Representative)
    (n j : ℕ) (b : Representative) : Prop :=
  ∃ w : List Bool, w.length = n ∧ FollowsLevels J 1 w j ∧ applyWord D U 1 w a = b

private theorem follows_append (J i j k : ℕ) (v w : List Bool)
    (h₁ : FollowsLevels J i v j) (h₂ : FollowsLevels J j w k) :
    FollowsLevels J i (v ++ w) k := by
  induction h₁ with
  | nil => exact h₂
  | up hlo hhi _ ih => exact FollowsLevels.up hlo hhi (ih h₂)
  | down hhi _ ih => exact FollowsLevels.down hhi (ih h₂)

private theorem word_append {J i j : ℕ} {w : List Bool} (D : Representative → Representative)
    (U : ℕ → Representative → Representative) (a : Representative)
    (h : FollowsLevels J i w j) (v : List Bool) :
    applyWord D U i (w ++ v) a = applyWord D U j v (applyWord D U i w a) := by
  induction h generalizing a with
  | nil => rfl
  | up _ _ _ ih => exact ih _
  | down _ _ ih => simpa [applyWord] using ih (D a)

private theorem reachable_up {D U J a n j b} (h : Reachable D U J a n j b)
    (hj : 1 ≤ j) (hJ : j + 1 ≤ J) : Reachable D U J a (n + 1) (j + 1) (U j b) := by
  obtain ⟨w, hn, hw, rfl⟩ := h
  exact ⟨w ++ [true], by simp [hn], follows_append _ _ _ _ _ _ hw
    (FollowsLevels.up hj hJ (FollowsLevels.nil _)), word_append D U a hw [true]⟩

private theorem reachable_down {D U J a n j b} (h : Reachable D U J a n (j + 1) b)
    (hJ : j + 1 ≤ J) : Reachable D U J a (n + 1) j (D b) := by
  obtain ⟨w, hn, hw, rfl⟩ := h
  refine ⟨w ++ [false], by simp [hn], follows_append _ _ _ _ _ _ hw
    (FollowsLevels.down hJ (FollowsLevels.nil _)), ?_⟩
  simpa [applyWord] using word_append D U a hw [false]

private theorem reachable_ascend {D U J a n j b} (h : Reachable D U J a n j b)
    (r : ℕ) (hj : 1 ≤ j) (hJ : j + r ≤ J) :
    Reachable D U J a (n + r) (j + r) (ascend U j r b) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have := reachable_up (ih (by omega)) (by omega : 1 ≤ j + r)
      (by omega : j + r + 1 ≤ J)
    simpa only [Nat.add_assoc, ascend] using this

private theorem reachable_descend {D U J a n j b} (r : ℕ)
    (h : Reachable D U J a n (j + r) b) (hJ : j + r ≤ J) :
    Reachable D U J a (n + r) j (D^[r] b) := by
  induction r generalizing n b with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    simpa only [Nat.add_right_comm n 1 r, Nat.add_assoc] using ih (reachable_down h hJ) (by omega)

private theorem reachable_roundTrips {D U J a n b} (h : Reachable D U J a n 1 b)
    (hJ : 2 ≤ J) (m : ℕ) :
    Reachable D U J a (n + 2 * m) 1 ((D ∘ U 1)^[m] b) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply]
    simpa only [Nat.mul_succ, Nat.add_assoc] using
      reachable_down (reachable_up ih (by omega) hJ) hJ

private structure WordEstimates (D : Representative → Representative)
    (U : ℕ → Representative → Representative) (J N : ℕ) (a : Representative)
    (ρ : Representative → Representative → ℝ) (τ : ℝ) : Prop where
  zero : ∀ b, ρ b b = 0
  triangle : ∀ {n j b c d}, n ≤ N → Reachable D U J a n j b →
    Reachable D U J a n j c → Reachable D U J a n j d → ρ b d ≤ ρ b c + ρ c d
  up : ∀ {n j b c}, n + 1 ≤ N → 1 ≤ j → j + 1 ≤ J →
    Reachable D U J a n j b → Reachable D U J a n j c →
    ρ (U j b) (U j c) ≤ ρ b c + τ
  down : ∀ {n j b c}, n + 1 ≤ N → j + 1 ≤ J →
    Reachable D U J a n (j + 1) b → Reachable D U J a n (j + 1) c →
    ρ (D b) (D c) ≤ ρ b c + τ
  commute : ∀ {n j b}, n + 2 ≤ N → 1 ≤ j → j + 2 ≤ J →
    Reachable D U J a n (j + 1) b →
    ρ (U j (D b)) (D (U (j + 1) b)) ≤ τ

private theorem descend_distance {D U J N a ρ τ} (H : WordEstimates D U J N a ρ τ)
    (r : ℕ) {n j b c} (hn : n + r ≤ N) (hJ : j + r ≤ J)
    (hb : Reachable D U J a n (j + r) b) (hc : Reachable D U J a n (j + r) c) :
    ρ (D^[r] b) (D^[r] c) ≤ ρ b c + (r : ℝ) * τ := by
  induction r generalizing n b c with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h₁ := H.down (by omega) hJ hb hc
    have h₂ := ih (by omega) (by omega) (reachable_down hb hJ) (reachable_down hc hJ)
    rw [Nat.cast_succ]
    linarith

private theorem ascend_down_distance {D U J N a ρ τ} (H : WordEstimates D U J N a ρ τ)
    {n j b} (r : ℕ) (hj : 1 ≤ j) (hJ : j + 1 + r ≤ J) (hn : n + r + 1 ≤ N)
    (hb : Reachable D U J a n (j + 1) b) :
    ρ (ascend U j r (D b)) (D (ascend U (j + 1) r b)) ≤ (2 : ℝ) * r * τ := by
  induction r with
  | zero => simp [ascend, H.zero]
  | succ r ih =>
    have hJ' : j + 1 + r ≤ J := by omega
    have hn' : n + r + 1 ≤ N := by omega
    have h1 := reachable_ascend (reachable_down hb (by omega)) r hj (by omega)
    have h2 := reachable_ascend hb r (by omega) hJ'
    have he : j + 1 + r = (j + r) + 1 := by omega
    rw [he] at h2
    have hu : ρ (U (j + r) (ascend U j r (D b)))
        (U (j + r) (D (ascend U (j + 1) r b))) ≤ 2 * (r : ℝ) * τ + τ :=
      (H.up (by omega) (by omega) (by omega) h1
        (by simpa only [Nat.add_right_comm n 1 r] using reachable_down h2 (by omega))).trans
        (add_le_add_left (ih hJ' hn') τ)
    have hd := H.commute (by omega) (by omega) (by omega) h2
    have hA := reachable_up h1 (by omega) (by omega)
    have hB := reachable_up (reachable_down h2 (by omega)) (by omega) (by omega)
    have hC := reachable_down (reachable_up h2 (by omega) (by omega)) (by omega)
    have ht := H.triangle (by omega) hA
      (by simpa only [Nat.add_right_comm n 1 r] using hB)
      (by simpa only [Nat.add_right_comm n 1 r] using hC)
    change ρ (U (j + r) (ascend U j r (D b)))
      (D (U (j + 1 + r) (ascend U (j + 1) r b))) ≤ _
    rw [he, Nat.cast_succ]
    linarith

private theorem roundTrips_distance {D U J N a ρ τ} (H : WordEstimates D U J N a ρ τ)
    (hτ : 0 ≤ τ) {n b} (r : ℕ) (hJ : 1 + r ≤ J) (hn : n + 2 * r ≤ N)
    (hb : Reachable D U J a n 1 b) :
    ρ ((D ∘ U 1)^[r] b) (D^[r] (ascend U 1 r b)) ≤ 3 * (r : ℝ) ^ 2 * τ := by
  induction r generalizing n b with
  | zero => simp [ascend, H.zero]
  | succ r ih =>
    have hU := reachable_up hb (by omega) (by omega : 1 + 1 ≤ J)
    have hT := reachable_down hU (by omega)
    have h₁ := ih (by omega) (by omega) hT
    have h₂ := ascend_down_distance H r (by omega : 1 ≤ 1) (by omega)
      (by omega) hU
    have hTD := reachable_ascend hT r (by omega) (by omega)
    have hU' := reachable_ascend hU r (by omega) (by omega : (1 + 1) + r ≤ J)
    rw [show (1 + 1) + r = (1 + r) + 1 by omega] at hU'
    have hUD := reachable_down hU' (by omega : (1 + r) + 1 ≤ J)
    have h₃ := descend_distance H r (by omega) (by omega) hTD
      (by simpa only [Nat.add_right_comm (n + 1) 1 r] using hUD)
    have hRT := reachable_roundTrips hT (by omega) r
    have hA := reachable_descend r hTD (by omega)
    have hB := reachable_descend r
      (by simpa only [Nat.add_right_comm (n + 1) 1 r] using hUD) (by omega)
    have ht := H.triangle (by omega) hRT
      (by convert hA using 1; omega) (by convert hB using 1; omega)
    rw [Function.iterate_succ_apply, ascend_first, Function.iterate_succ_apply]
    change ρ ((D ∘ U 1)^[r] (D (U 1 b)))
      (D^[r] (D (ascend U (1 + 1) r (U 1 b)))) ≤ _
    rw [Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hτ]


private theorem levelScale_positive {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (j : ℕ) :
    0 < levelScale Y P j := by
  cases j with
  | zero => exact div_pos hY hP
  | succ j => exact mul_pos hY (pow_pos hP _)

private theorem unit_widen {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {θ Y P A B A' B' : ℝ} {j : ℕ} {a : Representative}
    (ha : isUnitTest F θ Y P j A B a) (hY : 0 < Y) (hP : 0 < P)
    (hA : A' ≤ A) (hB : B ≤ B') : isUnitTest F θ Y P j A' B' a := by
  refine ⟨ha.1, ?_, ha.2.2⟩
  intro y hy
  have hz := (levelScale_positive hY hP j).le
  exact ha.2.1 y (fun hy' => hy
    ⟨(mul_le_mul_of_nonneg_right hA hz).trans hy'.1,
      hy'.2.trans (mul_le_mul_of_nonneg_right hB hz)⟩)

private theorem range_positive {Y P A B : ℝ} (hY : 0 < Y) (hP : 0 < P)
    (hA : 0 < A) (j : ℕ) : locationRange (levelScale Y P j) A B ⊆ Set.Ioi 0 :=
  fun _ hy => (mul_pos hA (levelScale_positive hY hP j)).trans_le hy.1

private theorem unit_down_at_zero {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ} {t θ Y P A B : ℝ}
    {primes : Finset ℕ} {ν : ℕ → ℝ} {α : ℕ → ℂ} {a : Representative}
    (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hb : bandLaw t P primes ν)
    (hα : ∀ p ∈ primes, ‖α p‖ ≤ 1) (ha : isUnitTest F θ Y P 1 A B a) :
    isUnitTest F θ Y P 0 (A / (1 + bandWidth t)) B (down primes ν α a) := by
  have hscale : levelScale (Y / P) P 2 = levelScale Y P 1 := by
    simp [levelScale, div_mul_cancel₀ _ hP.ne']
  have hi : isUnitTest F θ (Y / P) P 2 A B a := by
    simpa only [isUnitTest, hscale] using ha
  have ho := Down.unitDown F t θ (Y / P) P A B 1 primes ν α a (div_pos hY hP)
    hP hA le_rfl hb hα hi
  simpa [isUnitTest, levelScale] using ho

private theorem termwise_unit_finite {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (basis : AdaptedIntegralBasis M d)
    {F : M.Quotient → ℂ} (hF : AtomSpec.IsFixedObservable basis F)
    {θ Y P A B : ℝ} {j : ℕ} {W : ℤ → ℝ}
    (hθ : 0 < θ) (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (a : Expression)
    (ha : ∀ v ∈ a, isUnitTest F θ Y P j A B v.2) :
    finiteNorm θ W (evaluate a) :=
  finite_evaluate a fun v hv => Down.unitFiniteNorm basis F θ Y P A B j W v.2
    hF hθ hY hP hA (ha v hv)


private theorem divisor_prefix (d N : ℕ) : (∑ n ∈ Finset.Ioc 0 N,
    (if d ∣ n then (d : ℝ) else 0)) ≤ N := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  exact_mod_cast Nat.div_mul_le_self N d

private theorem previousWeight_prefix (old : Option (Finset ℕ × (ℕ → ℝ)))
    (h : ∀ p μ, old = some (p, μ) → IsProbabilityWeight p μ) :
    (∀ n, 0 ≤ previousWeight old n) ∧
    ∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, previousWeight old n ≤ (N : ℝ) := by
  rcases old with _ | ⟨p, μ⟩
  · simp [Quant.previous_weight_formula.1]
  have hp := h p μ rfl
  simp_rw [Quant.previous_weight_formula.2]
  constructor
  · intro n
    exact Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb =>
      mul_nonneg (mul_nonneg (hp.1 a ha) (hp.1 b hb))
        (by split <;> positivity)))
  · intro N
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ p, ∑ b ∈ p, (μ a * μ b) * ∑ n ∈ Finset.Ioc 0 N,
          (if a * b ∣ n then ((a * b : ℕ) : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ a ∈ p, ∑ b ∈ p, μ a * μ b * (N : ℝ) := by
        gcongr with a ha b hb
        · exact mul_nonneg (hp.1 a ha) (hp.1 b hb)
        · exact divisor_prefix _ _
      _ = _ := by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]

private theorem previousGrid_prefix (old : Option (Finset ℕ × (ℕ → ℝ)))
    (h : ∀ p μ, old = some (p, μ) → IsProbabilityWeight p μ) (N : ℕ) :
    (∀ n, 0 ≤ PairingSpec.previousGridWeight old n) ∧
    (∑ n ∈ (Finset.Ioc (0 : ℤ) (N : ℤ)), PairingSpec.previousGridWeight old n) ≤ N := by
  have hprev := previousWeight_prefix old h
  refine ⟨fun n => hprev.1 n.natAbs, ?_⟩
  have heq : (Finset.Ioc 0 N).map Nat.castEmbedding = Finset.Ioc (0 : ℤ) (N : ℤ) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_map, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨k, ⟨hk, hkN⟩, rfl⟩
      exact_mod_cast And.intro hk hkN
    · rintro ⟨hn, hnN⟩
      refine ⟨n.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hn.le⟩
      · omega
      · exact Int.toNat_le.mpr hnN
  rw [← heq, Finset.sum_map]
  simpa [PairingSpec.previousGridWeight] using hprev.2 N

private theorem locationMeasure_bound (a b c d : ℝ) (ha : 0 < a)
    (E : Set ℝ) (hE : MeasurableSet E) (h₁ : E ⊆ Set.Icc a b)
    (h₂ : E ⊆ Set.Icc c d) :
    locationMeasure E ≤ ENNReal.ofReal (a⁻¹ * max (d - c) 0) := by
  unfold locationMeasure
  rw [withDensity_apply _ hE]
  calc
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal a⁻¹ ∂volume := by
      apply setLIntegral_mono' hE
      intro y hy
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ ha (h₁ hy).1)
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      gcongr
      have hv : volume (Set.Icc c d) = ENNReal.ofReal (max (d - c) 0) := by simp
      rw [← hv]
      exact measure_mono h₂

private theorem unit_norm_bound {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (basis : AdaptedIntegralBasis M d)
    {F : M.Quotient → ℂ} (hF : AtomSpec.IsFixedObservable basis F)
    {θ Y P A B : ℝ} {W : ℤ → ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hAB : A ≤ B)
    (hW : ∀ n, 0 ≤ W n)
    (hprefix : ∀ N : ℕ, (∑ n ∈ Finset.Ioc (0 : ℤ) (N : ℤ), W n) ≤ N)
    {a : Representative} (ha : isUnitTest F θ Y P 1 A B a) :
    sampleNorm θ W a ^ 2 ≤ 2 * B ^ 2 / A ^ 2 := by
  classical
  have hB := hA.trans_le hAB
  let S := Set.Icc (A * Y) (B * Y)
  let N := ⌊2 * B * Y⌋₊
  let I := Finset.Ioc (0 : ℤ) (N : ℤ)
  let E (n : ℤ) := S ∩ Set.Icc ((n : ℝ) - θ * (B * Y)) n
  let g (n : ℤ) : ℝ → ℝ := (E n).indicator (fun _ => W n / (θ * (A * Y)))
  let f := fun y => (pairingIntegrand θ W a a y).re
  let μ := locationMeasure.restrict (Set.Ioi (0 : ℝ))
  have hE (n : ℤ) : MeasurableSet (E n) := measurableSet_Icc.inter measurableSet_Icc
  have hAY := mul_pos hA hY
  have hD := mul_pos hθ hAY
  have hf : Integrable f μ :=
    ((Down.finiteNormIff θ W a hθ fun n _ => hW n).mp
      (Down.unitFiniteNorm basis F θ Y P A B 1 W a hF hθ hY hP hA ha)).2
  have hmeasure (n : ℤ) : μ (E n) ≤ ENNReal.ofReal ((A * Y)⁻¹ * (θ * (B * Y))) := by
    refine (Measure.restrict_le_self (s := Set.Ioi (0 : ℝ)) (μ := locationMeasure) (E n)).trans ?_
    have h := locationMeasure_bound (A * Y) (B * Y) ((n : ℝ) - θ * (B * Y)) n
      hAY (E n) (hE n) Set.inter_subset_left Set.inter_subset_right
    simpa only [sub_sub_cancel, max_eq_left (mul_nonneg hθ.le (mul_pos hB hY).le)] using h
  have hg (n : ℤ) : Integrable (g n) μ :=
    (integrableOn_const ((hmeasure n).trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator (hE n)
  have hcoord (y : ℝ) (hy : 0 < y) (n : ℤ) (hn : n ∈ (window θ y).integers) :
      ‖a y n‖ ≤ 1 :=
    Atoms.closedAtomHullUnitBound basis F (window θ y) hF
      (sampleOn (window θ y) (a y)) (ha.2.2 y hy) ⟨n, hn⟩
  have hexp (y : ℝ) : pairingIntegrand θ W a a y =
      ((∑ n ∈ (window θ y).integers, W n * ‖a y n‖ ^ 2) / (θ * y) : ℝ) := by
    simp only [pairingIntegrand, ShortInterval.average, window, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    rw [show conjugate (a y n) = starRingEnd ℂ (a y n) from rfl,
      Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
  have hdom : f ≤ᵐ[μ] fun y => ∑ n ∈ I, g n y := by
    filter_upwards [ae_restrict_mem (μ := locationMeasure) measurableSet_Ioi] with y hy
    change 0 < y at hy
    by_cases hyS : y ∈ S
    · have hm (n : ℤ) (hn : n ∈ (window θ y).integers) :
          n ∈ I ∧ y ∈ E n := by
        have hn' := (mem_integers (window θ y) n).mp hn
        change y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ * y at hn'
        have hyB := hyS.2
        have hl := mul_le_mul_of_nonneg_left hyB hθ.le
        have hu := mul_le_mul_of_nonneg_right hθ₁ hy.le
        have hnN : (n : ℝ) ≤ 2 * B * Y := by nlinarith only [hn'.2, hyB, hu]
        refine ⟨Finset.mem_Ioc.mpr ⟨by exact_mod_cast hy.trans hn'.1, ?_⟩,
          ⟨hyS, ⟨by linarith only [hn'.2, hl], hn'.1.le⟩⟩⟩
        have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (hy.trans hn'.1).le
        rw [← Int.toNat_of_nonneg hn0]
        have heq : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
        have hnle : n.toNat ≤ N := Nat.le_floor (heq.symm ▸ hnN)
        exact_mod_cast hnle
      change (pairingIntegrand θ W a a y).re ≤ _
      rw [hexp, Complex.ofReal_re, Finset.sum_div]
      calc
        _ ≤ ∑ n ∈ (window θ y).integers, g n y := by
          apply Finset.sum_le_sum
          intro n hn
          change _ ≤ (E n).indicator (fun _ => W n / (θ * (A * Y))) y
          rw [Set.indicator_of_mem (hm n hn).2]
          refine (div_le_div_of_nonneg_right ?_ (mul_pos hθ hy).le).trans
            (div_le_div_of_nonneg_left (hW n) hD (mul_le_mul_of_nonneg_left hyS.1 hθ.le))
          have hbound := hcoord y hy n hn
          have hn' := norm_nonneg (a y n)
          nlinarith [mul_nonneg (hW n) (sub_nonneg.mpr
            (pow_le_one₀ hn' hbound (n := 2)))]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (hm n hn).1)
          (fun n _ _ => Set.indicator_nonneg (fun _ _ => div_nonneg (hW n) hD.le) y)
    · have hz : ∀ n ∈ (window θ y).integers, a y n = 0 :=
        ha.2.1 y (by simpa [S, locationRange, levelScale] using hyS)
      have hzero : f y = 0 := by
        simp only [f, hexp, Complex.ofReal_re]
        rw [Finset.sum_eq_zero (fun n hn => by simp [hz n hn]), zero_div]
      rw [hzero]
      exact Finset.sum_nonneg (fun n _ =>
        Set.indicator_nonneg (fun _ _ => div_nonneg (hW n) hD.le) y)
  have hInt : ∫ y, f y ∂μ ≤ 2 * B ^ 2 / A ^ 2 := calc
    _ ≤ ∫ y, ∑ n ∈ I, g n y ∂μ := integral_mono_ae hf (integrable_finsetSum _ (fun n _ => hg n)) hdom
    _ = ∑ n ∈ I, μ.real (E n) * (W n / (θ * (A * Y))) := by
      rw [integral_finsetSum _ (fun n _ => hg n)]
      simp only [g, integral_indicator (hE _), setIntegral_const, smul_eq_mul]
    _ ≤ ∑ n ∈ I, (B / (A ^ 2 * Y)) * W n := by
      apply Finset.sum_le_sum
      intro n _
      have hμ := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hmeasure n)
      rw [ENNReal.toReal_ofReal (by positivity)] at hμ
      refine (mul_le_mul_of_nonneg_right hμ (div_nonneg (hW n) hD.le)).trans_eq ?_
      field_simp
    _ ≤ 2 * B ^ 2 / A ^ 2 := by
      rw [← Finset.mul_sum]
      have hN := Nat.floor_le (show 0 ≤ 2 * B * Y by positivity)
      refine (mul_le_mul_of_nonneg_left ((hprefix N).trans hN) (by positivity)).trans_eq ?_
      field_simp
  have hre : (pairing θ W a a).re = ∫ y, f y ∂μ := by
    unfold pairing
    simp_rw [hexp]
    calc
      _ = (∫ y, (((∑ n ∈ (window θ y).integers, W n * ‖a y n‖ ^ 2) / (θ * y)) : ℝ) ∂μ) := by
        exact congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (μ := μ))
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [f, hexp, Complex.ofReal_re]
  have hnonneg : 0 ≤ ∫ y, f y ∂μ := by
    apply integral_nonneg
    intro y
    by_cases hy : 0 ≤ y
    · simp only [f, hexp, Complex.ofReal_re]
      exact div_nonneg (Finset.sum_nonneg (fun n _ => mul_nonneg (hW n) (sq_nonneg _)))
        (mul_nonneg hθ.le hy)
    · have hempty : (window θ y).integers = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have hh := (mem_integers _ _).mp hn
        change y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ * y at hh
        nlinarith [mul_neg_of_pos_of_neg hθ (lt_of_not_ge hy)]
      simp [f, hexp, hempty]
  rw [sampleNorm, hre, Real.sq_sqrt hnonneg]
  exact hInt


private theorem pairing_sub_right {θ : ℝ} {W : ℤ → ℝ}
    (hθ : 0 < θ) (hW : ∀ n > 0, 0 ≤ W n) (f b c : finiteSamples θ W) :
    pairing θ W f.val (b.val - c.val) = pairing θ W f.val b.val - pairing θ W f.val c.val := by
  change pairing θ W f.val (b - c).val = _
  rw [Down.pairingL2 θ W f.val _ f.property (b - c).property hθ hW,
    Down.pairingL2 θ W f.val b.val f.property b.property hθ hW,
    Down.pairingL2 θ W f.val c.val f.property c.property hθ hW]
  change inner (𝕜 := ℂ) (toHilbert θ W (b - c)) (toHilbert θ W f) =
    inner (𝕜 := ℂ) (toHilbert θ W b) (toHilbert θ W f) -
    inner (𝕜 := ℂ) (toHilbert θ W c) (toHilbert θ W f)
  rw [map_sub, inner_sub_left]

private theorem correlation_change {θ : ℝ} {W : ℤ → ℝ}
    (hθ : 0 < θ) (hW : ∀ n > 0, 0 ≤ W n) (f b c : finiteSamples θ W) :
    ‖pairing θ W f.val b.val‖ ≤ ‖pairing θ W f.val c.val‖ +
      sampleNorm θ W f.val * sampleNorm θ W (b.val - c.val) := by
  have h := norm_sub_norm_le (pairing θ W f.val b.val) (pairing θ W f.val c.val)
  rw [← pairing_sub_right hθ hW f b c] at h
  exact (sub_le_iff_le_add.mp (h.trans (sample_correlation hθ hW f (b - c)))).trans_eq (add_comm _ _)

private theorem norm_growth {a b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (h : a ^ 2 ≤ b ^ 2 + δ) : a ≤ b + Real.sqrt δ := by
  nlinarith [Real.sq_sqrt hδ, Real.sqrt_nonneg δ, mul_nonneg hb (Real.sqrt_nonneg δ)]

private structure ApproximateOn (θ : ℝ) (W : ℤ → ℝ) (D : Representative → Representative)
    (U : ℕ → Representative → Representative) (J : ℕ)
    (test : ℕ → Expression → Prop) (δ : ℝ) : Prop where
  all : ∀ j, 1 ≤ j → j ≤ J → ∀ a, test j a →
    (∀ c, test (j + 1) c →
      ‖expressionPairing θ W a (applyTermwise D c) -
        expressionPairing θ W (applyTermwise (U j) a) c‖ ≤ δ) ∧
    (∀ b, test j b →
      ‖expressionPairing θ W (applyTermwise D a) (applyTermwise D b) -
        expressionPairing θ W (applyTermwise (U j) a) (applyTermwise (U j) b)‖ ≤ δ) ∧
    expressionNorm θ W (applyTermwise D a) ^ 2 ≤ expressionNorm θ W a ^ 2 + δ ∧
    expressionNorm θ W (applyTermwise (U j) a) ^ 2 ≤ expressionNorm θ W a ^ 2 + δ ∧
    (2 ≤ j → sampleNorm θ W
      (evaluate (applyTermwise (U (j - 1)) (applyTermwise D a)) -
        evaluate (applyTermwise D (applyTermwise (U j) a))) ≤ δ)

private theorem word_estimates_of_approximate {θ : ℝ} {W : ℤ → ℝ}
    (hθ : 0 < θ) (hW : ∀ n > 0, 0 ≤ W n)
    (D : Representative →ₗ[ℂ] Representative) (U : ℕ → Representative → Representative)
    (J N : ℕ) (a : Representative) (test : ℕ → Expression → Prop) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (H : ApproximateOn θ W D U J test δ)
    (hf : ∀ {n j b}, n ≤ N → Reachable D U J a n j b → finiteNorm θ W b)
    (hsingle : ∀ {n j b}, n ≤ N → 0 < j → Reachable D U J a n j b → test j [(1, b)])
    (hpair : ∀ {n j b c}, n ≤ N → 0 < j → Reachable D U J a n j b →
      Reachable D U J a n j c → test j [(1, b), (-1, c)]) :
    WordEstimates D U J N a (fun b c => sampleNorm θ W (b - c)) (Real.sqrt δ) := by
  constructor
  · intro b
    simp [sampleNorm, pairing, pairingIntegrand, ShortInterval.average]
  · intro n j b c d hn hb hc hd
    let b' : finiteSamples θ W := ⟨b, hf hn hb⟩
    let c' : finiteSamples θ W := ⟨c, hf hn hc⟩
    let d' : finiteSamples θ W := ⟨d, hf hn hd⟩
    change sampleNorm θ W (b'.val - d'.val) ≤
      sampleNorm θ W (b'.val - c'.val) + sampleNorm θ W (c'.val - d'.val)
    simp only [norm_sub_of_finite hθ hW]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · intro n j b c hn hj hJ hb hc
    have hh := (H.all j hj (by omega) _ (hpair (by omega) (by omega) hb hc)).2.2.2.1
    exact norm_growth (Real.sqrt_nonneg _) hδ
      (by simpa [evaluate, applyTermwise, expressionNorm, sub_eq_add_neg] using hh)
  · intro n j b c hn hJ hb hc
    have hh := (H.all (j + 1) (by omega) hJ _ (hpair (by omega) (by omega) hb hc)).2.2.1
    exact norm_growth (Real.sqrt_nonneg _) hδ
      (by simpa [evaluate, applyTermwise, expressionNorm, sub_eq_add_neg] using hh)
  · intro n j b hn hj hJ hb
    have hh := (H.all (j + 1) (by omega) (by omega) _
      (hsingle (by omega) (by omega) hb)).2.2.2.2 (by omega)
    have hsmall := Real.sqrt_le_sqrt hδ₁
    rw [Real.sqrt_one] at hsmall
    have hs := Real.sq_sqrt hδ
    exact (by simpa [evaluate, applyTermwise] using hh :
      sampleNorm θ W (U j (D b) - D (U (j + 1) b)) ≤ δ).trans
      (by nlinarith [Real.sqrt_nonneg δ])

private theorem residual_energy_total (e v : ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (hv : 0 ≤ v n) (h : ∀ k < n, v (k + 1) + e k ≤ v k + 4 * δ) :
    ∑ k ∈ Finset.range n, e k ≤ v 0 + 4 * (n : ℝ) * δ := by
  have he : ∀ k < n, e k ≤ v k - v (k + 1) + 4 * δ :=
    fun k hk => by linarith [h k hk]
  have hsum := Finset.sum_le_sum (fun k hk => he k (Finset.mem_range.mp hk))
  rw [Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  linarith

private theorem residual_correlation_energy {θ : ℝ} {W : ℤ → ℝ}
    (hθ : 0 < θ) (hW : ∀ n > 0, 0 ≤ W n)
    (D : Representative →ₗ[ℂ] Representative) (U : ℕ → Representative → Representative)
    (J : ℕ) (hJ : 2 ≤ J) (test : ℕ → Expression → Prop) (δ : ℝ)
    (H : ApproximateOn θ W D U J test δ) (a : Representative) (k : ℕ)
    (hf : ∀ {j e}, test j e → finiteNorm θ W (evaluate e))
    (hd : ∀ e, test 1 e → finiteNorm θ W (evaluate (applyTermwise D e)))
    (h₁ : test 1 (residualExpression (D ∘ U 1) k [(1, a)]))
    (h₂ : test 2 (applyTermwise (U 1) (residualExpression (D ∘ U 1) k [(1, a)])))
    (h₃ : test 1 (applyTermwise (D ∘ U 1) (residualExpression (D ∘ U 1) k [(1, a)]))) :
    let v (m : ℕ) := evaluate (residualExpression (D ∘ U 1) m [(1, a)])
    sampleNorm θ W (v (k + 1)) ^ 2 + sampleNorm θ W (D (v k)) ^ 2 ≤
      sampleNorm θ W (v k) ^ 2 + 4 * δ := by
  let v := residualExpression (D ∘ U 1) k [(1, a)]
  let d := applyTermwise D v
  let u := applyTermwise (U 1) v
  let t := applyTermwise D u
  have htv : t = applyTermwise (D ∘ U 1) v := applyTermwise_comp _ _ _
  have hnext : evaluate (residualExpression (D ∘ U 1) (k + 1) [(1, a)]) =
      evaluate v - evaluate t := by
    simp only [residualExpression, evaluate_append, evaluate_negate, htv, v, sub_eq_add_neg]
  have ha := H.all 1 le_rfl (by omega) v h₁
  have hu := H.all 2 (by omega) hJ u h₂
  have htfin : finiteNorm θ W (evaluate t) := htv ▸ hf h₃
  dsimp only
  rw [hnext, ← evaluate_linear]
  exact operator_energy hθ hW
    ⟨evaluate v, hf h₁⟩ ⟨evaluate t, htfin⟩ ⟨evaluate u, hf h₂⟩
    ⟨evaluate d, hd v h₁⟩ δ (ha.1 u h₂) (ha.2.1 v h₁) hu.2.2.1


private theorem amplify_at_index {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (basis : AdaptedIntegralBasis M d)
    {F : M.Quotient → ℂ} (hF : AtomSpec.IsFixedObservable basis F)
    (hword : wordStatement) (hcost : costTermwiseStatement)
    (t θ Y P A B C δ L ε Δ : ℝ) (r m N : ℕ) (hm : 0 < m)
    (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (W : ℤ → ℝ)
    (E : ℕ → Set ℝ) (e : ℕ → ℝ → ℝ) (V : ℕ → ℝ → PairingSpec.GridArray → IntegerSequence)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hAB : A ≤ B)
    (hb : bandLaw t P primes ν) (hα : ∀ p ∈ primes, ‖α p‖ ≤ 1)
    (hV : ∀ j, 1 ≤ j → j + 1 ≤ r + 2 → MeasurableSet (E j) ∧ E j ⊆ Set.Ioi 0 ∧
      AtomExchangeSpec.IsExchangeSelection F (E j) (window θ) primes ν W (e j) (V j))
    (hW : ∀ n, 0 ≤ W n)
    (hprefix : ∀ N : ℕ, (∑ n ∈ Finset.Ioc (0 : ℤ) (N : ℤ), W n) ≤ N)
    (hN : 2 * (r + r * m) + 2 ≤ N)
    (hcap : (1 + bandWidth t) ^ N ≤ 2)
    (hΔ : (1 + bandWidth t) ^ N ≤ Real.exp Δ)
    (hbudget : (2 : ℝ) ^ (r * m + 1) ≤ Real.exp (C * m))
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hsaturation :
      ((2 : ℝ) ^ r - 1) * (L * Real.sqrt ((r : ℝ) * (2 * B ^ 2 / A ^ 2 +
        4 * (↑(r * m + 1) : ℝ) * δ) / m)) +
      (m : ℝ) ^ r * (2 : ℝ) ^ (r * m) *
        (ε + L * ((3 * (r : ℝ) ^ 2 + 1) * Real.sqrt δ)) < (1 / 2 : ℝ) / L)
    (H : ApproximateOn θ W (down primes ν α) (fun j => up (E j) (V j) α) (r + 2)
      (fun j a => cost a ≤ Real.exp (C * m) ∧
        ∀ v ∈ a, isUnitTest F θ Y P j (A / 2) (B * 2) v.2) δ)
    (f₀ a : Representative) (hf : finiteNorm θ W f₀) (hfn : sampleNorm θ W f₀ ≤ L)
    (ha : isUnitTest F θ Y P 1 A B a)
    (hin : (1 / 2 : ℝ) / L ≤ ‖pairing θ W f₀ (down primes ν α a)‖) :
    ∃ b : Representative,
      isUnitTest F θ Y P (r + 1) (A * Real.exp (-Δ)) (B * Real.exp Δ) b ∧
      ε ≤ ‖pairing θ W f₀ ((down primes ν α : Representative → Representative)^[r + 1] b)‖ := by
  classical
  let D := down primes ν α
  let U (j : ℕ) := up (E j) (V j) α
  let T := (D : Representative → Representative) ∘ U 1
  let J := r + 2
  let test (j : ℕ) (a : Expression) := cost a ≤ Real.exp (C * m) ∧
    ∀ v ∈ a, isUnitTest F θ Y P j (A / 2) (B * 2) v.2
  have hu : 1 ≤ 1 + bandWidth t := by unfold bandWidth; linarith [Real.exp_nonneg (-(Real.log t ^ 3))]
  have hB := hA.trans_le hAB
  have hrep {n j b} (hw : Reachable D U J a n j b) (hj : 0 < j) :
      isUnitTest F θ Y P j (A / (1 + bandWidth t) ^ n) (B * (1 + bandWidth t) ^ n) b := by
    obtain ⟨w, hn, hw, rfl⟩ := hw
    have hw' := (hword F t θ Y P A B J 1 j w E primes ν α W e V [(1, a)]
      hY hP hA hAB hb hα hV hw (by simpa using ha)).2
    have hterm : (1, applyWord D U 1 w a) ∈
        applyTermwise (applyWord D U 1 w) [(1, a)] := by simp [applyTermwise]
    simpa only [hn] using (hw' _ hterm).2.2 hj
  have hnarrow {n : ℕ} (hn : n ≤ N) : (1 + bandWidth t) ^ n ≤ 2 :=
    (pow_le_pow_right₀ hu hn).trans hcap
  have htestUnit {n j b} (hn : n ≤ N) (hw : Reachable D U J a n j b) (hj : 0 < j) :
      isUnitTest F θ Y P j (A / 2) (B * 2) b :=
    unit_widen (hrep hw hj) hY hP (div_le_div_of_nonneg_left hA.le (by positivity) (hnarrow hn))
      (mul_le_mul_of_nonneg_left (hnarrow hn) hB.le)
  have hzero {n b} (hw : Reachable D U J a n 0 b) :
      ∃ n' b', n = n' + 1 ∧ Reachable D U J a n' 1 b' ∧ b = D b' := by
    obtain ⟨w, rfl, hw, rfl⟩ := hw
    -- Split the word at its final step, keeping the intermediate level.
    have hsplit : ∀ {i j : ℕ} {w : List Bool} (hw : FollowsLevels J i w j),
        j = 0 → 0 < i →
        ∃ v, w = v ++ [false] ∧ FollowsLevels J i v 1 := by
      intro i j w hh
      induction hh with
      | nil j => omega
      | up h₁ h₂ hh ih =>
        intro hj _
        obtain ⟨v, rfl, hv⟩ := ih hj (by omega)
        exact ⟨true :: v, rfl, FollowsLevels.up h₁ h₂ hv⟩
      | @down j z w hJ hh ih =>
        intro hz _
        by_cases hj : 0 < j
        · obtain ⟨v, rfl, hv⟩ := ih hz hj
          exact ⟨false :: v, rfl, FollowsLevels.down hJ hv⟩
        · have hnil : w = [] := by
            cases hh <;> simp_all
          subst w
          have hj0 : j = 0 := by omega
          subst j
          exact ⟨[], rfl, FollowsLevels.nil _⟩
    obtain ⟨v, rfl, hv⟩ := hsplit hw rfl (by omega)
    exact ⟨v.length, applyWord D U 1 v a, by simp, ⟨v, rfl, hv, rfl⟩,
      word_append D U a hv [false]⟩
  have htestFinite {j b} (hh : test j b) : finiteNorm θ W (evaluate b) :=
    termwise_unit_finite basis hF hθ hY hP (by positivity) b hh.2
  have hdownFinite (b : Expression) (hh : test 1 b) :
      finiteNorm θ W (evaluate (applyTermwise D b)) := by
    apply termwise_unit_finite basis hF hθ hY hP
      (A := (A / 2) / (1 + bandWidth t)) (B := B * 2) (j := 0)
      (div_pos (by positivity) (by linarith))
    intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    exact unit_down_at_zero hY hP (by positivity) hb hα (hh.2 z hz)
  have hfin {n j b} (hn : n ≤ N) (hw : Reachable D U J a n j b) : finiteNorm θ W b := by
    by_cases hj : 0 < j
    · exact Down.unitFiniteNorm basis F θ Y P (A / 2) (B * 2) j W b hF hθ hY hP
        (by positivity) (htestUnit hn hw hj)
    · have hj' : j = 0 := by omega
      subst j
      obtain ⟨n', b', hn', hb', rfl⟩ := hzero hw
      exact Down.unitFiniteNorm basis F θ Y P ((A / 2) / (1 + bandWidth t)) (B * 2) 0 W _
        hF hθ hY hP (div_pos (by positivity) (by linarith))
        (unit_down_at_zero hY hP (by positivity) hb hα (htestUnit (by omega) hb' (by omega)))
  have hcost2 : (2 : ℝ) ≤ Real.exp (C * m) :=
    calc
      2 = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (r * m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := hbudget
  have Hdist : WordEstimates D U J N a (fun b c => sampleNorm θ W (b - c)) (Real.sqrt δ) := by
    apply word_estimates_of_approximate hθ (fun n _ => hW n) D U J N a test δ hδ hδ₁ H
      (fun hn hw => hfin hn hw)
    · intro n j b hn hj hb
      exact ⟨by simpa [cost] using (show (1 : ℝ) ≤ Real.exp (C * m) by linarith),
        by simpa using htestUnit hn hb hj⟩
    · intro n j b c hn hj hb hc
      exact ⟨by simpa [cost, one_add_one_eq_two] using hcost2,
        by simpa using And.intro (htestUnit hn hb hj) (htestUnit hn hc hj)⟩
  have hstart : Reachable D U J a 0 1 a := ⟨[], rfl, FollowsLevels.nil 1, rfl⟩
  have hJ : 2 ≤ J := by omega
  have hround (k : ℕ) : Reachable D U J a (2 * k) 1 (T^[k] a) :=
    by simpa only [zero_add] using reachable_roundTrips hstart hJ k
  let R (k j : ℕ) := residualExpression T k [(1, T^[j] a)]
  let x (k j : ℕ) := pairing θ W f₀ (D (evaluate (R k j)))
  let energy (k : ℕ) := sampleNorm θ W (D (evaluate (R k 0))) ^ 2
  have hrange {k j : ℕ} {v : ℂ × Representative} (hv : v ∈ R k j) :
      ∃ i ≤ k, Reachable D U J a (2 * (i + j)) 1 v.2 := by
    obtain ⟨i, hi, z, hz, hv⟩ := residualExpression_mem T k [(1, T^[j] a)] v hv
    have hz' := List.mem_singleton.mp hz
    rw [hz', ← Function.iterate_add_apply] at hv
    exact ⟨i, hi, hv ▸ hround (i + j)⟩
  have hRcost (k j : ℕ) (hk : k ≤ r * m + 1) :
      cost (R k j) ≤ Real.exp (C * m) := by
    change cost (residualExpression T k _) ≤ _
    rw [residualExpression_cost hcost]
    simpa [cost] using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk).trans hbudget
  have htestR (k j : ℕ) (hk : k ≤ r * m + 1) (hn : 2 * (k + j) ≤ N) : test 1 (R k j) := by
    refine ⟨hRcost k j hk, ?_⟩
    intro v hv
    obtain ⟨i, hi, hh⟩ := hrange hv
    exact htestUnit (by omega) hh (by omega)
  have htestU (k j : ℕ) (hk : k ≤ r * m + 1) (hn : 2 * (k + j) + 1 ≤ N) :
      test 2 (applyTermwise (U 1) (R k j)) := by
    refine ⟨by rw [hcost]; exact hRcost k j hk, ?_⟩
    intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, hh⟩ := hrange hz
    exact htestUnit (by omega) (reachable_up hh le_rfl hJ) (by omega)
  have hTR (k j : ℕ) : applyTermwise T (R k j) = R k (j + 1) := by
    change applyTermwise T (residualExpression T k [(1, T^[j] a)]) =
      residualExpression T k [(1, T^[j + 1] a)]
    rw [residualExpression_apply]
    simp [applyTermwise, Function.iterate_succ_apply']
  have hDxfinite (k j : ℕ) : finiteNorm θ W (D (evaluate (R k j))) := by
    rw [← evaluate_linear]
    apply finite_evaluate
    intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨l, _, hl⟩ := hrange hz
    have hb' := hrep hl (by omega)
    have hleft : 0 < A / (1 + bandWidth t) ^ (2 * (l + j)) := by positivity
    exact Down.unitFiniteNorm basis F θ Y P _ _ 0 W _ hF hθ hY hP
      (div_pos hleft (by linarith))
      (unit_down_at_zero hY hP hleft hb hα hb')
  have hx : ∀ k j, x (k + 1) j = x k j - x k (j + 1) := by
    -- Linearity of D and additivity of the correlation hold on all the
    -- expressions used below. The algebraic recurrence itself also holds
    -- outside the budget because the lists have finite length and support.
    intro k j
    change pairing θ W f₀ (D (evaluate (residualExpression T (k + 1) [(1, T^[j] a)]))) = _
    rw [residualExpression_eval, ← residualExpression_apply, map_sub]
    change pairing θ W f₀ (D (evaluate (R k j)) - D (evaluate (applyTermwise T (R k j)))) = _
    rw [hTR]
    exact pairing_sub_right hθ (fun n _ => hW n) ⟨f₀, hf⟩
      ⟨_, hDxfinite k j⟩ ⟨_, hDxfinite k (j + 1)⟩

  have henergyStep (k : ℕ) (hk : k < r * m + 1) :
      sampleNorm θ W (evaluate (R (k + 1) 0)) ^ 2 + energy k ≤
        sampleNorm θ W (evaluate (R k 0)) ^ 2 + 4 * δ := by
    have h₁ := htestR k 0 (by omega) (by omega)
    have h₂ := htestU k 0 (by omega) (by omega)
    have h₃ : test 1 (applyTermwise T (R k 0)) := by
      rw [hTR]; exact htestR k 1 (by omega) (by omega)
    exact residual_correlation_energy hθ (fun n _ => hW n) D U J hJ test δ H a k
      (fun hh => htestFinite hh) hdownFinite h₁ h₂ h₃
  have henergy := residual_energy_total energy (fun k => sampleNorm θ W (evaluate (R k 0)) ^ 2)
    δ (r * m + 1) (sq_nonneg _) henergyStep
  have haNorm : sampleNorm θ W a ^ 2 ≤ 2 * B ^ 2 / A ^ 2 :=
    unit_norm_bound basis hF hθ hθ₁ hY hP hA hAB hW hprefix ha
  have henergy' : ∑ k ∈ Finset.range (r * m + 1), energy k ≤
      2 * B ^ 2 / A ^ 2 + 4 * (↑(r * m + 1) : ℝ) * δ := by
    refine henergy.trans (add_le_add_left ?_ _)
    simpa [R, residualExpression, evaluate] using haNorm
  by_contra! hbad
  have hpow (j : ℕ) (hj : r ≤ j) (hj' : j ≤ r + r * m) :
      ‖x 0 j‖ ≤ ε + L * ((3 * (r : ℝ) ^ 2 + 1) * Real.sqrt δ) := by
    let c := T^[j - r] a
    let b := ascend U 1 r c
    have hc := hround (j - r)
    have hb' : Reachable D U J a (2 * (j - r) + r) (r + 1) b := by
      simpa only [Nat.add_comm 1 r] using reachable_ascend hc r (by omega)
        (by omega : 1 + r ≤ J)
    have hbt : isUnitTest F θ Y P (r + 1) (A * Real.exp (-Δ)) (B * Real.exp Δ) b := by
      have hrad := (pow_le_pow_right₀ hu (show 2 * (j - r) + r ≤ N by omega)).trans hΔ
      refine unit_widen (hrep hb' (by omega)) hY hP ?_ (mul_le_mul_of_nonneg_left hrad hB.le)
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hA.le (by positivity) hrad
    have hbad' := (hbad b hbt).le
    have hdist := roundTrips_distance Hdist (Real.sqrt_nonneg δ)
      r (by omega : 1 + r ≤ J) (by omega) hc
    have hs := reachable_descend (j := 1) r
      (by simpa only [Nat.add_comm 1 r] using hb') (by omega : 1 + r ≤ J)
    have hp := hround j
    have hrs : 2 * (j - r) + r + r = 2 * j := by omega
    have hit : T^[r] c = T^[j] a := by
      change T^[r] (T^[j - r] a) = T^[j] a
      rw [← Function.iterate_add_apply, show r + (j - r) = j by omega]
    rw [hrs] at hs
    rw [hit] at hdist
    have hr := Hdist.down (by omega) (by omega) hp hs
    rw [← Function.iterate_succ_apply' (D : Representative → Representative) r b] at hr
    have hr' : sampleNorm θ W (D (T^[j] a) - D^[r + 1] b) ≤
        (3 * (r : ℝ) ^ 2 + 1) * Real.sqrt δ := by
      linarith only [hr, hdist]
    let hf' : finiteSamples θ W := ⟨f₀, hf⟩
    have hleft := hfin (by omega) (reachable_down hp (by omega))
    have hright := hfin (by omega) (reachable_down hs (by omega))
    have hcompare : ‖pairing θ W f₀ (D (T^[j] a))‖ ≤
        ‖pairing θ W f₀ (D (D^[r] b))‖ +
          sampleNorm θ W f₀ * sampleNorm θ W (D (T^[j] a) - D (D^[r] b)) :=
      by
        simpa only [hf', Subtype.coe_mk] using (correlation_change hθ (fun n _ => hW n)
          hf' ⟨D (T^[j] a), hleft⟩ ⟨D (D^[r] b), hright⟩)
    rw [← Function.iterate_succ_apply' (D : Representative → Representative) r b] at hcompare
    simpa [x, R, residualExpression, evaluate] using hcompare.trans
      (add_le_add hbad' (mul_le_mul hfn hr' (Real.sqrt_nonneg _) hL))
  have hres (k : ℕ) (hk : k ≤ r * m) : ‖x k 0‖ ≤ L * Real.sqrt (energy k) := by
    have hfk := hdownFinite (R k 0) (htestR k 0 (by omega) (by omega))
    rw [evaluate_linear] at hfk
    have hh := sample_correlation hθ (fun n _ => hW n)
      ⟨f₀, hf⟩ ⟨D (evaluate (R k 0)), hfk⟩
    change ‖x k 0‖ ≤ L * Real.sqrt (sampleNorm θ W (D (evaluate (R k 0))) ^ 2)
    rw [Real.sqrt_sq (show 0 ≤ sampleNorm θ W (D (evaluate (R k 0))) from Real.sqrt_nonneg _)]
    exact hh.trans (mul_le_mul_of_nonneg_right hfn (Real.sqrt_nonneg _))
  have hh := correlation_bounds x hx energy (fun _ => sq_nonneg _) m r hm _ L _
    hL (by positivity) henergy' hres hpow
  have hinput : (1 / 2 : ℝ) / L ≤ ‖x 0 0‖ := by
    simpa [x, R, residualExpression, evaluate] using hin
  exact (hh.trans_lt hsaturation).not_ge hinput


private theorem exponential_two (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  conv_rhs => rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) n

private theorem numerical_amplification (r : ℕ) (K : ℝ) :
    ∀ᶠ z : ℝ in atTop,
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ Real.exp (-(4 * z ^ (50 : ℕ))) →
      let m := ⌊z ^ (25 : ℕ)⌋₊
      0 < m ∧ δ ≤ 1 ∧
      ((2 : ℝ) ^ r - 1) * (z ^ (2 : ℕ) *
        Real.sqrt ((r : ℝ) * (K + 4 * (↑(r * m + 1) : ℝ) * δ) / m)) +
        (m : ℝ) ^ r * (2 : ℝ) ^ (r * m) *
          (Real.exp (-(z ^ (50 : ℕ))) + z ^ (2 : ℕ) *
            ((3 * (r : ℝ) ^ 2 + 1) * Real.sqrt δ)) < (1 / 2 : ℝ) / (z ^ (2 : ℕ)) := by
  let C₁ := (8 : ℝ) * 2 ^ r
  let C₂ := 3 * (r : ℝ) ^ 2 + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  filter_upwards [eventually_ge_atTop (32 : ℝ), eventually_ge_atTop (4 * (r : ℝ)),
    eventually_ge_atTop ((r : ℝ) + 1), eventually_ge_atTop C₂,
    eventually_ge_atTop (2 * (r : ℝ) * (K + 1) * C₁ ^ 2)] with z h32 hr hr₁ hzC₂ hzC₁
  intro δ hδ hδ'
  let m := ⌊z ^ (25 : ℕ)⌋₊
  have hz : 0 < z := by linarith
  have hz₁ : 1 ≤ z := by linarith
  have hzpow (i j : ℕ) (h : i ≤ j) : z ^ i ≤ z ^ j := pow_le_pow_right₀ hz₁ h
  have hz25 : z ≤ z ^ 25 := by simpa using hzpow 1 25 (by decide)
  have hz250 : z ^ 25 * z ^ 25 = z ^ (50 : ℕ) := by rw [← pow_add]
  have hmupper : (m : ℝ) ≤ z ^ 25 := Nat.floor_le (by positivity)
  have hmlower : z ^ 25 / 2 ≤ (m : ℝ) := by
    have hh := Nat.lt_floor_add_one (z ^ 25)
    linarith
  have hmR : (0 : ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast hmR
  have hδ₁ : δ ≤ 1 := hδ'.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine ⟨hm, hδ₁, ?_⟩
  have hcoeff : 4 * (↑(r * m + 1) : ℝ) ≤ 4 * z ^ 50 := by
    push_cast
    have h₁ : (r : ℝ) * (m : ℝ) ≤ (r : ℝ) * z ^ 25 := by gcongr
    have h₂ := mul_le_mul_of_nonneg_right (hr₁.trans hz25) (by positivity : 0 ≤ z ^ 25)
    rw [hz250] at h₂
    linarith
  have hE : K + 4 * (↑(r * m + 1) : ℝ) * δ ≤ K + 1 := by
    have hh : 4 * (↑(r * m + 1) : ℝ) ≤ Real.exp (4 * z ^ 50) :=
      hcoeff.trans (by linarith [Real.add_one_le_exp (4 * z ^ 50)])
    have h := mul_le_mul hh hδ' hδ (Real.exp_nonneg _)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have hsquare :
      ((r : ℝ) * (K + 4 * (↑(r * m + 1) : ℝ) * δ) / m) ≤ (1 / (C₁ * z ^ 4)) ^ 2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hmR.le).trans ?_
    rw [div_pow, one_pow, div_le_div_iff₀ hmR (by positivity : 0 < (C₁ * z ^ 4) ^ 2),
      mul_pow, ← pow_mul]
    change (r : ℝ) * (K + 1) * (C₁ ^ 2 * z ^ (8 : ℕ)) ≤ 1 * (m : ℝ)
    have hh : ((2 * (r : ℝ) * (K + 1) * C₁ ^ 2) * z ^ 8) ≤ z ^ 25 :=
      (mul_le_mul_of_nonneg_right hzC₁ (by positivity)).trans
        (by simpa only [← pow_succ'] using hzpow 9 25 (by decide))
    nlinarith only [hmlower, hh]
  have hsqrt := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1 / (C₁ * z ^ 4))] at hsqrt
  have hsmall₁ :
      ((2 : ℝ) ^ r - 1) * (z ^ 2 *
        Real.sqrt ((r : ℝ) * (K + 4 * (↑(r * m + 1) : ℝ) * δ) / m)) ≤ 1 / (8 * z ^ 2) := by
    have hmult := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ z ^ (2 : ℕ) by positivity)
    have hbase : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    refine (mul_le_mul (sub_le_self (2 ^ r) zero_le_one) hmult (by positivity)
      (by positivity : 0 ≤ (2 : ℝ) ^ r)).trans_eq ?_
    dsimp [C₁]
    field_simp
  have hfac : (m : ℝ) ^ r * (2 : ℝ) ^ (r * m) ≤ Real.exp (z ^ 50 / 2) := by
    have hE1 : (m : ℝ) ^ r ≤ Real.exp ((r : ℝ) * z ^ 25) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (hmupper.trans
        (by linarith [Real.add_one_le_exp (z ^ 25)])) r
    have hE2 : (2 : ℝ) ^ (r * m) ≤ Real.exp ((r : ℝ) * z ^ 25) :=
      (exponential_two _).trans (Real.exp_le_exp.mpr (by push_cast; gcongr))
    calc
      _ ≤ Real.exp ((r : ℝ) * z ^ 25) * Real.exp ((r : ℝ) * z ^ 25) :=
        mul_le_mul hE1 hE2 (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hh := mul_le_mul_of_nonneg_right (hr.trans hz25) (by positivity : 0 ≤ z ^ 25)
        rw [hz250] at hh
        linarith
  have hS : Real.sqrt δ ≤ Real.exp (-(2 * z ^ 50)) := by
    have heq : Real.exp (-(2 * z ^ 50)) ^ 2 = Real.exp (-(4 * z ^ 50)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [← heq] at hδ'
    exact (Real.sqrt_le_sqrt hδ').trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
  have hsmall₀ : z ^ 2 * (C₂ * Real.sqrt δ) ≤ Real.exp (-(z ^ 50)) := by
    have hzz : z ^ 2 * C₂ ≤ Real.exp (z ^ 50) := calc
      _ ≤ z ^ 2 * z := by gcongr
      _ ≤ z ^ 50 := by simpa [← pow_succ] using hzpow 3 50 (by decide)
      _ ≤ _ := by linarith [Real.add_one_le_exp (z ^ 50)]
    calc
      _ ≤ Real.exp (z ^ 50) * Real.exp (-(2 * z ^ 50)) := by
        rw [← mul_assoc]
        exact mul_le_mul hzz hS (Real.sqrt_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsmall₂ : (m : ℝ) ^ r * (2 : ℝ) ^ (r * m) *
      (Real.exp (-(z ^ 50)) + z ^ 2 * (C₂ * Real.sqrt δ)) ≤ 1 / (8 * z ^ 2) := by
    have hexp : 16 * z ^ 2 ≤ Real.exp (z ^ 50 / 2) := by
      have hh := mul_le_mul_of_nonneg_right h32 (show 0 ≤ z ^ (2 : ℕ) by positivity)
      have hp : z * z ^ 2 ≤ z ^ 50 := by simpa only [← pow_succ'] using hzpow 3 50 (by decide)
      linarith [Real.add_one_le_exp (z ^ 50 / 2)]
    calc
      _ ≤ Real.exp (z ^ 50 / 2) * (2 * Real.exp (-(z ^ 50))) :=
        mul_le_mul hfac (by linarith) (by positivity) (by positivity)
      _ = 2 / Real.exp (z ^ 50 / 2) := by
        rw [mul_left_comm, ← Real.exp_add]
        calc
          _ = 2 * Real.exp (-(z ^ 50 / 2)) := by congr 2; ring
          _ = _ := by rw [Real.exp_neg]; exact (div_eq_mul_inv _ _).symm
      _ ≤ _ := by
        apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
        linarith
  have hstrict : (1 : ℝ) / (8 * z ^ 2) + 1 / (8 * z ^ 2) < (1 / 2) / z ^ 2 := by
    field_simp
    norm_num
  exact (add_le_add hsmall₁ hsmall₂).trans_lt hstrict


open private log_P_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem eventually_theta_le_one {ι : Type*} {l : Filter ι}
    {t h P X Y : ι → ℝ} {band : ι → Finset ℕ} {ν : ι → ℕ → ℝ}
    (hs : LocalScale l t h P X band ν)
    (hY : ∀ᶠ i in l, 0 < Y i)
    (hy : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l,
      X i * Real.log (X i) ^ (-K) ≤ Y i ∧ Y i ≤ X i * Real.log (X i) ^ K) :
    ∀ᶠ i in l, 0 < h i / Y i ∧ h i / Y i ≤ 1 := by
  obtain ⟨K, hK, hYX⟩ := hy
  have hx := hs.2.choose_spec.2
  have hlogX : Tendsto (fun i => Real.log (X i)) l atTop := by
    refine tendsto_atTop_mono' l ?_ (log_P_tendsto hs.1)
    filter_upwards [hx, hs.1.2.1] with i hi hpi
    have hlogXpos := Real.log_pos hi.1
    have hlogX₁ : 1 ≤ Real.log (X i) := by
      by_contra! hh
      have hbad := Real.rpow_le_rpow hlogXpos.le hh.le (show (0 : ℝ) ≤ 1 / 5 by norm_num)
      rw [Real.one_rpow] at hbad
      exact hpi.2.not_ge (hi.2.1.trans hbad)
    have hpow : Real.log (X i) ^ (1 / 5 : ℝ) ≤ Real.log (X i) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlogX₁
        (show (1 / 5 : ℝ) ≤ 1 by norm_num)
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans hpi.2)).trans
      ((sub_le_self _ zero_le_one).trans (hi.2.1.trans hpow))
  have hpow := hlogX.eventually ((isLittleO_rpow_exp_atTop (K + 1 / 5)).bound
    (show (0 : ℝ) < 1 by norm_num))
  have hh := (tendsto_order.mp (Quant.comparison_length l t h P hs.1)).2 1 zero_lt_one
  filter_upwards [hpow, hh, hY, hYX, hx, hs.1.2.1] with i hp hh hy hYX hx hhp
  have hpx : P i ≤ Y i := by
    have hx' := Real.log_pos hx.1
    have hpow' : Real.log (X i) ^ (K + 1 / 5) ≤ X i := by
      have hh : |Real.log (X i) ^ (K + 1 / 5)| ≤ X i := by
        simpa [Real.exp_log (zero_lt_one.trans hx.1),
          abs_of_nonneg (zero_lt_one.trans hx.1).le] using hp
      exact (le_abs_self _).trans hh
    refine (hx.2.1.trans ?_).trans hYX.1
    rw [Real.rpow_neg hx'.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx' _),
      ← Real.rpow_add hx', add_comm]
    exact hpow'
  refine ⟨div_pos (zero_lt_one.trans hhp.1) hy, (div_le_one hy).mpr ?_⟩
  exact (div_lt_one (zero_lt_one.trans hhp.2)).mp hh |>.le.trans hpx

private theorem temperature_powers {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (t ^ (1 / 200 : ℝ)) ^ n = t ^ ((n : ℝ) / 200) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1
  ring

private theorem eventual_small_error {ι : Type*} {l : Filter ι} {t δ : ι → ℝ}
    (ht : Tendsto t l atTop) (hδ : Negligible l t δ) :
    ∀ᶠ i in l, |δ i| ≤ Real.exp (-(4 * (t i ^ (1 / 200 : ℝ)) ^ (50 : ℕ))) := by
  obtain ⟨K, hK, hnegl⟩ := hδ (1 / 2) (by norm_num)
  let z := fun i => t i ^ (1 / 200 : ℝ)
  have hz : Tendsto z l atTop := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 by norm_num)).comp ht
  filter_upwards [hnegl, hz.eventually_ge_atTop 5, hz.eventually_ge_atTop K,
    ht.eventually_ge_atTop 0] with i hi hzi hzK hti
  have htemp : z i ^ (100 : ℕ) = t i ^ (1 / 2 : ℝ) := by
    change (t i ^ (1 / 200 : ℝ)) ^ (100 : ℕ) = _
    rw [temperature_powers hti]; norm_num
  have hzP : 0 < z i := by linarith
  have hpow : z i ≤ z i ^ (50 : ℕ) := by
    simpa using pow_le_pow_right₀ (show 1 ≤ z i by linarith) (show 1 ≤ 50 by decide)
  have hpow' : z i ^ 50 * z i ^ 50 = z i ^ (100 : ℕ) := by rw [← pow_add]
  have hdom : z i + 4 * z i ^ 50 ≤ z i ^ (100 : ℕ) := by
    have hh := mul_le_mul_of_nonneg_right (hzi.trans hpow) (by positivity : 0 ≤ z i ^ 50)
    rw [hpow'] at hh
    linarith
  calc
    _ ≤ K * Real.exp (-(t i ^ (1 / 2 : ℝ))) := hi
    _ ≤ Real.exp (z i) * Real.exp (-(z i ^ (100 : ℕ))) := by
      rw [htemp]
      exact mul_le_mul_of_nonneg_right
        (hzK.trans (by linarith [Real.add_one_le_exp (z i)])) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      change z i + -(z i ^ (100 : ℕ)) ≤ -(4 * z i ^ 50)
      linarith

/-- The conditional derivation of Proposition 7.2 from the common operator
identities and the formal word and support estimates. -/
theorem oneChangeOfScale_conditional.{w}
    (hoperators : OperatorIdentitiesSpec.approximateIdentitiesStatement.{w})
    (hcost : costTermwiseStatement)
    (hword : wordStatement)
    (hsupport : supportGrowthStatement.{w}) :
    ChangeOfScaleSpec.oneChangeOfScaleStatement.{w} := by
  intro s hs
  let r := s - 1
  have hrs : r + 1 = s := by omega
  let C : ℝ := ((4 * (r + 2) : ℕ) : ℝ)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro ι l t h P X Y R band old ν μ useOld α A B G k d M basis F hF hscale hold
    hband hA hAB hY hYX
  have hB := hA.trans_le hAB
  have ht := hscale.1.1
  obtain ⟨e, V, hV, _, hids⟩ := hoperators l t h P X Y R band old ν μ useOld α
    (A / 2) (B * 2) s basis F hF hscale hold hband (by positivity) (by linarith) hs hY hYX
  obtain ⟨δ, hδ, hids⟩ := hids C hC
  let N (i : ι) : ℕ := 4 * (r + 2) * wordBudget (t i)
  have hN (i : ι) : (N i : ℝ) = C * wordBudget (t i) := by simp [N, C]
  obtain ⟨hsupport', hlogs⟩ := hsupport l t N C ht hC (Eventually.of_forall (fun i => (hN i).le))
  have hsmall := (tendsto_order.mp hlogs).2 (Real.log 2) (Real.log_pos (by norm_num))
  let z (i : ι) := t i ^ (1 / 200 : ℝ)
  have hz : Tendsto z l atTop := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 by norm_num)).comp ht
  have hnum := hz.eventually (numerical_amplification r (2 * B ^ 2 / A ^ 2))
  have hθ := eventually_theta_le_one hscale hY hYX
  have hprob : ∀ᶠ i in l, ∀ p η, WeightMomSpec.oldLaw useOld old μ i = some (p, η) →
      IsProbabilityWeight p η := by
    cases useOld with
    | false => exact Eventually.of_forall (by simp [WeightMomSpec.oldLaw])
    | true =>
      filter_upwards [(hold rfl).1] with i hi p η h
      simp only [WeightMomSpec.oldLaw, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hi.2.2.1
  filter_upwards [hV, hids, hsupport', hsmall, hnum, hθ, hprob, hY, hscale.1.2.1, hband,
    eventual_small_error ht hδ, ht.eventually_gt_atTop 0] with i hVi hi hsupp hi₂ hnum hθ hprob
      hY hhp hband hsmallδ hti
  dsimp only
  let m := wordBudget (t i)
  let θ := h i / Y i
  let W := PairingSpec.previousGridWeight (WeightMomSpec.oldLaw useOld old μ i)
  let E (j : ℕ) := locationRange (levelScale (Y i) (P i) (j + 1)) (A / 2 / 4) (B * 2 * 4)
  have hP : 0 < P i := zero_lt_one.trans hhp.2
  have h₁ : z i ^ (25 : ℕ) = t i ^ (1 / 8 : ℝ) := by
    change (t i ^ (1 / 200 : ℝ)) ^ (25 : ℕ) = _
    rw [temperature_powers hti.le]; norm_num
  have h₂ : z i ^ (2 : ℕ) = t i ^ (1 / 100 : ℝ) := by
    change (t i ^ (1 / 200 : ℝ)) ^ (2 : ℕ) = _
    rw [temperature_powers hti.le]; norm_num
  have h₃ : z i ^ (50 : ℕ) = t i ^ (1 / 4 : ℝ) := by
    change (t i ^ (1 / 200 : ℝ)) ^ (50 : ℕ) = _
    rw [temperature_powers hti.le]; norm_num
  have hmEq : ⌊z i ^ (25 : ℕ)⌋₊ = m := congrArg Nat.floor h₁
  obtain ⟨hm, hδ₁, hsaturation⟩ := hnum |δ i| (abs_nonneg _) hsmallδ
  rw [hmEq] at hm hsaturation
  rw [h₂, h₃] at hsaturation
  have hv' : ∀ j, 1 ≤ j → j + 1 ≤ r + 2 → MeasurableSet (E j) ∧ E j ⊆ Set.Ioi 0 ∧
      AtomExchangeSpec.IsExchangeSelection F (E j) (window θ) (band i) (ν i) W (e i j) (V i j) := by
    intro j hj hj'
    exact ⟨measurableSet_Icc, range_positive hY hP (by positivity) _, hVi j hj (by omega)⟩
  have hnorm : ∀ n : ℤ, 0 ≤ W n := (previousGrid_prefix _ hprob 0).1
  have hprefix (n : ℕ) := (previousGrid_prefix _ hprob n).2
  have hN' : 2 * (r + r * m) + 2 ≤ N i := by
    change _ ≤ 4 * (r + 2) * m
    nlinarith [Nat.le_mul_of_pos_right r hm, Nat.zero_le (r * m)]
  have hbase : 0 < 1 + bandWidth (t i) := by unfold bandWidth; positivity
  have hpow (D : ℝ) (h : (N i : ℝ) * Real.log (1 + bandWidth (t i)) ≤ D) :
      (1 + bandWidth (t i)) ^ N i ≤ Real.exp D := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase, mul_comm]
    exact Real.exp_le_exp.mpr h
  have hcap : (1 + bandWidth (t i)) ^ N i ≤ 2 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact hpow _ hi₂.le
  have hΔ := hpow _ hsupp
  have hbudget : (2 : ℝ) ^ (r * m + 1) ≤ Real.exp (C * m) := by
    refine (exponential_two _).trans (Real.exp_le_exp.mpr ?_)
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    dsimp [C]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (show (0 : ℝ) ≤ m by positivity)]
  have H : ApproximateOn θ W (down (band i) (ν i) (α i)) (fun j => up (E j) (V i j) (α i))
      (r + 2) (fun j a => cost a ≤ Real.exp (C * m) ∧
        ∀ v ∈ a, isUnitTest F θ (Y i) (P i) j (A / 2) (B * 2) v.2) |δ i| := by
    constructor
    intro j hj hJ a ha
    have hh := hi j hj (by omega) a ha
    exact ⟨fun c hc => (hh.1 c hc).trans (le_abs_self _),
      fun b hb => (hh.2.1 b hb).trans (le_abs_self _),
      hh.2.2.1.trans (by gcongr; exact le_abs_self (δ i)),
      hh.2.2.2.1.trans (by gcongr; exact le_abs_self (δ i)),
      fun hj => (hh.2.2.2.2 hj).trans (le_abs_self _)⟩
  intro f₀ a hf hf₀ ha hinput
  have hinput' : (1 / 2 : ℝ) / (t i ^ (1 / 100 : ℝ)) ≤
      ‖pairing θ W f₀ (down (band i) (ν i) (α i) a)‖ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hti.le]
    norm_num at hinput ⊢
    exact hinput
  rw [← hrs]
  exact amplify_at_index basis hF hword hcost (t i) θ (Y i) (P i) A B C |δ i|
    (t i ^ (1 / 100 : ℝ)) (Real.exp (-(t i ^ (1 / 4 : ℝ)))) _ r m (N i) hm
    (band i) (ν i) (α i) W E (e i) (V i) hθ.1 hθ.2 hY hP hA hAB hband.1 hband.2
    hv' hnorm hprefix hN' hcap hΔ hbudget (abs_nonneg _) hδ₁ (by positivity)
    (Real.exp_nonneg _) hsaturation H f₀ a hf hf₀ ha hinput'

end
end LocalUniformity.ChangeOfScale

universe v8_closure_7cfd441d5548ba84_u0
theorem _root_.«LocalUniformity».«ChangeOfScale».«oneChangeOfScale» : _root_.«LocalUniformity».«ChangeOfScaleSpec».«oneChangeOfScaleStatement».{v8_closure_7cfd441d5548ba84_u0} :=
  @_root_.«LocalUniformity».«ChangeOfScale».«oneChangeOfScale_conditional».{v8_closure_7cfd441d5548ba84_u0} (@_root_.«LocalUniformity».«OperatorIdentities».«approximateIdentities».{v8_closure_7cfd441d5548ba84_u0}) (@_root_.«LocalUniformity».«Ops».«costTermwise») (@_root_.«LocalUniformity».«Ops».«word») (@_root_.«LocalUniformity».«Ops».«supportGrowth».{v8_closure_7cfd441d5548ba84_u0})
