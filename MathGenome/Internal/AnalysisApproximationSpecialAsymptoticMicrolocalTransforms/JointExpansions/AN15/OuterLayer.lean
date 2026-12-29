import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.OuterLayer
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.LinearIVP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace JointExpansions.AN15
open Set
local notation "J" => Icc (0 : ℝ) 1
local notation "D" => (fun g : ℝ → ℝ => derivWithin g J)

private theorem uniqueJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc zero_lt_one

private theorem terminal {N : ℕ} {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ (↑N) a J) (hb : ContDiffOn ℝ (↑N) b J)
    (hn : ∀ x ∈ J, a x ≠ 0) (g : ℝ → ℝ) (c : ℝ) :
    ∃ v : ℝ → ℝ, ∀ m : ℕ, m ≤ N → ContDiffOn ℝ (↑m) g J →
      ContDiffOn ℝ (↑(m+1 : ℕ)) v J ∧ v 1 = c ∧
      ∀ x ∈ J, a x * D v x + b x * v x = g x := by
  by_cases hg : ContinuousOn g J
  · let A := fun x => (-b x / a x) • ContinuousLinearMap.id ℝ ℝ
    have hA : ContinuousOn A J :=
      (hb.continuousOn.neg.div ha.continuousOn hn).smul continuousOn_const
    obtain ⟨v, ⟨_, hc, _, hd⟩, _⟩ := linearIVP (𝕂 := ℝ) zero_lt_one
      (right_mem_Icc.mpr zero_le_one) A (fun x => g x / a x) c hA
      (hg.div ha.continuousOn hn)
    have hv : DifferentiableOn ℝ v J := fun x hx => (hd x hx).differentiableWithinAt
    have he (x) (hx : x ∈ J) : D v x = -b x / a x * v x + g x / a x :=
      (hd x hx).derivWithin (uniqueJ x hx)
    refine ⟨v, fun m hm hgm => ⟨?_, hc, ?_⟩⟩
    · have hreg (k : ℕ) (hk : k ≤ m+1) : ContDiffOn ℝ (↑k) v J := by
        induction k with
        | zero => simpa using hv.continuousOn
        | succ k ih =>
          have hkm : k ≤ m := Nat.le_of_succ_le_succ hk
          have hka := ha.of_le (Nat.cast_le.mpr (hkm.trans hm))
          have hkb := hb.of_le (Nat.cast_le.mpr (hkm.trans hm))
          rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uniqueJ]
          refine ⟨hv, by simp, ?_⟩
          exact ((((hkb.neg.div hka hn).mul (ih (by omega))).add
            ((hgm.of_le (Nat.cast_le.mpr hkm)).div hka hn))).congr he
      exact hreg _ le_rfl
    · intro x hx
      rw [he x hx]
      have := hn x hx
      field_simp
      ring
  · exact ⟨0, fun _ _ h => (hg h.continuousOn).elim⟩

private theorem differentiateSum {N : ℕ} (ε : ℝ) (v : ℕ → ℝ → ℝ)
    (hv : ∀ j ≤ N, DifferentiableOn ℝ (v j) J) :
    EqOn (D (fun x => ∑ j ∈ Finset.range (N+1), ε^j * v j x))
      (fun x => ∑ j ∈ Finset.range (N+1), ε^j * D (v j) x) J := by
  intro x hx
  exact (HasDerivWithinAt.fun_sum (u := Finset.range (N+1))
    (A := fun j y => ε^j * v j y) (A' := fun j => ε^j * D (v j) x)
    fun j hj => (hv j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x hx).hasDerivWithinAt.const_mul
      (ε^j)).derivWithin (uniqueJ x hx)

private theorem cancellation (ε a b f : ℝ) (u p q : ℕ → ℝ)
    (h : a * p 0 + b * u 0 = f) (N : ℕ)
    (hs : ∀ j < N, a * p (j+1) + b * u (j+1) = -q j) :
    ε * (∑ j ∈ Finset.range (N+1), ε^j * q j) +
    a * (∑ j ∈ Finset.range (N+1), ε^j * p j) +
    b * (∑ j ∈ Finset.range (N+1), ε^j * u j) - f = ε^(N+1) * q N := by
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
    linear_combination h
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n+1)]
    linear_combination ih (fun j hj => hs j (by omega)) + ε^(n+1) * hs n (by omega)

private theorem lowerOrder {k l : ℕ} {g : ℝ → ℝ}
    (h : ContDiffOn ℝ (↑k) g J) (hl : l + 1 ≤ k) :
    ContDiffOn ℝ (↑l) (D g) J :=
  h.derivWithin uniqueJ (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr hl)

theorem outerLayer : ODE.OuterLayer := by
  intro N a b f aStar β I d ha hb hf hp hlow _
  have hn : ∀ x ∈ J, a x ≠ 0 := fun x hx => (hp.trans_le (hlow x hx)).ne'
  choose solve hsolve using terminal ha hb hn
  let v : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (solve f β)
    (fun _ w => solve (fun x => -D (D w) x) 0)
  have h0 := hsolve f β (N+1) le_rfl hf
  have step (j : ℕ) (hj : j < N)
      (hr : ContDiffOn ℝ (↑(N+2-j : ℕ)) (v j) J) :
      ContDiffOn ℝ (↑(N+2-(j+1) : ℕ)) (v (j+1)) J ∧ v (j+1) 1 = 0 ∧
      ∀ x ∈ J, a x * D (v (j+1)) x + b x * v (j+1) x = -D (D (v j)) x := by
    have h1 := lowerOrder (l := N+1-j) hr (by omega)
    have h2 := lowerOrder (l := N-j) h1 (by omega)
    rw [show N+2-(j+1) = N-j+1 by omega]
    exact hsolve _ 0 (N-j) (by omega) h2.neg
  have reg (j : ℕ) (hj : j ≤ N) : ContDiffOn ℝ (↑(N+2-j : ℕ)) (v j) J := by
    induction j with
    | zero => exact h0.1
    | succ j ih => exact (step j hj (ih (by omega))).1
  have recEq := fun j hj => (step j hj (reg j (Nat.le_of_lt hj))).2
  refine ⟨v, reg, h0.2.1, h0.2.2, recEq, ?_⟩
  intro ε _ _ V x hx
  have hv (j) (hj : j ≤ N) : ContDiffOn ℝ (↑(2 : ℕ)) (v j) J :=
    (reg j hj).of_le (Nat.cast_le.mpr (by omega))
  have hD := differentiateSum (N := N) ε v fun j hj =>
    (hv j hj).differentiableOn (by norm_num)
  have hDD := differentiateSum (N := N) ε (fun j => D (v j)) fun j hj =>
    (lowerOrder (l := 1) (hv j hj) le_rfl).differentiableOn (by simp)
  dsimp only at hD hDD
  dsimp only [d, I, V]
  rw [derivWithin_congr hD (hD hx), hDD hx, hD hx]
  exact cancellation ε (a x) (b x) (f x) (fun j => v j x) (fun j => D (v j) x)
    (fun j => D (D (v j)) x) (h0.2.2 x hx) N (fun j hj => (recEq j hj).2 x hx)

end JointExpansions.AN15
