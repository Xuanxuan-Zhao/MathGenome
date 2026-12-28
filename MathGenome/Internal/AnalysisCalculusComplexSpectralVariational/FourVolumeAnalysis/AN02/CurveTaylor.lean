import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C01_08
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set

namespace FourVolumeAnalysis.AN02

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem unitFTC {g v : ℝ → F} (hg : ContinuousOn g (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (v t) t) :
    g 1 - g 0 = (∫ t in (0 : ℝ)..1, v t) :=
  (segmentFundamentalTheorem.2 zero_lt_one v hv).2.2.2.2.2.2.2 g hg hd

private theorem weightedStep (k : ℕ) {g v : ℝ → F}
    (hg : ContinuousOn g (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (v t) t) :
    (∫ t in (0 : ℝ)..1, (1-t)^(k+1) • v t) =
      ((k+1 : ℕ) : ℝ) • (∫ t in (0 : ℝ)..1, (1-t)^k • g t) - g 0 := by
  let c : ℝ := ↑(k+1 : ℕ)
  have hw (n : ℕ) : ContinuousOn (fun t : ℝ => (1-t)^n) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).pow n
  have ha : ContinuousOn (fun t => (1-t)^(k+1) • v t) (Icc 0 1) := (hw (k+1)).smul hv
  have hb := (hw k).smul hg
  have hc : ContinuousOn (fun t => c • ((1-t)^k • g t)) (Icc 0 1) :=
    continuousOn_const.smul hb
  have h := unitFTC (g := fun t => (1-t)^(k+1) • g t)
    (v := fun t => (1-t)^(k+1) • v t - c • ((1-t)^k • g t))
    ((hw (k+1)).smul hg) (ha.sub hc) (by
    intro t ht
    have d := (((hasDerivAt_id' t).const_sub (1 : ℝ)).pow (k+1)).smul (hd t ht)
    simpa only [Pi.smul_apply, Pi.pow_apply, Pi.sub_apply, Nat.add_sub_cancel,
      mul_neg_one, neg_smul, mul_smul, sub_eq_add_neg, c] using! d)
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable_of_Icc zero_le_one)
    (hc.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_smul] at h
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_smul, sub_zero, one_pow,
    one_smul, zero_sub] at h
  exact sub_eq_iff_eq_add.mp h.symm |>.trans (by rw [add_comm, sub_eq_add_neg])

theorem curveTaylor :
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (g : ℕ → ℝ → F),
    (∀ j ≤ k + 1, ContinuousOn (g j) (Icc 0 1)) →
    (∀ j ≤ k, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (g j) (g (j+1) t) t) →
    g 0 1 - (∑ j ∈ Finset.range (k+1), (j.factorial : ℝ)⁻¹ • g j 0) =
      (k.factorial : ℝ)⁻¹ • (∫ t in (0 : ℝ)..1, (1-t)^k • g (k+1) t) := by
  intro E _ _ _ k g hg hd
  induction k with
  | zero =>
    simpa using unitFTC (hg 0 (by decide)) (hg 1 (by decide)) (hd 0 le_rfl)
  | succ k ih =>
    have prev := ih (fun j hj => hg j (Nat.le.step hj)) (fun j hj => hd j (Nat.le.step hj))
    have hn : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ← sub_sub, prev,
      weightedStep k (hg (k+1) (Nat.le_succ _)) (hg (k+1+1) le_rfl) (hd (k+1) le_rfl),
      smul_sub, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
      inv_mul_cancel_right₀ hn]

end FourVolumeAnalysis.AN02
