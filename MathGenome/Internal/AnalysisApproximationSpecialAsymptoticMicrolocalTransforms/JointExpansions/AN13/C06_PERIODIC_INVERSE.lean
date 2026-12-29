import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_PERIODIC_INVERSE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.PeriodicSum
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_PERIODIC_JACKSON
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Batteries.Tactic.OpenPrivate

open scoped ENNReal
namespace JointExpansions.AN13.Periodic
open private power_bound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_MODULUS

private lemma modulusMono {K X : Type} [RCLike K] [NormedAddCommGroup X] [NormedSpace K X]
    (T : ℝ → Module.End K X) (hi : ∀ h x, ‖T h x‖ = ‖x‖) (r : ℕ) (f : X)
    (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
    (⨆ h : {h : ℝ // |h| ≤ u}, ‖((T h - 1)^r) f‖) ≤
    (⨆ h : {h : ℝ // |h| ≤ v}, ‖((T h - 1)^r) f‖) := by
  have : Nonempty {h : ℝ // |h| ≤ u} := ⟨0, by simpa using hu.le⟩
  have hb : BddAbove (Set.range fun h : {h : ℝ // |h| ≤ v} => ‖((T h - 1)^r) f‖) := by
    refine ⟨2^r * ‖f‖, ?_⟩
    rintro _ ⟨h,rfl⟩
    refine power_bound (T h - 1) 2 (by norm_num) ?_ r f
    intro y
    simpa only [LinearMap.sub_apply, Module.End.one_apply, hi, two_mul] using norm_sub_le (T h y) y
  exact ciSup_le fun h => le_ciSup hb ⟨h.val,h.property.trans huv⟩

-- Apply Bernoulli with the smaller exponent to the ratio of consecutive integers.
private lemma powerStep (x b : ℝ) (hx : 0 ≤ x) (hb : 0 < b) :
    min b 1 * (x+1) ^ (b-1) ≤ (x+1)^b - x^b := by
  have hp : 0 < x+1 := by linarith
  have hq : x / (x+1) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  have hm : 0 ≤ min b 1 := by positivity
  have h := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hx hp.le) hq hm (min_le_left b 1)
  have h' := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x / (x+1) - 1 by linarith [div_nonneg hx hp.le]) hm (min_le_right b 1)
  rw [show 1 + (x / (x+1) - 1) = x / (x+1) by ring] at h'
  have H := h.trans h'
  rw [Real.div_rpow hx hp.le, div_le_iff₀ (by positivity : 0 < (x+1)^b)] at H
  rw [Real.rpow_sub_one hp.ne']
  refine le_sub_comm.mpr (H.trans (le_of_eq ?_))
  field_simp
  ring

private lemma weightedRate (r : ℕ) (hr : 1 ≤ r) (a : ℝ) (ha : 0 < a) (har : a < r)
    (E : ℕ → ℝ) (A : ℝ) (hA : 0 < A)
    (he : ∀ k : ℕ, 1 ≤ k → E k ≤ A * (1 / (k : ℝ)) ^ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n+1), ((k : ℝ)+1)^(r-1) * E k ≤ C * (n : ℝ)^((r : ℝ)-a) := by
  let b := (r : ℝ) - a
  have hb : 0 < b := sub_pos.mpr har
  let M := |E 0| + A * 2^a
  have hM : 0 < M := by unfold M; positivity
  have shift (k : ℕ) : E k ≤ M / ((k : ℝ)+1)^a := by
    by_cases hk : k = 0
    · subst k
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    refine (he k (Nat.one_le_iff_ne_zero.mpr hk)).trans ?_
    have h : 1 / (k : ℝ) ≤ 2 / ((k : ℝ)+1) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h ha.le) hA.le).trans ?_
    rw [Real.div_rpow (by norm_num) (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
  let m := min b 1
  have hm : 0 < m := by unfold m; positivity
  refine ⟨M / m * 2^b, by positivity, fun n hn => ?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), M / m * (((↑(k+1) : ℝ)^b) - (k : ℝ)^b) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul_of_nonneg_left (shift k) (by positivity : 0 ≤ ((k : ℝ)+1)^(r-1))).trans ?_
      calc
        _ = M / m * (m * ((k : ℝ)+1)^(b-1)) := by
          rw [show b-1 = ((r-1 : ℕ) : ℝ)-a by
                rw [Nat.cast_sub hr, Nat.cast_one]; unfold b; ring,
              Real.rpow_sub (by positivity), Real.rpow_natCast]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (powerStep _ b (by positivity) hb) (by positivity)
    _ = M / m * ((n : ℝ)+1)^b := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => (k : ℝ)^b)]
      simp [Real.zero_rpow hb.ne']
    _ ≤ M / m * (2 * (n : ℝ))^b := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      gcongr
      linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc]

private lemma rates (r : ℕ) (hr : 1 ≤ r) (a : ℝ) (ha : 0 < a) (har : a < r)
    (D J : ℝ) (hD : 0 < D) (hJ : 0 < J) (E : ℕ → ℝ) (W : ℝ → ℝ)
    (mono : ∀ u v, 0 < u → u ≤ v → W u ≤ W v)
    (inv : ∀ n : ℕ, 1 ≤ n → W (1 / (n : ℝ)) ≤ D * (1 / (n : ℝ)) ^ r *
      ∑ k ∈ Finset.range (n+1), ((k : ℝ)+1)^(r-1) * E k)
    (jack : ∀ n : ℕ, 1 ≤ n → E n ≤ J * W (1 / (n : ℝ))) :
    Specs.JointExpansions.AN13.Periodic.inverseRates a E W := by
  constructor
  · rintro ⟨A,hA,he⟩
    obtain ⟨C,hC,hS⟩ := weightedRate r hr a ha har E A hA he
    refine ⟨D*C*2^a, by positivity, fun t ht ht1 => ?_⟩
    let n := ⌊1/t⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ ht, one_mul]; exact ht1)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) := by linarith
    have hlow : t ≤ 1 / (n : ℝ) := by
      rw [le_div_iff₀ hp, mul_comm]
      exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
    have hhigh : 1 / (n : ℝ) ≤ 2*t := by
      have h : 1/t < (n : ℝ)+1 := Nat.lt_floor_add_one _
      rw [div_le_iff₀ hp]
      nlinarith [(div_lt_iff₀ ht).mp h, mul_le_mul_of_nonneg_right hn' ht.le]
    refine (mono _ _ ht hlow).trans ((inv n hn).trans ?_)
    calc
      _ ≤ D * (1 / (n : ℝ))^r * (C * (n : ℝ)^((r : ℝ)-a)) :=
        mul_le_mul_of_nonneg_left (hS n hn) (by positivity)
      _ = D*C*(1 / (n : ℝ))^a := by
        rw [Real.rpow_sub hp, Real.rpow_natCast, div_pow, one_pow,
          Real.div_rpow zero_le_one hp.le, Real.one_rpow]
        field_simp
      _ ≤ D*C*(2*t)^a := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) ht.le, ← mul_assoc]
  · rintro ⟨B,hB,hw⟩
    refine ⟨J*B, by positivity, fun n hn => ?_⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [mul_assoc]
    exact (jack n hn).trans (mul_le_mul_of_nonneg_left
      (hw _ (by positivity) (one_div_le_one_div_of_le zero_lt_one hn' |>.trans (by norm_num))) hJ.le)

set_option maxHeartbeats 1200000 in
theorem periodicInverse : Specs.JointExpansions.AN13.Periodic.periodicInverse := by
  refine ⟨periodicSum, ?_⟩
  intro r hr a ha har
  obtain ⟨D,hD,hs⟩ := periodicSum r hr
  obtain ⟨J,hJ,hj⟩ := periodicJackson r hr
  have applyRates := rates r hr a ha har D J hD hJ
  refine ⟨fun f => ?_, fun f => ?_, ?_⟩
  · exact applyRates (fun k => realErrorSup k f) (modulusSup r f)
      (modulusMono (K := ℝ) (X := XSup ℝ) translateSup norm_translateSup r f)
      (fun n hn => (hs n hn).1 f) (fun n hn => (hj n hn).2.1 f)
  · exact applyRates (fun k => complexErrorSup k f) (modulusSup r f)
      (modulusMono (K := ℂ) (X := XSup ℂ) translateSup norm_translateSup r f)
      (fun n hn => (hs n hn).2.1 f) (fun n hn => (hj n hn).2.2 f)
  intro p _ _
  constructor
  · intro f
    exact applyRates (fun k => realErrorLp p k f) (modulusLp p r f)
      (modulusMono (K := ℝ) (X := XLp ℝ p) (translateLp p) (norm_translateLp p) r f)
      (fun n hn => ((hs n hn).2.2 p).1 f) (fun n hn => ((hj n hn).1 p).1 f)
  · intro f
    exact applyRates (fun k => complexErrorLp p k f) (modulusLp p r f)
      (modulusMono (K := ℂ) (X := XLp ℂ p) (translateLp p) (norm_translateLp p) r f)
      (fun n hn => ((hs n hn).2.2 p).2 f) (fun n hn => ((hj n hn).1 p).2 f)

end JointExpansions.AN13.Periodic
