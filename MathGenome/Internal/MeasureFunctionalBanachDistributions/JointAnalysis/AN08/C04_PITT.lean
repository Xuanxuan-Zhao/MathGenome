import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_PITT
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PittBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped ENNReal Topology
open Filter ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Pitt
variable {K : Type u} [RCLike K] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [Fact (1 ≤ p)] in
private lemma blockPower (hp : 0 < p.toReal) {N : ℕ → ℕ} (hN : StrictMono N)
    (z : ℕ → SequenceLp K p)
    (hz : ∀ j i, i ∉ Set.Ico (N j) (N (j+1)) → z j i = 0) (m : ℕ) :
    ‖∑ j ∈ Finset.range m, z j‖ ^ p.toReal =
      ∑ j ∈ Finset.range m, ‖z j‖ ^ p.toReal := by
  apply (lp.hasSum_norm hp _).unique
  have hs := hasSum_sum (s := Finset.range m)
    (f := fun j i => ‖z j i‖ ^ p.toReal) (a := fun j => ‖z j‖ ^ p.toReal)
    (fun j _ => lp.hasSum_norm hp (z j))
  apply hs.congr_fun
  intro i
  simp only [lp.coeFn_sum, Finset.sum_apply]
  by_cases h : ∃ j ∈ Finset.range m, z j i ≠ 0
  · obtain ⟨j, hj, hji⟩ := h
    have hj' := Set.mem_Ico.mp (not_imp_comm.mp (hz j i) hji)
    have uniq (k : ℕ) (_ : k ∈ Finset.range m) (hne : k ≠ j) : z k i = 0 := by
      apply hz
      intro hk
      rcases hne.lt_or_gt with hl | hl
      · exact hk.2.not_ge ((hN.monotone hl).trans hj'.1)
      · exact hj'.2.not_ge ((hN.monotone hl).trans hk.1)
    rw [Finset.sum_eq_single_of_mem j hj uniq,
        Finset.sum_eq_single_of_mem j hj (fun k hk hkj => by
          rw [uniq k hk hkj, norm_zero, Real.zero_rpow hp.ne'])]
  · push Not at h
    rw [Finset.sum_eq_zero h, norm_zero, Real.zero_rpow hp.ne',
      Finset.sum_eq_zero (fun j hj => by rw [h j hj, norm_zero, Real.zero_rpow hp.ne'])]

private lemma growth {a C D r s : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hr : 0 < r) (hrs : r < s)
    (h : ∀ m : ℕ, a * (m : ℝ) ^ s ≤ C * (m : ℝ) ^ r + D) : False := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hrs)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m, hm, hb⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (eventually_gt_atTop ((C + D) / a)))).exists
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm'
  have h1 := Real.one_le_rpow hm' hr.le
  change (C + D) / a < (m : ℝ) ^ (s - r) at hb
  rw [div_lt_iff₀ ha, Real.rpow_sub hm0, div_mul_eq_mul_div,
      lt_div_iff₀ (Real.rpow_pos_of_pos hm0 _)] at hb
  nlinarith [h m]

private lemma tailLimit (hqp : q < p) (hp : p ≠ ∞)
    (T : SequenceLp K p →L[K] SequenceLp K q)
    (P : ℕ → SequenceLp K p →L[K] SequenceLp K p)
    (hP : ∀ n x i, P n x i = if i < n then x i else 0) :
    Tendsto (fun n => ‖T.comp (ContinuousLinearMap.id K _ - P n)‖) atTop (𝓝 0) := by
  by_contra bad
  obtain ⟨a, N, x, y, ha, hN, hb, he⟩ := blocks K p q hqp hp T P hP bad
  have hq := (hqp.trans_le le_top).ne
  have hqr := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  have hlt := (ENNReal.toReal_lt_toReal hq hp).mpr hqp
  have hpr := hqr.trans hlt
  apply growth (C := ‖T‖) (D := ∑' j, ‖T (x j) - y j‖) ha
    (tsum_nonneg fun _ => norm_nonneg _) (inv_pos.mpr hpr)
    (by simpa only [one_div] using one_div_lt_one_div_of_lt hqr hlt)
  intro m
  have hx : ‖∑ j ∈ Finset.range m, x j‖ = (m : ℝ) ^ p.toReal⁻¹ := by
    rw [← Real.rpow_rpow_inv (norm_nonneg _) hpr.ne',
      blockPower hpr hN x (fun j => (hb j).2.1)]
    simp [fun j => (hb j).1]
  have hy : a * (m : ℝ) ^ q.toReal⁻¹ ≤ ‖∑ j ∈ Finset.range m, y j‖ := by
    apply (Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hqr).mp
    rw [Real.mul_rpow ha.le (by positivity), Real.rpow_inv_rpow (by positivity) hqr.ne',
      blockPower hqr hN y (fun j i hi => by rw [(hb j).2.2.2, ite_eq_right hi])]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range m)
      (fun j _ => Real.rpow_le_rpow ha.le (hb j).2.2.1 hqr.le)
  refine hy.trans ((norm_le_norm_add_norm_sub (T (∑ j ∈ Finset.range m, x j)) _).trans
    (add_le_add ?_ ?_))
  · exact (T.le_opNorm _).trans (by rw [hx])
  · rw [map_sum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (he.sum_le_tsum _ fun _ _ => norm_nonneg _)

theorem compact : Spec.compact.{u} := by
  intro K _ p q _ _ hqp hp T
  let R := fun i : ℕ => (lp.singleContinuousLinearMap K (fun _ : ℕ => K) p i).comp
    (lp.evalCLM K (fun _ : ℕ => K) p i)
  let P := fun n => ∑ i ∈ Finset.range n, R i
  have hP (n : ℕ) (x : SequenceLp K p) (i : ℕ) :
      P n x i = if i < n then x i else 0 := by
    unfold P
    rw [sum_apply]
    change lp.evalCLM K (fun _ : ℕ => K) p i (∑ j ∈ Finset.range n, R j x) = _
    rw [map_sum]
    change (∑ j ∈ Finset.range n, Pi.single (M := fun _ : ℕ => K) j (x j) i) = _
    simp [Pi.single_apply]
  have hc (n : ℕ) : IsCompactOperator (P n) := by
    change P n ∈ compactOperator (RingHom.id K) (SequenceLp K p) (SequenceLp K p)
    apply Submodule.sum_mem
    intro i _
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (lp.singleContinuousLinearMap K (fun _ : ℕ => K) p i)).comp_clm
      (lp.evalCLM K (fun _ : ℕ => K) p i)
  have ht : Tendsto (fun n => T.comp (P n)) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
      norm_sub_rev T] using tailLimit hqp hp T P hP
  exact isCompactOperator_of_tendsto ht (Eventually.of_forall fun n => (hc n).clm_comp T)

end JointAnalysis.AN08.Pitt
