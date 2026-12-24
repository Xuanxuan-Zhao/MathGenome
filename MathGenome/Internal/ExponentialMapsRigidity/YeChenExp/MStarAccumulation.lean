import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRepresentatives
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MStarAccumulation

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAdjacent
noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.MSingularSet (PositiveRational)

private theorem first_record_at_scale (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (hc : c ≠ 0) (hrec : Recurs c) (hr : IsScale U r)
    {C M : ℝ} (hC : 0 < C)
    (hbound : ∀ n : ℕ, 2 ≤ n → (b c (n - 1)).toReal ≤ C * (b c n).toReal)
    (hM : 0 < M) :
    ∃ (j : ℕ → ℕ) (z : ℂ),
      (∀ᶠ n in freeFilter U,
        1 ≤ j n ∧
        (∀ k : ℕ, k < j n → ENNReal.ofReal (M * r n) < b c k) ∧
        (1 / C) * M * r n ≤ (b c (j n)).toReal ∧
        (b c (j n)).toReal = ‖a c (j n)‖ ∧ ‖a c (j n)‖ ≤ M * r n) ∧
      Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z) ∧
      (1 / C) * M ≤ ‖z‖ ∧ ‖z‖ ≤ M ∧
      (∀ δ : PositiveRational, (δ.1 : ℝ) < (1 / C) * M →
        z ∈ cutoffSingularSet c U r δ) := by
  classical
  let level : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (M * r n)
  have hex (n : ℕ) : ∃ k, b c k ≤ level n :=
    (hrec.eventually_lt_const (ENNReal.ofReal_pos.mpr (mul_pos hM (hr.1 n)))).exists.imp
      fun _ hk => hk.le
  let j : ℕ → ℕ := fun n => Nat.find (hex n)
  have hj (n : ℕ) : b c (j n) ≤ level n := Nat.find_spec (hex n)
  have hfirst (n k : ℕ) (hk : k < j n) : level n < b c k :=
    lt_of_not_ge (Nat.find_min (hex n) hk)
  have hbelow : ∀ᶠ n in freeFilter U, level n < b c 1 := by
    have hzero : Tendsto level (freeFilter U) (𝓝 0) := by
      simpa [level] using ENNReal.tendsto_ofReal (tendsto_const_nhds.mul hr.2 :
        Tendsto (fun n => M * r n) (freeFilter U) (𝓝 (M * 0)))
    exact hzero.eventually_lt_const (b_positive hc 1)
  have hmarks : ∀ᶠ n in freeFilter U,
      1 ≤ j n ∧
      (∀ k : ℕ, k < j n → level n < b c k) ∧
      (1 / C) * M * r n ≤ (b c (j n)).toReal ∧
      (b c (j n)).toReal = ‖a c (j n)‖ ∧ ‖a c (j n)‖ ≤ M * r n := by
    filter_upwards [hbelow] with n hn
    have htwo : 2 ≤ j n := by
      by_contra! hlt
      exact (not_le_of_gt hn) ((b_antitone c (show j n ≤ 1 by omega)).trans (hj n))
    have hpos : 1 ≤ j n := by omega
    have hprev : level n < b c (j n - 1) := hfirst n _ (by omega)
    have hprevReal : M * r n < (b c (j n - 1)).toReal := by
      have hfin := (b_finite c (n := j n - 1) (by omega)).ne
      simpa only [level, ENNReal.toReal_ofReal (mul_pos hM (hr.1 n)).le] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).2 hprev
    have hlower : (1 / C) * M * r n ≤ (b c (j n)).toReal := by
      rw [one_div, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hC]
      exact hprevReal.le.trans (by simpa [mul_comm] using hbound (j n) htwo)
    have hrecord : b c (j n) = ENNReal.ofReal ‖a c (j n)‖ := by
      have hjmem : j n ∈ Finset.Icc 1 (j n) := Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩
      obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_inf _ ⟨j n, hjmem⟩
        (fun k => ENNReal.ofReal ‖a c k‖)
      change b c (j n) = ENNReal.ofReal ‖a c k‖ at hval
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      have heq : k = j n := by
        refine le_antisymm hk₂ (le_of_not_gt fun hlt => ?_)
        have hbk : b c k ≤ ENNReal.ofReal ‖a c k‖ :=
          Finset.inf_le (Finset.mem_Icc.mpr ⟨hk₁, le_rfl⟩)
        exact (hfirst n k hlt).not_ge (hbk.trans (hval ▸ hj n))
      simpa only [heq] using hval
    refine ⟨hpos, hfirst n, hlower, ?_, ?_⟩
    · rw [hrecord, ENNReal.toReal_ofReal (norm_nonneg _)]
    · exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hM (hr.1 n)).le).1
        (hrecord ▸ hj n)
  let K : Set ℂ := {z | (1 / C) * M ≤ ‖z‖ ∧ ‖z‖ ≤ M}
  have hmem : K ∈ U.1.map (rescaledOrbit c r j) := by
    change ∀ᶠ n in freeFilter U, rescaledOrbit c r j n ∈ K
    filter_upwards [hmarks] with n hn
    rcases hn with ⟨_, _, hlow, heq, hupp⟩
    rw [heq] at hlow
    change (1 / C) * M ≤ ‖rescaledOrbit c r j n‖ ∧ ‖rescaledOrbit c r j n‖ ≤ M
    simpa only [rescaledOrbit, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hr.1 n).le, le_div_iff₀ (hr.1 n), div_le_iff₀ (hr.1 n)]
      using And.intro hlow hupp
  have hcompact : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  obtain ⟨z, hz, hlim⟩ := hcompact.ultrafilter_le_nhds' _ hmem
  refine ⟨j, z, hmarks, hlim, hz.1, hz.2, ?_⟩
  intro δ hδ
  have hδpos : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
  apply (mem_singularSet_iff_exists_orbit_tendsto c U r _ z).2
  refine ⟨j, ?_, hlim⟩
  filter_upwards [hmarks] with n hn
  refine ⟨hn.1, (le_cutoffTime_iff c r (δ.1 : ℝ) n (j n) hrec (hr.1 n) hδpos).2 ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal (b_finite c hn.1).ne).2
    ((mul_le_mul_of_nonneg_right hδ.le (hr.1 n).le).trans hn.2.2.1)

/-- Conditional on the adjacent-return bound, each first entry yields a finite
ultralimit in all the cutoff sets at sufficiently small thresholds. -/
theorem singularCandidateSet_accumulation_conditional
    (adjacent : Specs.YeChenExp.MAdjacent.adjacent_return_bound_type) :
    Specs.YeChenExp.MStarAccumulation.singularCandidateSet_accumulation_type := by
  intro c μ U r hreg hr
  obtain ⟨C, hC, hbound⟩ := adjacent c μ hreg
  have hκ : 0 < 1 / C := one_div_pos.mpr hC
  have hentry := fun M hM => first_record_at_scale c U r hreg.1.1 hreg.2 hr hC hbound
    (M := M) hM
  have hpoint (M : ℝ) (hM : 0 < M) :
      ∃ z ∈ singularCandidateSet c U r, (1 / C) * M ≤ ‖z‖ ∧ ‖z‖ ≤ M := by
    obtain ⟨_, z, _, _, hlow, hupp, hcut⟩ := hentry M hM
    obtain ⟨q, hq₀, hq⟩ := exists_rat_btwn (mul_pos hκ hM)
    have hqpos : 0 < q := by exact_mod_cast hq₀
    let δ : PositiveRational := ⟨q, hqpos⟩
    exact ⟨z, mem_insert_of_mem _ (mem_iUnion.2 ⟨δ, hcut δ hq⟩), hlow, hupp⟩
  refine ⟨⟨1 / C, hκ, hentry⟩, ?_, ?_⟩
  · intro hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
    let M := C * (max R 0 + 1)
    have hM : 0 < M := mul_pos hC (by positivity)
    obtain ⟨z, hz, hlow, _⟩ := hpoint M hM
    have hcancel : (1 / C) * M = max R 0 + 1 := by
      dsimp [M]
      rw [← mul_assoc, one_div_mul_cancel hC.ne', one_mul]
    have hlt : R < (1 / C) * M := by
      rw [hcancel]
      linarith [le_max_left R (0 : ℝ)]
    exact hlt.not_ge (hlow.trans (hR z hz))
  · rw [accPt_iff_nhds]
    intro V hV
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨z, hz, hlow, hupp⟩ := hpoint (ε / 2) (half_pos hε)
    have hzball : z ∈ Metric.ball (0 : ℂ) ε := by
      simpa only [Metric.mem_ball, dist_zero_right] using hupp.trans_lt (half_lt_self hε)
    refine ⟨z, ⟨hsub hzball, hz⟩, ?_⟩
    exact norm_pos_iff.1 ((mul_pos hκ (half_pos hε)).trans_le hlow)

end YeChenExp

theorem _root_.«YeChenExp».«singularCandidateSet_accumulation» : _root_.«Specs».«YeChenExp».«MStarAccumulation».«singularCandidateSet_accumulation_type» :=
  @_root_.«YeChenExp».«singularCandidateSet_accumulation_conditional» (@_root_.«YeChenExp».«adjacent_return_bound»)
