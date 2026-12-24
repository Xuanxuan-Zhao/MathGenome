import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Orbit
import Mathlib.Topology.Bases

open Set Function Filter
open scoped ENNReal Topology

namespace YeChenExp

theorem b_zero (c : ℂ) : b c 0 = ⊤ := by
  simp [b]

private theorem b_le_orbit_norm (c : ℂ) {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    b c n ≤ ENNReal.ofReal ‖a c j‖ :=
  Finset.inf_le (Finset.mem_Icc.mpr ⟨hj, hjn⟩)

theorem b_antitone (c : ℂ) : Antitone (b c) := by
  intro m n hmn
  unfold b
  refine Finset.le_inf ?_
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj, hjm⟩
  exact b_le_orbit_norm c hj (hjm.trans hmn)

theorem b_finite (c : ℂ) {n : ℕ} (hn : 0 < n) : b c n < ⊤ :=
  (b_le_orbit_norm c (j := 1) Nat.one_pos hn).trans_lt ENNReal.ofReal_lt_top

theorem b_positive {c : ℂ} (hc : c ≠ 0) (n : ℕ) : 0 < b c n :=
  b_pos hc n

private theorem exists_orbit_norm_lt {c : ℂ} (hr : Recurs c) {r : ℝ≥0∞} (hr₀ : 0 < r) :
    ∃ j : ℕ, 0 < j ∧ ENNReal.ofReal ‖a c j‖ < r := by
  obtain ⟨n, hn⟩ := hr.eventually_lt_const hr₀ |>.exists
  rw [b, Finset.inf_lt_iff] at hn
  obtain ⟨j, hj, hjr⟩ := hn
  exact ⟨j, (Finset.mem_Icc.mp hj).1, hjr⟩

private theorem recurs_of_small_norms {c : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, 0 < j ∧ ‖a c j‖ < ε) : Recurs c := by
  refine ENNReal.tendsto_nhds_zero.mpr fun r hr => ?_
  obtain ⟨ε, hε, hεr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hε₀ : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨j, hj, hjε⟩ := h ε hε₀
  have hjr : ENNReal.ofReal ‖a c j‖ ≤ r := calc
    ENNReal.ofReal ‖a c j‖ ≤ ENNReal.ofReal (ε : ℝ) :=
      ENNReal.ofReal_le_ofReal hjε.le
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    _ ≤ r := hεr.le
  exact eventually_atTop.mpr ⟨j, fun n hjn => (b_le_orbit_norm c hj hjn).trans hjr⟩

theorem recurs_iff_inf_norm {c : ℂ} (_hc : c ≠ 0) :
    Recurs c ↔ (⨅ j : {n : ℕ // 0 < n}, ‖a c j.val‖) = 0 := by
  let : Nonempty {n : ℕ // 0 < n} := ⟨⟨1, Nat.one_pos⟩⟩
  have hb : BddBelow (range fun j : {n : ℕ // 0 < n} => ‖a c j.val‖) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro hr
    refine le_antisymm (le_of_not_gt ?_) (le_ciInf fun _ => norm_nonneg _)
    intro hpos
    obtain ⟨j, hj, hjlt⟩ := exists_orbit_norm_lt hr (ENNReal.ofReal_pos.mpr hpos)
    exact (not_lt_of_ge (ciInf_le hb ⟨j, hj⟩))
      ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hjlt)
  · intro hi
    apply recurs_of_small_norms
    intro ε hε
    obtain ⟨j, hj⟩ := (ciInf_lt_iff hb).mp (hi ▸ hε)
    exact ⟨j.val, j.prop, hj⟩

theorem recurs_iff_cluster {c : ℂ} (hc : c ≠ 0) :
    Recurs c ↔ MapClusterPt (0 : ℂ) atTop (a c) := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  simp only [Metric.mem_ball, dist_zero_right, frequently_atTop]
  constructor
  · intro hr ε hε N
    -- Choose the return below both the desired radius and the minimum up to time N.
    obtain ⟨j, hj, hjlt⟩ := exists_orbit_norm_lt hr
      (lt_min (ENNReal.ofReal_pos.mpr hε) (b_pos hc N))
    have hNj : N < j := lt_of_not_ge fun hjN =>
      (not_lt_of_ge (b_le_orbit_norm c hj hjN)) (hjlt.trans_le (min_le_right _ _))
    exact ⟨j, hNj.le, (ENNReal.ofReal_lt_ofReal_iff hε).mp
      (hjlt.trans_le (min_le_left _ _))⟩
  · intro h
    apply recurs_of_small_norms
    intro ε hε
    exact h ε hε 1

theorem recurs_iff_subsequence {c : ℂ} (hc : c ≠ 0) :
    Recurs c ↔ ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j, 0 < n j) ∧
      Tendsto (fun j => a c (n j)) atTop (𝓝 0) := by
  rw [recurs_iff_cluster hc]
  constructor
  · intro h
    obtain ⟨n, hn, hlim⟩ := h.tendsto_subseq
    refine ⟨fun j => n (j + 1), fun i j hij => hn (Nat.add_lt_add_right hij 1), ?_, ?_⟩
    · intro j
      exact (Nat.zero_le (n 0)).trans_lt (hn (Nat.succ_pos j))
    · exact hlim.comp (tendsto_add_atTop_nat 1)
  · rintro ⟨n, hn, _, hlim⟩
    exact MapClusterPt.of_comp hn.tendsto_atTop hlim.mapClusterPt

theorem return_predecessor {c : ℂ} (hc : c ≠ 0) {n : ℕ → ℕ}
    (hn : ∀ j, 0 < n j) (hlim : Tendsto (fun j => a c (n j)) atTop (𝓝 0)) :
    (∀ j, (a c (n j - 1)).re = Real.log ‖a c (n j) / c‖) ∧
    Tendsto (fun j => (a c (n j - 1)).re) atTop atBot := by
  have hs (j : ℕ) : n j - 1 + 1 = n j := Nat.sub_add_cancel (hn j)
  refine ⟨fun j => ?_, orbit_re_tendsto_atBot hc (n := fun j => n j - 1) ?_⟩
  · simpa only [hs] using orbit_re_log hc (n j - 1)
  · simpa only [hs] using hlim

theorem recurs_norm_unbounded {c : ℂ} (hc : c ≠ 0) (hr : Recurs c) (R : ℝ) :
    ∃ n : ℕ, R < ‖a c n‖ := by
  obtain ⟨n, hn⟩ := recurs_orbit_unbounded hc hr (-R)
  exact ⟨n, (lt_neg.mpr hn).trans_le
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _))⟩

theorem orbit_avoids_pullbacks {c x : ℂ} {Γ : Set ℂ} (hΓ : IsClosed Γ)
    (hinv : MapsTo (f c) Γ Γ) (hzero : 0 ∉ Γ)
    (hacc : MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f c)^[j] x)) (n : ℕ) :
    x ∉ ((f c)^[n]) ⁻¹' Γ := by
  intro hx
  apply hzero
  apply hΓ.mem_of_mapClusterPt hacc
  refine eventually_atTop.mpr ⟨n, fun j hnj => ?_⟩
  rw [← Nat.sub_add_cancel hnj, iterate_add_apply]
  exact (hinv.iterate (j - n)) hx

end YeChenExp
