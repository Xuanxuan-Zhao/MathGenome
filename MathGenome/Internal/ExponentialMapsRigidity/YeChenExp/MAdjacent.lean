import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoTriple
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfInverse

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoTriple
noncomputable section

open Filter Function Set
open scoped ENNReal Topology Asymptotics

namespace YeChenExp

private theorem b_succ_min (c : ℂ) (m : ℕ) :
    b c (m + 1) = min (b c m) (ENNReal.ofReal ‖a c (m + 1)‖) := by
  have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  simp only [b, hI, Finset.inf_insert, inf_comm]

/-- Inside the avoidance disk, the lift reaches every smaller positive radius
while the final image keeps the modulus of the singular return. -/
private theorem lift_at_radius {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {δ r : ℝ} (hr : 0 < r) (hrδ : r < δ * (b c m).toReal)
    (ha : ‖a c (m + 1)‖ < (b c m).toReal)
    (havoid : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ z : ℂ,
      δ * (b c m).toReal ≤ max ‖z‖ ‖(f c)^[j] z‖) :
    ∃ z : ℂ, ‖z‖ = r ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → δ * (b c m).toReal ≤ ‖(f c)^[j] z‖) ∧
      ‖(f c)^[m + 1] z‖ = ‖a c (m + 1)‖ := by
  let M := (b c m).toReal
  let w := a c m
  have hM : 0 < M := ha.trans_le' (norm_nonneg _)
  have hfin : b c m ≠ ⊤ := (b_finite c hm).ne
  have hw : w ∈ returnHalfPlane c M :=
    (mem_returnHalfPlane_iff hc hM).mpr (by
      change ‖f c (a c m)‖ < (b c m).toReal
      simpa only [a, iterate_succ_apply'] using ha)
  obtain ⟨g, hg, _, _⟩ := exists_halfPlaneInverse hc hM (Nat.succ_le_succ (Nat.zero_le m))
    (by change ENNReal.ofReal (b c m).toReal ≤ b c m; rw [ENNReal.ofReal_toReal hfin])
    hw (show (f c)^[m + 1 - 1] 0 = w by simp [w, a])
  let p (t : ℝ) := w + (t : ℂ) * Complex.I
  have hre (t : ℝ) : (p t).re = w.re := by simp [p, Complex.mul_re]
  have hp (t : ℝ) : p t ∈ returnHalfPlane c M := by
    change (p t).re < Real.log (M / ‖c‖)
    rw [hre]
    exact hw
  have hright (t : ℝ) : (f c)^[m] (g (p t)) = p t := by
    exact hg.2.2.2 (hp t)
  have hcont : Continuous (fun t => ‖g (p t)‖) := by
    have hgc : ContinuousOn g (returnHalfPlane c M) :=
      fun z hz => (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt
    have hpc : Continuous p := by dsimp [p]; fun_prop
    exact (hgc.comp_continuous hpc hp).norm
  have hf : Continuous (f c) := continuous_const.mul Complex.continuous_exp
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) r).image
    (hf.iterate m)).isBounded.exists_norm_le
  let T := max 0 (B - w.im + 1)
  have hT : 0 ≤ T := le_max_left _ _
  have hlarge : r < ‖g (p T)‖ := by
    by_contra! hsmall
    have hmem : g (p T) ∈ Metric.closedBall (0 : ℂ) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsmall
    have hbound := hB (p T) ⟨g (p T), hmem, hright T⟩
    have him : (p T).im = w.im + T := by simp [p, Complex.mul_im]
    have himle := (le_abs_self (p T).im).trans (Complex.abs_im_le_norm (p T))
    have hTle : B - w.im + 1 ≤ T := le_max_right _ _
    linarith
  have hzero : ‖g (p 0)‖ = 0 := by simpa [p] using congrArg norm hg.2.1
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT hcont.continuousOn
    (show r ∈ Icc ‖g (p 0)‖ ‖g (p T)‖ from ⟨by rw [hzero]; exact hr.le, hlarge.le⟩)
  change ‖g (p t)‖ = r at ht
  refine ⟨g (p t), ht, ?_, ?_⟩
  · intro j hj hjm
    have h := havoid j hj hjm (g (p t))
    rw [ht] at h
    exact (le_max_iff.mp h).resolve_left (not_le_of_gt hrδ)
  · rw [iterate_succ_apply', hright]
    rw [show a c (m + 1) = f c w from iterate_succ_apply' _ _ _]
    simp only [f, norm_mul, Complex.norm_exp, hre]


private theorem b_toReal_pos {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    0 < (b c m).toReal :=
  ENNReal.toReal_pos (b_positive hc m).ne' (b_finite c hm).ne

private theorem b_toReal_le {c : ℂ} {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (b c m).toReal ≤ ‖a c j‖ := by
  have h : b c m ≤ ENNReal.ofReal ‖a c j‖ :=
    Finset.inf_le (Finset.mem_Icc.mpr ⟨hj, hjm⟩)
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem small_records_of_no_bound {c : ℂ} (hc : c ≠ 0) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1)
    (h : ∀ C : ℝ, 0 < C → ∃ n : ℕ, 2 ≤ n ∧
      C * (b c n).toReal < (b c (n - 1)).toReal) (k : ℕ) :
    ∃ m : ℕ, max 1 k ≤ m ∧
      ‖a c (m + 1)‖ < (η / ((k : ℝ) + 1)) * (b c m).toReal := by
  let K := max 1 k
  have hK : 1 ≤ K := le_max_left _ _
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hden : 0 < (k : ℝ) + 1 := by positivity
  let ε := min (η / ((k : ℝ) + 1)) ((b c K).toReal / ‖c‖)
  have hε : 0 < ε := lt_min (div_pos hη hden) (div_pos (b_toReal_pos hc hK) hcpos)
  have hε₁ : ε ≤ 1 := (min_le_left _ _).trans
    ((div_le_iff₀ hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  obtain ⟨n, hn, hlt⟩ := h ε⁻¹ (inv_pos.mpr hε)
  let m := n - 1
  have hmn : m + 1 = n := Nat.sub_add_cancel (by omega)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hbad : (b c (m + 1)).toReal < ε * (b c m).toReal := by
    rw [hmn]
    rw [← div_eq_inv_mul] at hlt
    simpa only [m, mul_comm] using (div_lt_iff₀ hε).mp hlt
  rw [b_succ_min, ENNReal.toReal_min (b_finite c hm).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (norm_nonneg _)] at hbad
  have hεb : ε * (b c m).toReal ≤ (b c m).toReal := by
    simpa using mul_le_mul_of_nonneg_right hε₁ (ENNReal.toReal_nonneg (a := b c m))
  have ha : ‖a c (m + 1)‖ < ε * (b c m).toReal := by
    rcases min_lt_iff.mp hbad with hleft | hright
    · exact False.elim (not_lt_of_ge hεb hleft)
    · exact hright
  have hmK : K ≤ m := by
    by_contra! hmk
    have hlower : (b c K).toReal ≤ ‖a c (m + 1)‖ :=
      b_toReal_le (by omega) (by omega)
    have hupper : (b c m).toReal ≤ ‖c‖ := by
      simpa [a, f] using (b_toReal_le (c := c) le_rfl hm)
    have ht : ε * (b c m).toReal ≤ (b c K).toReal := calc
      _ ≤ ε * ‖c‖ := mul_le_mul_of_nonneg_left hupper hε.le
      _ ≤ ((b c K).toReal / ‖c‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hcpos.le
      _ = _ := div_mul_cancel₀ _ hcpos.ne'
    exact (not_lt_of_ge hlower) (ha.trans_le ht)
  exact ⟨m, hmK, ha.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg)⟩


open Specs.YeChenExp.MThreeData

private theorem marks_at_record {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsmall : ‖a c (m + 1)‖ < δ * (b c m).toReal / 16)
    (havoid : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ z : ℂ,
      δ * (b c m).toReal ≤ max ‖z‖ ‖(f c)^[j] z‖) :
    ∃ s : ThreeMarkedOrbitData,
      s.a = ‖a c (m + 1)‖ ∧ s.b = δ * (b c m).toReal ∧
      ‖s.z 0‖ = d s ∧ ‖s.z 1‖ = 2 * d s ∧
      d s ≤ ‖s.z 0 - s.z 1‖ ∧ ‖s.z 0 - s.z 1‖ ≤ 3 * d s ∧
      ‖s.z 2‖ = Q s ∧
      ∀ i : Fin 3, 2 ≤ s.duration i ∧
        (∀ j : ℕ, 1 ≤ j → j < s.duration i → s.b ≤ ‖(f c)^[j] (s.z i)‖) ∧
        ‖(f c)^[s.duration i] (s.z i)‖ ≤ s.a := by
  let A := ‖a c (m + 1)‖
  let B := δ * (b c m).toReal
  let q := Real.sqrt (A * B)
  let r := Real.sqrt (A * q)
  have hA : 0 < A := norm_pos_iff.mpr (iterate_ne_zero hc (by omega) 0)
  have hB : 0 < B := mul_pos hδ (b_toReal_pos hc hm)
  have hq : 0 < q := Real.sqrt_pos_of_pos (mul_pos hA hB)
  have hr : 0 < r := Real.sqrt_pos_of_pos (mul_pos hA hq)
  have hAB : A < B / 16 := hsmall
  have hqB : q < B / 4 := by
    apply (Real.sqrt_lt (mul_nonneg hA.le hB.le) (by positivity)).mpr
    nlinarith [mul_lt_mul_of_pos_right hAB hB]
  have hqSq : q ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA.le hB.le)
  have hAq : A ≤ q := by
    nlinarith [mul_pos hA (show 0 < B - A by linarith), sq_nonneg (q - A)]
  have hrq : r ≤ q := by
    dsimp [r]
    calc
      Real.sqrt (A * q) ≤ Real.sqrt (q * q) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAq hq.le)
      _ = q := Real.sqrt_mul_self hq.le
  have ha : A < (b c m).toReal := by
    have hble : B ≤ (b c m).toReal := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hδ₁ (ENNReal.toReal_nonneg (a := b c m))
    linarith
  obtain ⟨x, hx, hxm, hxa⟩ := lift_at_radius hc hm hr (show r < B by linarith) ha havoid
  obtain ⟨y, hy, hym, hya⟩ := lift_at_radius hc hm (show 0 < 2 * r by positivity)
    (show 2 * r < B by linarith) ha havoid
  obtain ⟨z, hz, hzm, hza⟩ := lift_at_radius hc hm hq (show q < B by linarith) ha havoid
  let s : ThreeMarkedOrbitData := ⟨A, B, ![x, y, z], fun _ => m + 1⟩
  refine ⟨s, rfl, rfl, hx, hy, ?_, ?_, hz, ?_⟩
  · change r ≤ ‖x - y‖
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev y x, hy, hx] at h
    linarith
  · change ‖x - y‖ ≤ 3 * r
    have h := norm_sub_le x y
    rw [hx, hy] at h
    linarith
  · intro i
    have hn : 2 ≤ m + 1 := by omega
    have hj' : ∀ j < m + 1, j ≤ m := by omega
    fin_cases i
    · exact ⟨hn, fun j hj hjm => hxm j hj (hj' j hjm), hxa.le⟩
    · exact ⟨hn, fun j hj hjm => hym j hj (hj' j hjm), hya.le⟩
    · exact ⟨hn, fun j hj hjm => hzm j hj (hj' j hjm), hza.le⟩


private theorem exists_three_marks_of_no_adjacent_bound
    (havoid : Specs.YeChenExp.MAvoid.disk_avoidance_type)
    {c : ℂ} {μ : ℂ → ℂ} (hcμ : Specs.YeChenExp.MRegime.MRegime c μ)
    (h : ∀ C : ℝ, 0 < C → ∃ n : ℕ, 2 ≤ n ∧
      C * (b c n).toReal < (b c (n - 1)).toReal) :
    ∃ s : ℕ → ThreeMarkedOrbitData, Admissible (⟨c, hcμ.1.1⟩) atTop s := by
  have hc : c ≠ 0 := hcμ.1.1
  obtain ⟨δ₀, hδ₀, havoid₀⟩ := havoid c μ hcμ
  let δ := min 1 δ₀
  have hδ : 0 < δ := lt_min zero_lt_one hδ₀
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hav (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) (z : ℂ) :
      δ * (b c N).toReal ≤ max ‖z‖ ‖(f c)^[j] z‖ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg).trans
      (havoid₀ N j hj hjN z)
  have hη : 0 < δ / 16 := by positivity
  have hη₁ : δ / 16 ≤ 1 := by linarith
  choose m hm ha using small_records_of_no_bound hc hη hη₁ h
  have hden (k : ℕ) : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm₁ (k : ℕ) : 1 ≤ m k := (le_max_left _ _).trans (hm k)
  have hsmall (k : ℕ) : ‖a c (m k + 1)‖ < δ * (b c (m k)).toReal / 16 := by
    refine (ha k).trans_le ?_
    calc
      _ ≤ (δ / 16) * (b c (m k)).toReal :=
        mul_le_mul_of_nonneg_right (div_le_self hη.le (hden k)) ENNReal.toReal_nonneg
      _ = _ := by ring
  choose s hsA hsB hx hy hdist₁ hdist₂ hz horbit using fun k =>
    marks_at_record hc (hm₁ k) hδ hδ₁ (hsmall k) (hav (m k))
  refine ⟨s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm_top : Tendsto m atTop atTop :=
      tendsto_atTop.mpr fun n => eventually_atTop.mpr
        ⟨n, fun k hnk => hnk.trans ((le_max_right 1 k).trans (hm k))⟩
    have hb := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hcμ.2.comp hm_top)
    have hlim := hb.const_mul δ
    simp only [Function.comp_def, ENNReal.toReal_zero, mul_zero] at hlim
    rw [show (fun k => (s k).b) = (fun k => δ * (b c (m k)).toReal) from funext hsB]
    exact hlim
  · exact Eventually.of_forall fun k =>
      ⟨by rw [hsA]; exact norm_pos_iff.mpr (iterate_ne_zero hc (Nat.succ_pos _) 0),
        by rw [hsB]; exact mul_pos hδ (b_toReal_pos hc (hm₁ k))⟩
  · apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    filter_upwards [hinv.eventually_lt_const hε] with k hk
    rw [hsA, hsB, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hδ.le ENNReal.toReal_nonneg)]
    refine (ha k).le.trans ?_
    have hh : (δ / 16) / ((k : ℝ) + 1) ≤ ε * δ := calc
      _ = ((k : ℝ) + 1)⁻¹ * (δ / 16) := div_eq_inv_mul _ _
      _ ≤ ε * (δ / 16) := mul_le_mul_of_nonneg_right hk.le hη.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh ENNReal.toReal_nonneg
  · have hEq : (fun k => ‖(s k).z 0‖) = (fun k => d (s k)) := funext hx
    rw [hEq]
    exact ⟨⟨1, zero_lt_one, Eventually.of_forall fun _ => by simp⟩,
      ⟨1, zero_lt_one, Eventually.of_forall fun _ => by simp⟩⟩
  · exact ⟨⟨2, by norm_num, Eventually.of_forall fun k => (hy k).le⟩,
      ⟨1, zero_lt_one, Eventually.of_forall fun k => by
        change d (s k) ≤ 1 * ‖(s k).z 1‖
        rw [hy, one_mul]
        have hd : 0 ≤ d (s k) := Real.sqrt_nonneg _
        linarith⟩⟩
  · exact ⟨⟨3, by norm_num, Eventually.of_forall hdist₂⟩,
      ⟨1, zero_lt_one, Eventually.of_forall fun k => by simpa using hdist₁ k⟩⟩
  · have hEq : (fun k => ‖(s k).z 2‖) = (fun k => Q (s k)) := funext hz
    rw [hEq]
    exact ⟨⟨1, zero_lt_one, Eventually.of_forall fun _ => by simp⟩,
      ⟨1, zero_lt_one, Eventually.of_forall fun _ => by simp⟩⟩
  · exact Eventually.of_forall horbit

/-- The adjacent-return bound (14.7) follows from disk avoidance and the
three-marked-orbit obstruction. -/
theorem adjacent_return_bound_of_no_three_marked_orbits
    (havoid : Specs.YeChenExp.MAvoid.disk_avoidance_type)
    (htriple : Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type) :
    Specs.YeChenExp.MAdjacent.adjacent_return_bound_type := by
  intro c μ hcμ
  by_contra! h
  have h' : ∀ C : ℝ, 0 < C → ∃ n : ℕ, 2 ≤ n ∧
      C * (b c n).toReal < (b c (n - 1)).toReal := h
  exact htriple ⟨c, hcμ.1.1⟩ μ hcμ (exists_three_marks_of_no_adjacent_bound havoid hcμ h')

end YeChenExp

theorem _root_.«YeChenExp».«adjacent_return_bound» : _root_.«Specs».«YeChenExp».«MAdjacent».«adjacent_return_bound_type» :=
  @_root_.«YeChenExp».«adjacent_return_bound_of_no_three_marked_orbits» (@_root_.«YeChenExp».«disk_avoidance») (@_root_.«YeChenExp».«no_three_marked_orbits»)
