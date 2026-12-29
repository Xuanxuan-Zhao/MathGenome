import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.OscillatoryRemainder
open MeasureTheory Filter Set Asymptotics
open scoped Topology ContDiff
namespace JointExpansions.AN15

private lemma global_bound {r : ℝ → ℂ} {p : ℝ}
    (hr : ContinuousOn r (Ioi 0)) (hz : ∀ᶠ t in atTop, r t = 0)
    (ho : r =O[𝓝[>] 0] (fun t : ℝ => t ^ p)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ‖r t‖ ≤ C * t ^ p := by
  obtain ⟨c, hc, h⟩ := ho.exists_pos
  obtain ⟨a, ha, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.bound
  obtain ⟨b, hb'⟩ := eventually_atTop.1 hz
  have hs : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht => lt_of_lt_of_le ha ht.1
  have hd : ContinuousOn (fun t : ℝ => ‖r t‖ / t ^ p) (Icc a b) :=
    (hr.norm.mono hs).div (continuousOn_id.rpow_const (fun t ht => Or.inl
      (show t ≠ 0 from (show 0 < t from hs ht).ne'))) (fun t ht =>
        (Real.rpow_pos_of_pos (hs ht) p).ne')
  obtain ⟨d, hd'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨max c d, fun t ht => ?_⟩
  have hp := Real.rpow_pos_of_pos ht p
  rcases lt_or_ge t a with hta|hta
  · have h1 : ‖r t‖ ≤ c * ‖t ^ p‖ := hb ⟨ht, hta⟩
    rw [Real.norm_of_nonneg hp.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)
  rcases le_total t b with htb|htb
  · exact (div_le_iff₀ hp).mp ((le_abs_self _).trans
      ((hd' t ⟨hta, htb⟩).trans (le_max_right ..)))
  rw [hb' t htb, norm_zero]
  exact mul_nonneg (hc.le.trans (le_max_left ..)) hp.le

private lemma tail_int {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hf : ContinuousOn f (Ioi 0)) (hz : ∀ᶠ t in atTop, f t = 0) :
    IntegrableOn f (Ioi x) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hz
  have hi : IntegrableOn f (Ioi b) :=
    integrableOn_zero.congr_fun (fun t ht => (hb t (le_of_lt ht)).symm) measurableSet_Ioi
  apply IntegrableOn.mono_set ((hf.mono (show Icc x b ⊆ Ioi (0 : ℝ) from
    fun _ ht => hx.trans_le ht.1)).integrableOn_Icc.union hi)
  intro t ht
  exact (le_or_gt t b).imp (fun h => ⟨le_of_lt ht, h⟩) id

private noncomputable def wave (z : ℂ) (t : ℝ) := Complex.exp (z * t)

private lemma wave_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (wave z) (z * wave z t) t := by
  simpa [wave, mul_comm] using!
    ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).cexp

private lemma wave_cont (z : ℂ) : Continuous (wave z) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv z t).continuousAt

private lemma wave_int {r : ℝ → ℂ} {x : ℝ} (hx : 0 < x) (z : ℂ)
    (hr : ContinuousOn r (Ioi 0)) (hz : ∀ᶠ t in atTop, r t = 0) :
    IntegrableOn (fun t => wave z t * r t) (Ioi x) := by
  apply tail_int hx ((wave_cont z).continuousOn.mul hr)
  filter_upwards [hz] with t ht
  simp [ht]

private lemma parts {x : ℝ} (hx : 0 < x) (z : ℂ) {r : ℝ → ℂ}
    (hr : ContDiffOn ℝ ∞ r (Ioi 0)) (hz : ∀ᶠ t in atTop, r t = 0)
    (hd : ContinuousOn (deriv r) (Ioi 0)) (hdz : ∀ᶠ t in atTop, deriv r t = 0) :
    z * (∫ t in Ioi x, wave z t * r t) =
      -wave z x * r x - ∫ t in Ioi x, wave z t * deriv r t := by
  have h1 := Integrable.const_mul (wave_int hx z hr.continuousOn hz) z
  have h2 := wave_int hx z hd hdz
  have h3 : Tendsto (fun t => wave z t * r t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with t ht
    simp [ht]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun t => z * (wave z t * r t) + wave z t * deriv r t)
    (a := x) (fun t ht => by
      rw [← mul_assoc]
      exact (wave_deriv z t).mul (((hr.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds (hx.trans_le ht))).hasDerivAt))
    (h1.add h2) h3
  rw [integral_add h1 h2, integral_const_mul, zero_sub, ← neg_mul] at h
  exact eq_sub_of_add_eq h

private lemma tail_bound (k : ℕ) (a : ℝ) (r : ℝ → ℂ)
    (hk : a < k) (hr : ContDiffOn ℝ ∞ r (Ioi 0)) (hz : ∀ᶠ t in atTop, r t = 0)
    (ho : ∀ j : ℕ, j ≤ k → iteratedDeriv j r =O[𝓝[>] 0] (fun t : ℝ => t ^ (a - 1 - j))) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → ∀ z : ℂ, x * ‖z‖ = 1 → (∀ t, ‖wave z t‖ = 1) →
      ‖∫ t in Ioi x, wave z t * r t‖ ≤ C * x ^ a := by
  have h0 : r =O[𝓝[>] 0] (fun t : ℝ => t ^ (a - 1)) := by simpa using ho 0 (by omega)
  obtain ⟨B, hB⟩ := global_bound hr.continuousOn hz h0
  clear h0
  induction k generalizing a r B with
  | zero =>
    have ha : a - 1 < -1 := by simp at hk; linarith
    refine ⟨-B / a, fun x hx z _ hw => ?_⟩
    refine (norm_integral_le_of_norm_le
      (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt ha hx) B) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, hw, one_mul]
      exact hB t (hx.trans ht)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hx, sub_add_cancel]
    exact le_of_eq (by ring)
  | succ k ih =>
    have hd : ContDiffOn ℝ ∞ (deriv r) (Ioi 0) :=
      hr.deriv_of_isOpen isOpen_Ioi (by simp)
    have hdz : ∀ᶠ t in atTop, deriv r t = 0 := by
      obtain ⟨b, hb⟩ := eventually_atTop.1 hz
      filter_upwards [eventually_gt_atTop b] with t ht
      have he : r =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [lt_mem_nhds ht] with u hu using hb u (le_of_lt hu)
      rw [he.deriv_eq, deriv_const]
    have hdo : ∀ j : ℕ, j ≤ k → iteratedDeriv j (deriv r) =O[𝓝[>] 0]
        (fun t : ℝ => t ^ (a - 1 - 1 - j)) := by
      intro j hj
      have hh := ho (j+1) (by omega)
      rw [iteratedDeriv_succ', Nat.cast_add, Nat.cast_one,
        show a - 1 - (↑j + 1) = a - 1 - 1 - j by ring] at hh
      exact hh
    obtain ⟨D, hD⟩ := global_bound hd.continuousOn hdz
      (p := a - 1 - 1) (by simpa using hdo 0 (by omega))
    obtain ⟨C, hC⟩ := ih (a - 1) _ (by push_cast at hk; linarith) hd hdz hdo D hD
    refine ⟨B + C, fun x hx z hzx hw => ?_⟩
    calc
      _ = x * ‖z * (∫ t in Ioi x, wave z t * r t)‖ := by rw [norm_mul, ← mul_assoc, hzx, one_mul]
      _ ≤ x * (B * x ^ (a - 1) + C * x ^ (a - 1)) := by
        rw [parts hx z hr hz hd.continuousOn hdz]
        apply mul_le_mul_of_nonneg_left _ hx.le
        refine (norm_sub_le ..).trans (add_le_add ?_ (hC x hx z hzx hw))
        rw [norm_mul, norm_neg, hw, one_mul]
        exact hB x hx
      _ = _ := by rw [Real.rpow_sub_one hx.ne']; field_simp

theorem oscillatoryRemainder (α : ℝ) (k : ℕ) (r : ℝ → ℂ) (ha : 0 < α) (hk : α < k)
    (hr : ContDiffOn ℝ ∞ r (Ioi 0)) (hz : ∀ᶠ t in atTop, r t = 0)
    (ho : ∀ j : ℕ, j ≤ k → iteratedDeriv j r =O[𝓝[>] 0] (fun t : ℝ => t ^ (α - 1 - j)))
    (s : ℝ) (hs : |s| = 1) :
    (fun L : ℝ => ∫ t in Ioi (0 : ℝ),
      Complex.exp (Complex.I * (s : ℂ) * L * t) * r t) =O[atTop]
        (fun L : ℝ => L ^ (-α)) := by
  obtain ⟨C, hC⟩ := tail_bound k α r hk hr hz ho
  obtain ⟨B, hB⟩ := global_bound hr.continuousOn hz
    (p := α - 1) (by simpa using ho 0 (by omega))
  apply IsBigO.of_bound (B / α + C)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let x := L⁻¹
  let z := Complex.I * (s : ℂ) * L
  have hx : 0 < x := inv_pos.mpr hL
  have hw : ∀ t, ‖wave z t‖ = 1 := by
    intro t
    simp [wave, z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hzx : x * ‖z‖ = 1 := by
    simp [x, z, norm_mul, Real.norm_eq_abs, hs, abs_of_pos hL, hL.ne']
  have he : -1 < α - 1 := by linarith
  have hi : IntegrableOn (fun t : ℝ => t ^ (α - 1)) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
      (intervalIntegral.intervalIntegrable_rpow' he)
  have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 x),
      ‖wave z t * r t‖ ≤ B * t ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, hw, one_mul]
    exact hB t ht.1
  have hf : IntegrableOn (fun t => wave z t * r t) (Ioc 0 x) :=
    (Integrable.const_mul hi B).mono'
      (((wave_cont z).continuousOn.mul (hr.continuousOn.mono
        (show Ioc 0 x ⊆ Ioi (0 : ℝ) from fun _ ht => ht.1))).aestronglyMeasurable
          measurableSet_Ioc) hb
  have hn : ‖∫ t in Ioc 0 x, wave z t * r t‖ ≤ B / α * x ^ α := by
    refine (norm_integral_le_of_norm_le (Integrable.const_mul hi B) hb).trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le,
      integral_rpow (Or.inl he), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    exact le_of_eq (by ring)
  change ‖∫ t in Ioi (0 : ℝ), wave z t * r t‖ ≤ (B / α + C) * ‖L ^ (-α)‖
  have hd : Disjoint (Ioc 0 x) (Ioi x) :=
    Set.disjoint_left.mpr fun _ h1 h2 => (not_lt_of_ge h1.2) h2
  rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union hd measurableSet_Ioi hf
    (wave_int hx z hr.continuousOn hz), Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.rpow_neg hL.le, ← Real.inv_rpow hL.le, add_mul]
  exact (norm_add_le ..).trans (add_le_add hn (hC x hx z hzx hw))

end JointExpansions.AN15
