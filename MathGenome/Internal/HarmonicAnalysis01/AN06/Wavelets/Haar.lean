import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.MultiresolutionBasis
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.Haar
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace AN06.Wavelets

abbrev haarCell := Specs.haarCell
abbrev haarScaling := Specs.haarScaling
abbrev haarWavelet := Specs.haarWavelet
abbrev haarLevel := Specs.haarLevel
abbrev haarProjection := Specs.haarProjection

private theorem cell_measurable (j k : ℤ) : MeasurableSet (haarCell j k) := measurableSet_Ico

private theorem cell_volume (j k : ℤ) :
    volume (haarCell j k) = ENNReal.ofReal ((2 : ℝ) ^ (-j)) := by
  unfold haarCell Specs.haarCell
  rw [Real.volume_Ico]
  congr 1
  ring

private theorem cell_measureReal (j k : ℤ) :
    volume.real (haarCell j k) = (2 : ℝ) ^ (-j) := by
  rw [measureReal_def, cell_volume, ENNReal.toReal_ofReal (by positivity)]

private theorem mem_cell_iff (j k : ℤ) (x : ℝ) :
    x ∈ haarCell j k ↔ (2 : ℝ) ^ j * x - (k : ℝ) ∈ Ico (0 : ℝ) 1 := by
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  change _ ≤ x ∧ x < _ ↔ _
  rw [zpow_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hp, lt_div_iff₀ hp]
  simp only [mem_Ico, sub_nonneg, sub_lt_iff_lt_add, mul_comm x, add_comm (1 : ℝ)]

private theorem exists_mem_cell (j : ℤ) (x : ℝ) : ∃ k : ℤ, x ∈ haarCell j k := by
  refine ⟨⌊(2 : ℝ) ^ j * x⌋, (mem_cell_iff _ _ _).2 ⟨?_, ?_⟩⟩
  · exact sub_nonneg.mpr (Int.floor_le _)
  · exact sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Int.lt_floor_add_one ((2 : ℝ) ^ j * x))

private theorem cell_disjoint (j : ℤ) {k l : ℤ} (h : k ≠ l) :
    Disjoint (haarCell j k) (haarCell j l) := by
  have hp : 0 < (2 : ℝ) ^ (-j) := by positivity
  rcases lt_or_gt_of_ne h with hkl | hlk
  · refine Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge (hy.1.trans' ?_)) hx.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ l by omega)) hp.le
  · refine Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge (hx.1.trans' ?_)) hy.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show l + 1 ≤ k by omega)) hp.le

private theorem cell_split (j k : ℤ) :
    haarCell j k = haarCell (j + 1) (2 * k) ∪ haarCell (j + 1) (2 * k + 1) := by
  have hp : 0 < (2 : ℝ) ^ (-j) := by positivity
  have hpow : (2 : ℝ) ^ (-(j + 1)) = (2 : ℝ) ^ (-j) / 2 := by
    rw [show -(j + 1) = -j - 1 by omega, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  simp only [haarCell, Specs.haarCell, hpow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  ring_nf
  rw [Ico_union_Ico_eq_Ico] <;> linarith

private theorem level_monotone : Monotone haarLevel := by
  apply monotone_int_of_le_succ
  intro j f hf l
  let k := l / 2
  obtain ⟨c, hc⟩ := hf k
  refine ⟨c, ae_mono (Measure.restrict_mono_set volume ?_) hc⟩
  change haarCell (j + 1) l ⊆ haarCell j k
  rw [cell_split j k]
  have hl : l = 2 * k ∨ l = 2 * k + 1 := by dsimp [k]; omega
  rcases hl with h | h
  · rw [h]; exact subset_union_left
  · rw [h]; exact subset_union_right

/-- An L² limit has an a.e. convergent subsequence. On a positive-measure
cell, its limit has the same value wherever that subsequence converges. -/
private theorem level_closed (j : ℤ) : IsClosed (haarLevel j : Set L2) := by
  apply IsSeqClosed.isClosed
  intro u f hu hlim k
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  choose c hc using fun n => (hu (ns n) : u (ns n) ∈ haarLevel j) k
  have h : ∀ᵐ x ∂volume.restrict (haarCell j k),
      ∀ n, u (ns n) x = c n := ae_all_iff.mpr hc
  have hlim' := ae_restrict_of_ae (s := haarCell j k) hns
  have : (ae (volume.restrict (haarCell j k))).NeBot :=
    ae_restrict_neBot.mpr (by rw [cell_volume]; exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hconv : ∀ᵐ x ∂volume.restrict (haarCell j k), Tendsto c atTop (𝓝 (f x)) := by
    filter_upwards [h, hlim'] with x hx hlimx
    simpa only [Function.comp_apply, hx] using hlimx
  obtain ⟨x, hx⟩ := hconv.exists
  exact ⟨f x, hconv.mono fun y hy => tendsto_nhds_unique hy hx⟩

private theorem cell_volume_ne_top (j k : ℤ) : volume (haarCell j k) ≠ ∞ := by
  rw [cell_volume]
  exact ENNReal.ofReal_ne_top

private def cellIndicator (j k : ℤ) : L2 :=
  indicatorConstLp 2 (cell_measurable j k) (cell_volume_ne_top j k) 1

private theorem cellIndicator_mem (j k : ℤ) : cellIndicator j k ∈ haarLevel j := by
  intro l
  by_cases h : k = l
  · subst l
    exact ⟨1, (ae_restrict_iff' (cell_measurable j k)).2 indicatorConstLp_coeFn_mem⟩
  · refine ⟨0, (ae_restrict_iff' (cell_measurable j l)).2 ?_⟩
    filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := cell_measurable j k)
      (c := (1 : ℂ)) (hμs := by rw [cell_volume]; exact ENNReal.ofReal_ne_top)] with x hx hxl
    exact hx fun hxk => Set.disjoint_left.mp (cell_disjoint j h) hxk hxl

private theorem inner_cellIndicator (j k : ℤ) (f : L2) :
    ⟪cellIndicator j k, f⟫_ℂ = ∫ x in haarCell j k, f x :=
  L2.inner_indicatorConstLp_one _ _ _

private theorem inner_cellIndicator_const (j k : ℤ) {f : L2} {c : ℂ}
    (h : (f : ℝ → ℂ) =ᵐ[volume.restrict (haarCell j k)] fun _ => c) :
    ⟪cellIndicator j k, f⟫_ℂ = ((2 : ℝ) ^ (-j)) • c := by
  rw [inner_cellIndicator, integral_congr_ae h, setIntegral_const, cell_measureReal]

private theorem inner_cellIndicator_self (j k : ℤ) :
    ⟪cellIndicator j k, cellIndicator j k⟫_ℂ = ((2 : ℝ) ^ (-j) : ℝ) := by
  rw [cellIndicator, L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
    (cell_volume_ne_top j k) (cell_volume_ne_top j k), inter_self, cell_measureReal]
  rfl

private theorem inner_cellIndicator_ne (j : ℤ) {k l : ℤ} (h : k ≠ l) :
    ⟪cellIndicator j k, cellIndicator j l⟫_ℂ = 0 := by
  rw [cellIndicator, cellIndicator, L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
    (cell_volume_ne_top j k) (cell_volume_ne_top j l), (cell_disjoint j h).inter_eq]
  simp

private theorem cell_tests_separate (j : ℤ) {f : L2} (hf : f ∈ haarLevel j)
    (hz : ∀ k, ⟪cellIndicator j k, f⟫_ℂ = 0) : f = 0 := by
  have hzero (k : ℤ) : (f : ℝ → ℂ) =ᵐ[volume.restrict (haarCell j k)] 0 := by
    obtain ⟨c, hc⟩ := hf k
    have h := hz k
    rw [inner_cellIndicator_const j k hc, smul_eq_zero] at h
    rcases h with h | rfl
    · exact ((show (2 : ℝ) ^ (-j) ≠ 0 by positivity) h).elim
    · exact hc
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun k => (ae_restrict_iff' (cell_measurable j k)).1 (hzero k)),
    Lp.coeFn_zero ℂ 2 volume] with x hx h0
  obtain ⟨k, hk⟩ := exists_mem_cell j x
  exact (hx k hk).trans h0.symm

private theorem dyadicTranslate_intervalIndicator (j k : ℤ) (a b : ℝ) :
    dyadicTranslate j k (Specs.intervalIndicator a b) =
      ((2 : ℝ) ^ ((j : ℝ) / 2)) • Specs.intervalIndicator
        (((k : ℝ) + a) * (2 : ℝ) ^ (-j)) (((k : ℝ) + b) * (2 : ℝ) ^ (-j)) := by
  let r : ℝ := (2 : ℝ) ^ (-j)
  let c : ℝ := (2 : ℝ) ^ ((j : ℝ) / 2)
  let u := Specs.intervalIndicator ((k + a) * r) ((k + b) * r)
  have he : (∀ x : ℝ, (2 : ℝ) ^ j * x - (k : ℝ) ∈ Ico a b ↔
      x ∈ Ico ((k + a) * r) ((k + b) * r)) := by
    intro x
    have hp : 0 < (2 : ℝ) ^ j := by positivity
    dsimp only [r]
    rw [zpow_neg, ← div_eq_mul_inv, ← div_eq_mul_inv]
    simp only [mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp, le_sub_iff_add_le, sub_lt_iff_lt_add]
    simp [add_comm, mul_comm]
  have hin : (Specs.intervalIndicator a b : ℝ → ℂ) =ᵐ[volume]
      (Ico a b).indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hout : (u : ℝ → ℂ) =ᵐ[volume]
      (Ico ((k + a) * r) ((k + b) * r)).indicator (fun _ => 1) := indicatorConstLp_coeFn
  change dyadicTranslate j k (Specs.intervalIndicator a b) = c • u
  apply Lp.ext
  filter_upwards [dyadicTranslate_ae j k _ _ hin, Lp.coeFn_smul c u, hout] with x hx hy hz
  rw [hx, hy, Pi.smul_apply, hz]
  by_cases h : (2 : ℝ) ^ j * x - (k : ℝ) ∈ Ico a b
  · rw [indicator_of_mem h, indicator_of_mem ((he x).1 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt (he x).2 h)]

private theorem scaling_translate (j k : ℤ) :
    dyadicTranslate j k haarScaling = ((2 : ℝ) ^ ((j : ℝ) / 2)) • cellIndicator j k := by
  change dyadicTranslate j k (Specs.intervalIndicator 0 1) = _
  rw [dyadicTranslate_intervalIndicator, add_zero]
  rfl

private theorem scaling_unit : ‖haarScaling‖ = 1 := by
  have he : haarScaling = cellIndicator 0 0 := by
    unfold haarScaling Specs.haarScaling cellIndicator Specs.intervalIndicator
    congr 1
    norm_num [haarCell, Specs.haarCell]
  rw [he]
  have hs : ‖cellIndicator 0 0‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, inner_cellIndicator_self]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs

private theorem exists_basis_of_tests {W : Submodule ℂ L2} [CompleteSpace W]
    {v : ℤ → L2} (hv : Orthonormal ℂ v) (hm : ∀ k, v k ∈ W)
    (ht : ∀ f ∈ W, (∀ k, ⟪v k, f⟫_ℂ = 0) → f = 0) :
    ∃ b : HilbertBasis ℤ ℂ W, ∀ k, (b k : L2) = v k := by
  let w (k : ℤ) : W := ⟨v k, hm k⟩
  have hw : Orthonormal ℂ w := by
    simpa only [orthonormal_iff_ite, Submodule.coe_inner] using hv
  have hs : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact ht x x.property fun k => (Submodule.mem_orthogonal _ x).mp hx
      (w k) (Submodule.subset_span (Set.mem_range_self k))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hw hs, fun k => ?_⟩
  have he := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hw hs) k
  exact congrArg Subtype.val he

theorem haar_scaling_basis_at_level (j : ℤ) :
    ∃ b : HilbertBasis ℤ ℂ (haarLevel j), ∀ k : ℤ, (b k : L2) = dyadicTranslate j k haarScaling := by
  let := (level_closed j).completeSpace_coe
  apply exists_basis_of_tests
  · refine ⟨fun k => (norm_dyadicTranslate j k haarScaling).trans scaling_unit, ?_⟩
    intro k l hkl
    simp [scaling_translate, inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_cellIndicator_ne j hkl]
  · intro k
    rw [scaling_translate]
    exact (haarLevel j).smul_mem (((2 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) (cellIndicator_mem j k)
  · intro f hf h
    apply cell_tests_separate j hf
    intro k
    specialize h k
    rw [scaling_translate, inner_smul_left_eq_smul, smul_eq_zero] at h
    exact h.resolve_left (by positivity)

private theorem dilation_mem_level (j l : ℤ) {f : L2} (hf : f ∈ haarLevel l) :
    dyadicTranslate j 0 f ∈ haarLevel (j + l) := by
  intro k
  obtain ⟨c, hc⟩ := hf k
  have hmaps : MapsTo (Specs.dyadicAffine j 0) (haarCell (j + l) k) (haarCell l k) := by
    intro x hx
    rw [mem_cell_iff] at hx ⊢
    simpa [Specs.dyadicAffine, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_left_comm, mul_assoc] using hx
  have hmp := Specs.dyadicAffine_measurePreserving j 0
  have hqmp : QuasiMeasurePreserving (Specs.dyadicAffine j 0) volume volume := by
    refine ⟨hmp.measurable, ?_⟩
    rw [hmp.map_eq]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  refine ⟨((2 : ℝ) ^ ((j : ℝ) / 2)) • c, ?_⟩
  filter_upwards [(coe_dyadicTranslate j 0 f).restrict, (hqmp.restrict hmaps).ae_eq_comp hc] with x hx hxc
  change f (Specs.dyadicAffine j 0 x) = c at hxc
  simp only [Specs.dyadicAffine, Int.cast_zero, sub_zero] at hxc hx
  simpa only [hxc] using hx

private theorem level_dilation (j : ℤ) :
    dyadicTranslate j 0 '' (haarLevel 0 : Set L2) = (haarLevel j : Set L2) := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa only [SetLike.mem_coe, add_zero] using dilation_mem_level j 0 hg
  · intro hf
    refine ⟨dyadicTranslate (-j) 0 f, ?_, ?_⟩
    · simpa only [SetLike.mem_coe, neg_add_cancel] using dilation_mem_level (-j) j hf
    · rw [dyadicTranslate_comp_dilation, add_neg_cancel, dyadicTranslate_zero_zero]

/-- A locally integrable function with zero cell averages has zero primitive
on every dyadic grid and hence everywhere. -/
private theorem eq_zero_of_all_cell_integrals {f : L2}
    (hz : ∀ j k, ∫ x in haarCell j k, f x = 0) : f = 0 := by
  have hloc := (Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hint (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have hF : Continuous F := intervalIntegral.continuous_primitive hint 0
  have hgrid (j k : ℤ) : F ((k : ℝ) * (2 : ℝ) ^ (-j)) = 0 := by
    let d : ℝ := (2 : ℝ) ^ (-j)
    have hd : 0 < d := by dsimp [d]; positivity
    have hstep (k : ℤ) : F ((k : ℝ) * d) = F (((k : ℝ) + 1) * d) := by
      symm
      apply sub_eq_zero.mp
      unfold F
      rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _),
        intervalIntegral.integral_of_le (by linarith [mul_pos hd (show (0 : ℝ) < 1 by norm_num)]),
        ← integral_Ico_eq_integral_Ioc]
      exact hz j k
    change F ((k : ℝ) * d) = 0
    induction k using Int.induction_on with
    | zero => simp [F]
    | succ n ih =>
      push_cast
      exact (hstep n).symm.trans ih
    | pred n ih =>
      have hs := (hstep (-(n : ℤ) - 1))
      push_cast at hs ih ⊢
      rw [sub_add_cancel] at hs
      exact hs.trans ih
  have hFzero : F = 0 := by
    funext x
    change F x = 0
    have hx : x ∈ closure {y | F y = 0} := by
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨k, hk⟩ := exists_mem_cell (n : ℤ) x
      have hd : (2 : ℝ) ^ (-(n : ℤ)) < ε := by simpa [zpow_neg, inv_pow] using hn
      refine ⟨(k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)), hgrid n k, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk.1)]
      exact (show x - (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) by
        linarith only [hk.2]).trans hd
    simpa only [(isClosed_eq hF continuous_const).closure_eq, mem_ofPred_eq] using hx
  apply Lp.ext
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc, Lp.coeFn_zero ℂ 2 volume] with x hx h0
  have hd := hx 0
  change HasDerivAt F (f x) x at hd
  rw [hFzero] at hd
  exact (hd.unique (hasDerivAt_const x (0 : ℂ))).trans h0.symm

private theorem level_sup_closure : (⨆ j : ℤ, haarLevel j).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply le_antisymm ?_ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply eq_zero_of_all_cell_integrals
  intro j k
  rw [← inner_cellIndicator]
  exact Submodule.inner_right_of_mem_orthogonal ((le_iSup haarLevel j) (cellIndicator_mem j k)) hf

private theorem level_dense_union : Dense (⋃ j : ℤ, (haarLevel j : Set L2)) := by
  rw [← Submodule.coe_iSup_of_directed haarLevel level_monotone.directed_le, dense_iff_closure_eq,
    ← Submodule.topologicalClosure_coe, level_sup_closure, Submodule.top_coe]

/-- Constants on the overlapping cells agree on their common positive-measure
subset. Square integrability forces the common constant to vanish on the
infinite-measure union. -/
private theorem eq_zero_on_union_of_cells {f : L2} (s : ℕ → Set ℝ)
    (hs : ∀ n, s 0 ⊆ s n) (hpos : volume (s 0) ≠ 0)
    (hinf : volume (⋃ n, s n) = ∞)
    (hf : ∀ n, ∃ c : ℂ, (f : ℝ → ℂ) =ᵐ[volume.restrict (s n)] fun _ => c) :
    (f : ℝ → ℂ) =ᵐ[volume.restrict (⋃ n, s n)] 0 := by
  choose c hc using hf
  have hne : (ae (volume.restrict (s 0))).NeBot := ae_restrict_neBot.mpr hpos
  have hsame (n : ℕ) : c n = c 0 := by
    have hc' : (f : ℝ → ℂ) =ᵐ[volume.restrict (s 0)] fun _ => c n :=
      ae_mono (Measure.restrict_mono_set volume (hs n)) (hc n)
    obtain ⟨x, hx⟩ := (hc'.symm.trans (hc 0)).exists
    exact hx
  have hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (⋃ n, s n)] fun _ => c 0 := by
    apply (ae_restrict_iUnion_iff s _).mpr
    intro n
    have hn := hc n
    rw [hsame n] at hn
    exact hn
  have hm : MemLp (fun _ : ℝ => c 0) 2 (volume.restrict (⋃ n, s n)) :=
    (memLp_congr_ae hae).mp ((Lp.memLp f).restrict _)
  rw [memLp_const_iff (by norm_num) ENNReal.ofNat_ne_top, Measure.restrict_apply_univ, hinf,
    lt_self_iff_false, or_false] at hm
  rw [hm] at hae
  exact hae

private theorem level_iInf_eq_bot : (⨅ j, haarLevel j) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  have hf' := (Submodule.mem_iInf haarLevel).mp hf
  have hpow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hunbd (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.trans (by exact_mod_cast n.lt_two_pow_self)⟩
  have hright (n : ℕ) : haarCell (-(n : ℤ)) 0 = Ico 0 ((2 : ℝ) ^ n) := by
    simp [haarCell, Specs.haarCell]
  have hleft (n : ℕ) : haarCell (-(n : ℤ)) (-1) = Ico (-((2 : ℝ) ^ n)) 0 := by
    norm_num [haarCell, Specs.haarCell]
  have huRight : (⋃ n : ℕ, haarCell (-(n : ℤ)) 0) = Ici 0 := by
    ext x
    simp only [hright, mem_iUnion, mem_Ico, mem_Ici]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => (hunbd x).imp fun _ hn => ⟨hx, hn⟩⟩
  have huLeft : (⋃ n : ℕ, haarCell (-(n : ℤ)) (-1)) = Iio 0 := by
    ext x
    simp only [hleft, mem_iUnion, mem_Ico, mem_Iio]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => (hunbd (-x)).imp fun _ hn => ⟨by linarith, hx⟩⟩
  have hzRight : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ici 0)] 0 := by
    rw [← huRight]
    apply eq_zero_on_union_of_cells (fun n => haarCell (-(n : ℤ)) 0) _ _ _
      (fun n => hf' (-(n : ℤ)) 0)
    · intro n
      simp only [hright, pow_zero]
      exact Ico_subset_Ico_right (hpow n)
    · rw [cell_volume]; norm_num
    · rw [huRight, Real.volume_Ici]
  have hzLeft : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio 0)] 0 := by
    rw [← huLeft]
    apply eq_zero_on_union_of_cells (fun n => haarCell (-(n : ℤ)) (-1)) _ _ _
      (fun n => hf' (-(n : ℤ)) (-1))
    · intro n
      simp only [hleft, pow_zero]
      exact Ico_subset_Ico_left (neg_le_neg (hpow n))
    · rw [cell_volume]; norm_num
    · rw [huLeft, Real.volume_Iio]
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).1 hzRight,
    (ae_restrict_iff' measurableSet_Iio).1 hzLeft, Lp.coeFn_zero ℂ 2 volume] with x hx hy h0
  exact ((le_or_gt 0 x).elim hx hy).trans h0.symm

theorem haar_multiresolution : IsMultiresolution haarLevel haarScaling where
  isClosed := level_closed
  monotone := level_monotone
  dense_union := level_dense_union
  iInf_eq_bot := level_iInf_eq_bot
  dilation := level_dilation
  scaling_basis := haar_scaling_basis_at_level 0

private theorem cellIndicator_split (j k : ℤ) :
    cellIndicator j k = cellIndicator (j + 1) (2 * k) + cellIndicator (j + 1) (2 * k + 1) := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := cell_measurable j k)
      (hμs := cell_volume_ne_top j k) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := cell_measurable (j + 1) (2 * k))
      (hμs := cell_volume_ne_top (j + 1) (2 * k)) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := cell_measurable (j + 1) (2 * k + 1))
      (hμs := cell_volume_ne_top (j + 1) (2 * k + 1)) (c := (1 : ℂ)),
    Lp.coeFn_add (cellIndicator (j + 1) (2 * k)) (cellIndicator (j + 1) (2 * k + 1))]
    with x hx hl hr hsum
  rw [hsum]
  change cellIndicator j k x = cellIndicator (j + 1) (2 * k) x + cellIndicator (j + 1) (2 * k + 1) x
  unfold cellIndicator
  rw [hx, hl, hr, cell_split j k, indicator_union_of_disjoint (cell_disjoint (j + 1) (by omega))]

private theorem wavelet_translate (k : ℤ) :
    dyadicTranslate 0 k haarWavelet = cellIndicator 1 (2 * k) - cellIndicator 1 (2 * k + 1) := by
  change (dyadicTranslateLinearIsometry 0 k) (Specs.intervalIndicator 0 (1 / 2) -
    Specs.intervalIndicator (1 / 2) 1) = _
  rw [map_sub]
  change dyadicTranslate 0 k (Specs.intervalIndicator 0 (1 / 2)) -
    dyadicTranslate 0 k (Specs.intervalIndicator (1 / 2) 1) = _
  simp only [dyadicTranslate_intervalIndicator, Int.cast_zero, zero_div, Real.rpow_zero, one_smul,
    neg_zero, zpow_zero, mul_one, add_zero]
  have he (a b : ℝ) : Specs.intervalIndicator a b =
      indicatorConstLp (μ := volume) 2 (s := Ico a b) measurableSet_Ico
        (by simp [Real.volume_Ico]) (1 : ℂ) := rfl
  congr 1
  · simp only [he, cellIndicator, haarCell, Specs.haarCell, Int.cast_mul, Int.cast_ofNat]
    congr 2 <;> norm_num <;> ring
  · simp only [he, cellIndicator, haarCell, Specs.haarCell, Int.cast_mul, Int.cast_ofNat, Int.cast_add,
      Int.cast_one]
    congr 2 <;> norm_num <;> ring

private theorem wavelet_translate_mem (k : ℤ) : dyadicTranslate 0 k haarWavelet ∈ detailSpace haarLevel 0 := by
  rw [wavelet_translate]
  refine ⟨(haarLevel 1).sub_mem (cellIndicator_mem _ _) (cellIndicator_mem _ _), ?_⟩
  apply (Submodule.mem_orthogonal' (haarLevel 0) _).2
  intro f hf
  obtain ⟨c, hc⟩ := hf k
  have hsplit : haarCell 0 k = haarCell 1 (2 * k) ∪ haarCell 1 (2 * k + 1) := cell_split 0 k
  have hl : haarCell 1 (2 * k) ⊆ haarCell 0 k := hsplit.symm ▸ subset_union_left
  have hr : haarCell 1 (2 * k + 1) ⊆ haarCell 0 k := hsplit.symm ▸ subset_union_right
  have hcl : (f : ℝ → ℂ) =ᵐ[volume.restrict (haarCell 1 (2 * k))] fun _ => c :=
    ae_mono (Measure.restrict_mono_set volume hl) hc
  have hcr : (f : ℝ → ℂ) =ᵐ[volume.restrict (haarCell 1 (2 * k + 1))] fun _ => c :=
    ae_mono (Measure.restrict_mono_set volume hr) hc
  rw [inner_sub_left, inner_cellIndicator_const _ _ hcl, inner_cellIndicator_const _ _ hcr, sub_self]

private theorem wavelet_translates_orthonormal : Orthonormal ℂ (fun k => dyadicTranslate 0 k haarWavelet) := by
  rw [orthonormal_iff_ite]
  intro k l
  simp only [wavelet_translate, inner_sub_left, inner_sub_right]
  by_cases h : k = l
  · subst l
    rw [ite_eq_left rfl, inner_cellIndicator_self, inner_cellIndicator_self,
      inner_cellIndicator_ne 1 (by omega : 2 * k ≠ 2 * k + 1),
      inner_cellIndicator_ne 1 (by omega : 2 * k + 1 ≠ 2 * k)]
    norm_num
  · rw [ite_eq_right h, inner_cellIndicator_ne 1 (by omega : 2 * k ≠ 2 * l),
      inner_cellIndicator_ne 1 (by omega : 2 * k ≠ 2 * l + 1),
      inner_cellIndicator_ne 1 (by omega : 2 * k + 1 ≠ 2 * l),
      inner_cellIndicator_ne 1 (by omega : 2 * k + 1 ≠ 2 * l + 1)]
    simp

/-- On each parent cell the sum and the difference of the two half-cell
coefficients determine both coefficients. -/
theorem haar_is_wavelet : IsWavelet haarLevel haarWavelet := by
  let := (IsMultiresolution.isClosed_detailSpace haar_multiresolution 0).completeSpace_coe
  apply exists_basis_of_tests wavelet_translates_orthonormal wavelet_translate_mem
  intro f hf h
  apply cell_tests_separate 1 hf.1
  intro l
  let k := l / 2
  have hsum :=
    Submodule.inner_right_of_mem_orthogonal (cellIndicator_mem 0 k) hf.2
  rw [cellIndicator_split 0 k, zero_add, inner_add_left] at hsum
  have hdiff := h k
  rw [wavelet_translate, inner_sub_left] at hdiff
  have hl : l = 2 * k ∨ l = 2 * k + 1 := by dsimp [k]; omega
  rcases hl with hl | hl
  · rw [hl]
    linear_combination hsum / 2 + hdiff / 2
  · rw [hl]
    linear_combination hsum / 2 - hdiff / 2

theorem haar_hilbert_basis :
    ∃ b : HilbertBasis (ℤ × ℤ) ℂ L2, ∀ j k : ℤ, b (j, k) = dyadicTranslate j k haarWavelet :=
  exists_wavelet_hilbertBasis haarLevel haarScaling haarWavelet haar_multiresolution haar_is_wavelet

local instance level_completeSpace (j : ℤ) : CompleteSpace (haarLevel j) :=
  (level_closed j).completeSpace_coe

private theorem projection_eq_starProjection (j : ℤ) (f : L2) :
    haarProjection j f = (haarLevel j).starProjection f := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (K := haarLevel j)
  · have hle : (haarLevel j).topologicalClosure ≤ haarLevel j :=
      (level_closed j).submodule_topologicalClosure_eq.le
    exact hle (Submodule.starProjection_apply_mem (haarLevel j).topologicalClosure f)
  · have hm := Submodule.sub_starProjection_mem_orthogonal (K := (haarLevel j).topologicalClosure) f
    rwa [Submodule.orthogonal_closure] at hm

theorem haar_projection_average (j k : ℤ) (f : L2) :
    (haarProjection j f : ℝ → ℂ) =ᵐ[volume.restrict (haarCell j k)]
      fun _ => ((2 : ℝ) ^ j) • (∫ x in haarCell j k, f x) := by
  rw [projection_eq_starProjection]
  let p : L2 := (haarLevel j).starProjection f
  have hp : p ∈ haarLevel j := Submodule.starProjection_apply_mem _ _
  obtain ⟨c, hc⟩ := hp k
  have hres : f - p ∈ (haarLevel j)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have h := Submodule.inner_right_of_mem_orthogonal (cellIndicator_mem j k) hres
  rw [inner_sub_right, sub_eq_zero, inner_cellIndicator_const j k hc, inner_cellIndicator] at h
  have hlen : (2 : ℝ) ^ j ≠ 0 := by positivity
  rw [h, zpow_neg, smul_inv_smul₀ hlen]
  exact hc

/-- For the coarse limit, reverse the scale order and apply convergence
of increasing projections to the orthogonal complements. -/
theorem haar_projection_limits (f : L2) :
    Tendsto (fun j => haarProjection j f) atTop (𝓝 f) ∧
      Tendsto (fun j => haarProjection j f) atBot (𝓝 0) := by
  simp only [projection_eq_starProjection]
  refine ⟨Submodule.starProjection_tendsto_self haarLevel level_monotone f level_sup_closure.ge, ?_⟩
  let U (j : ℤᵒᵈ) := (haarLevel (OrderDual.ofDual j))ᗮ
  have hU : Monotone U := fun _ _ hij => Submodule.orthogonal_le (level_monotone hij)
  have hU' : (⨆ j, U j).topologicalClosure = ⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    rw [← Submodule.iInf_orthogonal]
    simp only [U, Submodule.orthogonal_orthogonal]
    exact level_iInf_eq_bot
  have hlim := Submodule.starProjection_tendsto_self U hU f hU'.ge
  have hc : Tendsto (fun _ : ℤᵒᵈ => f) atTop (𝓝 f) := tendsto_const_nhds
  have hdual : Tendsto (OrderDual.toDual : ℤ → ℤᵒᵈ) atBot atTop := by
    refine tendsto_atBot_atTop.mpr fun b => ⟨OrderDual.ofDual b, fun _ ha => ha⟩
  simpa only [U, Function.comp_def, OrderDual.ofDual_toDual, Submodule.starProjection_orthogonal_val,
    sub_sub_cancel, sub_self] using (hc.sub hlim).comp hdual

end AN06.Wavelets
