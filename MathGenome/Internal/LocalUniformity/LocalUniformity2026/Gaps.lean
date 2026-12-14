import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gaps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gram
open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff Classical FourierTransform ComplexConjugate

namespace LocalUniformity.Gaps

open GapsSpec

private theorem cutoff_exists : ∃ Φ : ℝ → ℝ, GramSpec.Cutoff Φ := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, f.nonneg', ?_⟩
  · rw [f.tsupport_eq]
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    change -(3 / 4 : ℝ) ≤ y - 3 / 2 ∧ y - 3 / 2 ≤ 3 / 4 at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro y hy
    rw [f.one_of_mem_closedBall]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem band_pos {T : ℝ} {left right : Bool} {p : ℕ}
    (hp : p ∈ GramSpec.primeBand T left right) : 0 < p := by
  have h := (Finset.mem_filter.mp hp).1
  exact (Finset.mem_filter.mp h).2.pos

private theorem twist_eq {p : ℕ} (hp : 0 < p) (t : ℝ) :
    GramSpec.twist p t = phase t (Real.log p) := by
  rw [GramSpec.twist, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.natCast_log, phase]
  congr 1
  ring

private theorem phase_norm (t w : ℝ) : ‖phase t w‖ = 1 := by
  rw [phase, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private theorem positional_norm {n : ℕ} (x : Fin n → ℝ) (c : Fin n → ℂ)
    (hc : ∀ v, ‖c v‖ ≤ 1) (t : ℝ) : ‖positionalSum x c t‖ ≤ n := by
  calc
    _ ≤ ∑ v : Fin n, ‖c v * phase t (Real.log (x v))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
      simpa [norm_mul, phase_norm] using hc v
    _ = _ := by simp

private theorem prime_norm (T : ℝ) (l r : Bool) (t : ℝ) :
    ‖primeSum T l r t‖ ≤ (GramSpec.primeBand T l r).card := by
  exact (norm_sum_le _ _).trans_eq (by
    rw [Finset.sum_congr rfl (fun p hp => by rw [twist_eq (band_pos hp), phase_norm])]
    simp)

private theorem prime_continuous (T : ℝ) (l r : Bool) : Continuous (primeSum T l r) := by
  unfold primeSum
  apply continuous_finsetSum
  intro p hp
  change Continuous (fun t => GramSpec.twist p t)
  simp_rw [twist_eq (band_pos hp), phase]
  fun_prop

private theorem prime_eq_band (T : ℝ) (l r : Bool) (t : ℝ) :
    primeSum T l r t = GramSpec.bandSum T l r (fun _ => 1)
      (1 : DirichletCharacter ℂ 1) t := by
  unfold primeSum GramSpec.bandSum
  apply Finset.sum_congr rfl
  intro p _
  have hp : (p : ZMod 1) = 1 := Subsingleton.elim _ _
  simp [hp]

private theorem window_measurable {a d : ℝ} {J : Set ℝ}
    (h₁ : Ioo a d ⊆ J) (h₂ : J ⊆ Icc a d) : MeasurableSet J := by
  have h : J \ Ioo a d ⊆ {a, d} := by
    intro t ht
    have hcc := h₂ ht.1
    simp only [mem_insert_iff, mem_singleton_iff]
    by_contra hn
    push Not at hn
    exact ht.2 ⟨lt_of_le_of_ne hcc.1 (Ne.symm hn.1), lt_of_le_of_ne hcc.2 hn.2⟩
  rw [← union_sdiff_cancel h₁]
  exact measurableSet_Ioo.union ((finite_singleton d).insert a |>.subset h).measurableSet

private theorem split_windows {m : ℕ} (J : Fin m → Set ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1) (hJ : ∀ i, MeasurableSet (J i))
    {E : Set ℝ} (hE : MeasurableSet E) (hEf : volume E < ⊤)
    (f g : ℝ → ℝ) (hf : ∀ i, IntegrableOn f (J i)) (hg : ∀ i, IntegrableOn g (J i))
    (hg₀ : ∀ t, 0 ≤ g t) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hsmall : ∀ i t, t ∈ J i \ E → f t ≤ a * g t)
    (hlarge : ∀ i t, t ∈ J i ∩ E → f t ≤ K) :
    (∑ i, b i * ∫ t in J i, f t) ≤
      a * (∑ i, b i * ∫ t in J i, g t) + K * (overlap J b * volume.real E) := by
  have hW : ∀ t, (∑ i, (J i).indicator (fun _ => b i) t) ≤ overlap J b := by
    intro t
    unfold overlap
    refine le_ciSup (f := fun z : ℝ => ∑ i, (J i).indicator (fun _ => b i) z) ?_ t
    use 1
    rintro _ ⟨z, rfl⟩
    rw [← hb₁]
    exact Finset.sum_le_sum fun i _ => by
      by_cases h : z ∈ J i <;> simp [h, hb]
  have hbi : ∀ i, IntegrableOn ((J i).indicator (fun _ : ℝ => b i)) E := by
    intro i
    let : IsFiniteMeasure (volume.restrict E) := ⟨by simpa [hE] using hEf⟩
    exact (integrable_const _).indicator (hJ i)
  have hmeasure : (∑ i, b i * volume.real (J i ∩ E)) ≤ overlap J b * volume.real E := by
    calc
      _ = ∫ t in E, ∑ i, (J i).indicator (fun _ => b i) t := by
        rw [integral_finsetSum _ (fun i _ => hbi i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [setIntegral_indicator (hJ i), setIntegral_const, inter_comm, smul_eq_mul, mul_comm]
      _ ≤ ∫ _ in E, overlap J b := by
        apply setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hbi i))
          (integrableOn_const hEf.ne) hE (fun t _ => hW t)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hKi : ∀ i, IntegrableOn (fun _ : ℝ => K) (J i ∩ E) := by
    intro i
    exact integrableOn_const ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hrow (i : Fin m) : (∫ t in J i, f t) ≤
      a * (∫ t in J i, g t) + K * volume.real (J i ∩ E) := by
    rw [← integral_inter_add_sdiff hE (hf i), add_comm]
    apply add_le_add
    · calc
        _ ≤ ∫ t in J i \ E, a * g t :=
          setIntegral_mono_on ((hf i).mono_set sdiff_subset)
            (((hg i).mono_set sdiff_subset).const_mul _) ((hJ i).diff hE) (hsmall i)
        _ = a * (∫ t in J i \ E, g t) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (hg i) (.of_forall hg₀) (Eventually.of_forall fun _ ht => ht.1)) ha
    · calc
        _ ≤ ∫ _ in J i ∩ E, K :=
          setIntegral_mono_on ((hf i).mono_set inter_subset_left) (hKi i)
            ((hJ i).inter hE) (hlarge i)
        _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc
    _ ≤ ∑ i, b i * (a * (∫ t in J i, g t) + K * volume.real (J i ∩ E)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hb i)
    _ = a * (∑ i, b i * ∫ t in J i, g t) + K * (∑ i, b i * volume.real (J i ∩ E)) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_left_comm]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hmeasure hK) _

theorem translatedWindows_conditional (largeValues : GramSpec.largeValueMeasureStatement) :
    translatedWindowsStatement := by
  intro Δ A₁ L U B hΔ hbΔ hA hL hLU hB
  obtain ⟨Φ, hΦ⟩ := cutoff_exists
  obtain ⟨C₁, hC₁, hlarge⟩ := largeValues Δ hΔ hbΔ Φ hΦ A₁ A₁ B hA (by linarith) le_rfl hB
  obtain ⟨C₂, hC₂, hmean⟩ := PositionalSquare.positionalMeanSquare L U hL hLU
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left ..), ?_⟩
  intro T hT hκ
  have hparams : ∀ᶠ N : ℝ in atTop,
      2 ≤ T N ∧ 0 ≤ N ^ B ∧ 0 < (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ N ^ B ∧ N ^ B ≤ N ^ B := by
    filter_upwards [hT, eventually_ge_atTop (1 : ℝ)] with N hTN hN
    have h := Real.one_le_rpow hN hB
    exact ⟨hTN, zero_le_one.trans h, by decide, by simpa using h, le_rfl⟩
  filter_upwards [hlarge T (fun N => N ^ B) (fun _ => 1) hparams hκ,
    eventually_ge_atTop (2 : ℝ)] with N hlargeN hN
  intro l r n M x c m J u b V hx hc hV hJ hb hb₁
  have hN₀ : 0 < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  let P : ℝ := (GramSpec.primeBand (T N) l r).card
  let Z := positionalSum x c
  let Q := primeSum (T N) l r
  let a := P * Real.log N ^ (-A₁)
  let F := fun t => ‖Z t * Q t‖ ^ 2
  let G := fun t => ‖Z t‖ ^ 2
  let E := {t : ℝ | |t| ≤ N ^ B ∧ a ≤ ‖Q t‖}
  have hQ : Continuous Q := prime_continuous .. 
  have hZ : Continuous Z := by
    change Continuous (fun t => ∑ v, c v * phase t (Real.log (x v)))
    apply continuous_finsetSum
    intro v _
    change Continuous (fun t => c v * phase t (Real.log (x v)))
    unfold phase
    fun_prop
  have hF : Continuous F := (hZ.mul hQ).norm.pow 2
  have hG : Continuous G := hZ.norm.pow 2
  have hE : MeasurableSet E :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_le continuous_const hQ.norm).measurableSet
  have hvol : volume E ≤ ENNReal.ofReal (C₁ * Real.log N ^ (2 * A₁)) := by
    have h := hlargeN l r (fun _ => 1) (fun p hp => by simp)
    have h' := ENNReal.le_tsum (f := fun χ : DirichletCharacter ℂ 1 =>
      volume (GramSpec.largeValueSet (T N) (N ^ B) (Real.log N) A₁ l r (fun _ => 1) χ)) 1
    apply le_trans _ (h'.trans h)
    apply measure_mono
    intro t ht
    simpa only [GramSpec.largeValueSet, mem_ofPred_eq, ← prime_eq_band] using (show |t| ≤ N ^ B ∧ a ≤ ‖Q t‖ from ht)
  have hEf := hvol.trans_lt ENNReal.ofReal_lt_top
  have hreal : volume.real E ≤ C₁ * Real.log N ^ (2 * A₁) := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity :
      0 ≤ C₁ * Real.log N ^ (2 * A₁))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hJm (i) := window_measurable (hJ i).1 (hJ i).2.1
  have hJi (i) : IntegrableOn F (J i) :=
    (hF.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hJ i).2.1
  have hGi (i) : IntegrableOn G (J i) :=
    (hG.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hJ i).2.1
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsmall (i) (t : ℝ) (ht : t ∈ J i \ E) : F t ≤ a ^ 2 * G t := by
    have ht' := (hJ i).2.2 ht.1
    have hq : ‖Q t‖ ≤ a := le_of_lt (lt_of_not_ge (fun h => ht.2 ⟨abs_le.mpr ht', h⟩))
    dsimp [F, G]
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq _) (sq_nonneg _)
  have hlarge' (i) (t : ℝ) (_ : t ∈ J i ∩ E) : F t ≤ (P * n) ^ 2 := by
    rw [show F t = ‖Z t * Q t‖ ^ 2 from rfl, norm_mul, mul_comm]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (prime_norm ..) (positional_norm x c hc t) (norm_nonneg _) hP) _
  have hrow (i) : (∫ t in J i, G t) ≤ C₂ * M * (V + N) * n := by
    have hh := hmean Finset.univ x c N M (u i) V hN₀ hV (fun v _ => hx.1 v) hx.2
    have hsum : (∑ v, ‖c v‖ ^ 2) ≤ (n : ℝ) := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        (g := fun _ => (1 : ℝ) ^ 2) (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hc v) 2)
    calc
      _ ≤ ∫ t in Icc (u i - V) (u i + V), G t :=
        setIntegral_mono_set (hG.continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ ht => (hJ i).2.1 ht)
      _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hsumG : (∑ i, b i * ∫ t in J i, G t) ≤ C₂ * M * (V + N) * n := by
    calc
      _ ≤ ∑ i, b i * (C₂ * M * (V + N) * n) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hb i)
      _ = _ := by rw [← Finset.sum_mul, hb₁, one_mul]
  have hW : 0 ≤ overlap J b := by
    unfold overlap
    have hterm (t : ℝ) (i : Fin m) : 0 ≤ (J i).indicator (fun _ => b i) t := by
      by_cases hi : t ∈ J i <;> simp [hi, hb]
    refine (Finset.sum_nonneg (fun i _ => hterm 0 i)).trans
      (le_ciSup (f := fun t : ℝ => ∑ i, (J i).indicator (fun _ => b i) t) ?_ 0)
    use 1
    rintro _ ⟨t, rfl⟩
    rw [← hb₁]
    exact Finset.sum_le_sum fun i _ => by
      by_cases hi : t ∈ J i <;> simp [hi, hb]
  have ha₂ : a ^ 2 = P ^ 2 * Real.log N ^ (-2 * A₁) := by
    dsimp [a]
    rw [mul_pow, ← Real.rpow_mul_natCast hlog]
    congr 2
    norm_num
    ring
  change (∑ i, b i * ∫ t in J i, F t) ≤ _
  calc
    _ ≤ a ^ 2 * (∑ i, b i * ∫ t in J i, G t) + (P * n) ^ 2 * (overlap J b * volume.real E) :=
      split_windows J b hb hb₁ hJm hE hEf F G hJi hGi (fun _ => sq_nonneg _)
        (sq_nonneg _) (sq_nonneg _) hsmall hlarge'
    _ ≤ a ^ 2 * (max C₁ C₂ * M * (V + N) * n) +
        (P * n) ^ 2 * (overlap J b * (max C₁ C₂ * Real.log N ^ (2 * A₁))) := by
      gcongr
      · exact hsumG.trans (by gcongr; exact le_max_right ..)
      · exact hreal.trans (by gcongr; exact le_max_left ..)
    _ = _ := by rw [ha₂]; change _ = max C₁ C₂ * P ^ 2 * _; ring


private theorem phase_add (t x y : ℝ) : phase t (x + y) = phase t x * phase t y := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_conj (t x : ℝ) : conj (phase t x) = phase t (-x) := by
  rw [phase, phase, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private theorem phase_diff (t x y β : ℝ) :
    phase (-t) (x - y - β) = phase t β * (conj (phase t x) * phase t y) := by
  rw [phase_conj, ← phase_add, ← phase_add]
  simp only [phase, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add]
  congr 1
  ring

private theorem scaled_majorant :
    ∃ (W : SchwartzMap ℝ ℝ) (K : ℝ), 0 < K ∧ (∀ t, 0 ≤ W t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, 1 ≤ W t) ∧ ∀ (δ : ℝ), 0 < δ →
      ∃ G : ℝ → ℂ, Continuous G ∧ (∀ t, ‖G t‖ ≤ K) ∧
        ∀ z : ℝ, (W (z / δ) : ℂ) = δ • ∫ t in Icc (-δ⁻¹) δ⁻¹, G t * phase (-t) z := by
  obtain ⟨W, hW, hmajor, hsupp⟩ := PositionalSquare.bandlimitedMajorant (-1) 1
  let Wc : SchwartzMap ℝ ℂ := W.postcompCLM Complex.ofRealCLM
  let H : SchwartzMap ℝ ℂ := 𝓕⁻ Wc
  let P : ℝ := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  let C := SchwartzMap.seminorm ℝ 0 0 H
  refine ⟨W, (C + 1) / P, by positivity, hW, hmajor, ?_⟩
  intro δ hδ
  let a := δ / P
  have ha : 0 < a := div_pos hδ hP
  let G : ℝ → ℂ := fun t => P⁻¹ • H (a * t)
  have hG : Continuous G := by
    change Continuous (fun t : ℝ => P⁻¹ • H (a * t))
    have hc : Continuous (fun t : ℝ => a * t) := continuous_const.mul continuous_id
    exact (H.continuous.comp hc).const_smul (P⁻¹ : ℝ)
  refine ⟨G, hG, ?_, ?_⟩
  · intro t
    exact (norm_smul _ _).le.trans (by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        ((SchwartzMap.norm_le_seminorm ℝ H _).trans (by dsimp [C]; linarith)) (by positivity))
  have hH (t : ℝ) : H (a * t) = GinvSpec.angularFourier (fun z => (W z : ℂ)) (δ * t) := by
    rw [show H (a * t) = (𝓕⁻ (Wc : ℝ → ℂ)) (a * t) by
      simp only [H, SchwartzMap.fourierInv_coe]]
    rw [Real.fourierInv_eq', GinvSpec.angularFourier]
    apply integral_congr_ae
    filter_upwards with y
    have h : 2 * Real.pi * inner ℝ y (a * t) = y * (δ * t) := by
      simp only [Real.inner_apply, a, ← show 2 * Real.pi = P from rfl]
      field_simp
    rw [h, smul_eq_mul, mul_comm (Complex.exp _)]
    change (W y : ℂ) * _ = _
    push_cast
    rfl
  have hzero (t : ℝ) (ht : t ∉ Icc (-δ⁻¹) δ⁻¹) : G t = 0 := by
    dsimp [G]
    rw [hH]
    have hh : GinvSpec.angularFourier (fun z => (W z : ℂ)) (δ * t) = 0 := by
      by_contra hn
      have hm := hsupp (subset_closure hn)
      apply ht
      exact ⟨by
        change -(δ⁻¹) ≤ t
        rw [← one_div, ← neg_div]
        exact (div_le_iff₀' hδ).mpr hm.1,
        by rw [← one_div]; exact (le_div_iff₀' hδ).mpr hm.2⟩
    simp [hh]
  intro z
  have hh : (𝓕 H : SchwartzMap ℝ ℂ) (z / δ) = (W (z / δ) : ℂ) :=
    congrArg (fun f : SchwartzMap ℝ ℂ => f (z / δ)) (FourierTransform.fourier_fourierInv_eq Wc)
  rw [← hh, SchwartzMap.fourier_coe, Real.fourier_eq']
  let f : ℝ → ℂ := fun x => Complex.exp ((↑(-2 * Real.pi * inner ℝ x (z / δ))) * Complex.I) * H x
  change (∫ x, f x) = _
  have hrescale (t : ℝ) : f (a * t) = phase (-t) z * H (a * t) := by
    have he : -2 * Real.pi * inner ℝ (a * t) (z / δ) = -t * z := by
      simp only [Real.inner_apply, a]
      dsimp [P]
      field_simp
    change Complex.exp (↑(-2 * Real.pi * inner ℝ (a * t) (z / δ)) * Complex.I) *
      H (a * t) = _
    rw [he, Complex.ofReal_mul]
    rfl
  have heq (t : ℝ) : G t * phase (-t) z = P⁻¹ • f (a * t) := by
    rw [hrescale]
    simp only [G, Complex.real_smul]
    ring
  rw [← integral_indicator measurableSet_Icc]
  have hi : (Icc (-δ⁻¹) δ⁻¹).indicator (fun t => G t * phase (-t) z) =
      fun t => G t * phase (-t) z := by
    funext t
    by_cases ht : t ∈ Icc (-δ⁻¹) δ⁻¹ <;> simp [ht, hzero]
  rw [hi]
  simp_rw [heq, integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha),
    smul_smul]
  have hscale : δ * (P⁻¹ * a⁻¹) = 1 := by
    dsimp [a]
    field_simp
  rw [hscale, one_smul]

private theorem finite_frequency_bound {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (W : SchwartzMap ℝ ℝ) (K δ β : ℝ) (hδ : 0 < δ)
    (G : ℝ → ℂ) (hG : Continuous G) (hbound : ∀ t, ‖G t‖ ≤ K)
    (hinv : ∀ z : ℝ, (W (z / δ) : ℂ) = δ •
      ∫ t in Icc (-δ⁻¹) δ⁻¹, G t * phase (-t) z) :
    (∑ i ∈ s, ∑ j ∈ s, W ((w i - w j - β) / δ)) ≤
      K * δ * ∫ t in Icc (-δ⁻¹) δ⁻¹, ‖∑ i ∈ s, phase t (w i)‖ ^ 2 := by
  let I := Icc (-δ⁻¹) δ⁻¹
  let Z := fun t => ∑ i ∈ s, phase t (w i)
  let F := fun t => G t * (phase t β * (conj (Z t) * Z t))
  have hterm (i j : ι) : IntegrableOn (fun t => G t * phase (-t) (w i - w j - β)) I := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold phase
    fun_prop
  have hsum (t : ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, G t * phase (-t) (w i - w j - β)) = F t := by
    rw [Finset.sum_comm]
    simp only [F, Z, map_sum, Finset.mul_sum, Finset.sum_mul, phase_diff]
  have hEq : ((∑ i ∈ s, ∑ j ∈ s, W ((w i - w j - β) / δ) : ℝ) : ℂ) =
      δ • ∫ t in I, F t := by
    simp only [Complex.ofReal_sum, hinv, ← Finset.smul_sum]
    congr 1
    calc
      _ = ∑ i ∈ s, ∫ t in I, ∑ j ∈ s, G t * phase (-t) (w i - w j - β) := by
        apply Finset.sum_congr rfl
        intro i _
        symm
        exact integral_finsetSum _ (fun j _ => hterm i j)
      _ = ∫ t in I, F t := by
        rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
        simp_rw [hsum]
  have hZ : Continuous Z := by
    change Continuous (fun t => ∑ i ∈ s, phase t (w i))
    apply continuous_finsetSum
    intro i _
    change Continuous (fun t => phase t (w i))
    unfold phase
    fun_prop
  have hFi : IntegrableOn F I := by
    rw [show F = _ from (funext hsum).symm]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  have hnorm (t : ℝ) : ‖F t‖ ≤ K * ‖Z t‖ ^ 2 := by
    simpa [F, norm_mul, phase_norm, Complex.norm_conj, pow_two] using
      mul_le_mul_of_nonneg_right (hbound t) (mul_nonneg (norm_nonneg (Z t)) (norm_nonneg (Z t)))
  calc
    _ ≤ ‖((∑ i ∈ s, ∑ j ∈ s, W ((w i - w j - β) / δ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = δ * ‖∫ t in I, F t‖ := by rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    _ ≤ δ * (∫ t in I, K * ‖Z t‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_mono hFi.norm
        (((hZ.norm.pow 2).const_mul K).continuousOn.integrableOn_compact isCompact_Icc) hnorm
    _ = _ := by rw [integral_const_mul, mul_left_comm, mul_assoc]

private theorem gap_integral_bound {n : ℕ} (x : Fin n → ℝ) (T : ℝ) (l r : Bool)
    (hx : ∀ v, 0 < x v) (W : SchwartzMap ℝ ℝ)
    (hW : ∀ t, 0 ≤ W t) (hmajor : ∀ t ∈ Icc (-1 : ℝ) 1, 1 ≤ W t)
    (K δ β : ℝ) (hδ : 0 < δ) (G : ℝ → ℂ)
    (hG : Continuous G) (hbound : ∀ t, ‖G t‖ ≤ K)
    (hinv : ∀ z : ℝ, (W (z / δ) : ℂ) = δ •
      ∫ t in Icc (-δ⁻¹) δ⁻¹, G t * phase (-t) z) :
    (gapCount x (GramSpec.primeBand T l r) β δ : ℝ) ≤
      K * δ * ∫ t in Icc (-δ⁻¹) δ⁻¹, ‖positionalSum x (fun _ => 1) t *
        primeSum T l r t‖ ^ 2 := by
  let P := GramSpec.primeBand T l r
  let s := (Finset.univ : Finset (Fin n)).product P
  let w := fun a : Fin n × ℕ => Real.log (x a.1) + Real.log a.2
  have hlog (v y : Fin n) {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) :
      Real.log ((p : ℝ) * x v / ((q : ℝ) * x y)) = w (v,p) - w (y,q) := by
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast band_pos hp
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast band_pos hq
    rw [Real.log_div (mul_pos hp₀ (hx v)).ne' (mul_pos hq₀ (hx y)).ne',
      Real.log_mul hp₀.ne' (hx v).ne', Real.log_mul hq₀.ne' (hx y).ne']
    dsimp [w]
    ring
  have hz (t : ℝ) : (∑ a ∈ s, phase t (w a)) =
      positionalSum x (fun _ => 1) t * primeSum T l r t := by
    simp only [s, positionalSum, primeSum, Finset.product_eq_sprod, Finset.sum_product, one_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [twist_eq (band_pos hp)]
    exact phase_add _ _ _
  calc
    _ ≤ ∑ v : Fin n, ∑ y : Fin n, ∑ p ∈ P, ∑ q ∈ P,
        W ((w (v,p) - w (y,q) - β) / δ) := by
      unfold gapCount
      rw [Finset.natCast_card_filter]
      simp only [Finset.product_eq_sprod, Finset.sum_product]
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      rw [hlog v y hp hq]
      split_ifs with h
      · apply hmajor
        apply abs_le.mp
        rwa [abs_div, abs_of_pos hδ, div_le_iff₀ hδ, one_mul]
      · exact hW _
    _ = ∑ i ∈ s, ∑ j ∈ s, W ((w i - w j - β) / δ) := by
      simp only [s, Finset.product_eq_sprod, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro v _
      exact Finset.sum_comm
    _ ≤ _ := by
      simpa only [hz] using finite_frequency_bound s w W K δ β hδ G hG hbound hinv

theorem smallGaps_conditional (largeValues : GramSpec.largeValueMeasureStatement) :
    smallGapsStatement := by
  intro Δ A₁ L U B hΔ hbΔ hA hL hLU hB
  obtain ⟨C, hC, htrans⟩ := translatedWindows_conditional largeValues
    Δ A₁ L U (1 + B) hΔ hbΔ hA hL hLU (by linarith)
  obtain ⟨W, K, hK, hW, hmajor, hkernel⟩ := scaled_majorant
  refine ⟨2 * K * C, by positivity, ?_⟩
  intro T hT hκ
  filter_upwards [htrans T hT hκ, eventually_ge_atTop (2 : ℝ)] with N htransN hN
  intro l r n M x β ε hx hε hε₁
  have hN₀ : 0 < N := by linarith
  have hε₀ : 0 < ε := (Real.rpow_pos_of_pos hN₀ _).trans_le hε
  let δ := ε / N
  have hδ : 0 < δ := div_pos hε₀ hN₀
  let V := δ⁻¹
  let I := Icc (-V) V
  have hV_eq : V = N / ε := by simp [V, δ, inv_div]
  have hV : 1 ≤ V := by
    rw [hV_eq, le_div_iff₀ hε₀]
    linarith
  have hheight : V ≤ N ^ (1 + B) := by
    rw [hV_eq, Real.rpow_add hN₀, Real.rpow_one, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hN₀.le
    rw [Real.rpow_neg hN₀.le] at hε
    exact (inv_le_iff_one_le_mul₀ hε₀).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hε (Real.rpow_pos_of_pos hN₀ B).le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hN₀ B).ne'])
  have hI : I ⊆ Icc (-(N ^ (1 + B))) (N ^ (1 + B)) := by
    intro t ht
    exact ⟨(neg_le_neg hheight).trans ht.1, ht.2.trans hheight⟩
  have hO : overlap (fun _ : Fin 1 => I) (fun _ => 1) ≤ 1 := by
    unfold overlap
    refine ciSup_le (f := fun t : ℝ => ∑ i : Fin 1, I.indicator (fun _ => (1 : ℝ)) t) ?_
    intro t
    by_cases ht : t ∈ I <;> simp [ht]
  have htrans' := htransN l r n M x (fun _ => 1) 1 (fun _ => I) (fun _ => 0)
    (fun _ => 1) V hx (by simp) hV
    (fun _ => by
      rw [zero_sub, zero_add]
      exact ⟨Ioo_subset_Icc_self, Subset.rfl, hI⟩)
    (by simp) (by simp)
  let P : ℝ := (GramSpec.primeBand (T N) l r).card
  let S := Real.log N
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hS : 0 ≤ S := Real.log_nonneg (by linarith)
  have hwindow : (∫ t in I, ‖positionalSum x (fun _ => 1) t * primeSum (T N) l r t‖ ^ 2) ≤
      C * P ^ 2 * (M * (V + N) * n * S ^ (-2 * A₁) + (n : ℝ) ^ 2 * S ^ (2 * A₁)) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at htrans'
    apply htrans'.trans
    change C * P ^ 2 * (_ + overlap _ _ * (n : ℝ) ^ 2 * S ^ (2 * A₁)) ≤ _
    gcongr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hO (sq_nonneg (n : ℝ))
  obtain ⟨G, hG, hbound, hinv⟩ := hkernel δ hδ
  have hx₀ (i : Fin n) : 0 < x i := (mul_pos hL hN₀).trans_le (hx.1 i).1
  have hδV : δ * V = 1 := mul_inv_cancel₀ hδ.ne'
  have hδN : δ * N = ε := div_mul_cancel₀ _ hN₀.ne'
  have hsmall : δ * (V + N) ≤ 2 := by linarith [mul_add δ V N]
  have hfactor : δ * (M * (V + N) * n * S ^ (-2 * A₁)) ≤
      2 * (M * n * S ^ (-2 * A₁)) := by
    calc
      _ = (δ * (V + N)) * (M * n * S ^ (-2 * A₁)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  calc
    _ ≤ K * δ * ∫ t in I, ‖positionalSum x (fun _ => 1) t * primeSum (T N) l r t‖ ^ 2 :=
      gap_integral_bound x (T N) l r hx₀ W hW hmajor K δ β hδ G hG hbound hinv
    _ ≤ K * δ * (C * P ^ 2 * (M * (V + N) * n * S ^ (-2 * A₁) +
        (n : ℝ) ^ 2 * S ^ (2 * A₁))) := mul_le_mul_of_nonneg_left hwindow (by positivity)
    _ = K * C * P ^ 2 * (δ * (M * (V + N) * n * S ^ (-2 * A₁)) +
        δ * ((n : ℝ) ^ 2 * S ^ (2 * A₁))) := by ring
    _ ≤ K * C * P ^ 2 * (2 * (M * n * S ^ (-2 * A₁)) +
        2 * (δ * ((n : ℝ) ^ 2 * S ^ (2 * A₁)))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hfactor (by
        have : 0 ≤ δ * ((n : ℝ) ^ 2 * S ^ (2 * A₁)) := by positivity
        linarith)) (by positivity)
    _ = _ := by change _ = 2 * K * C * P ^ 2 * (_ + δ * (n : ℝ) ^ 2 * S ^ (2 * A₁)); ring

end LocalUniformity.Gaps

theorem _root_.«LocalUniformity».«Gaps».«smallGaps» : _root_.«LocalUniformity».«GapsSpec».«smallGapsStatement» :=
  @_root_.«LocalUniformity».«Gaps».«smallGaps_conditional» (@_root_.«LocalUniformity».«Gram».«largeValueMeasure»)
theorem _root_.«LocalUniformity».«Gaps».«translatedWindows» : _root_.«LocalUniformity».«GapsSpec».«translatedWindowsStatement» :=
  @_root_.«LocalUniformity».«Gaps».«translatedWindows_conditional» (@_root_.«LocalUniformity».«Gram».«largeValueMeasure»)
