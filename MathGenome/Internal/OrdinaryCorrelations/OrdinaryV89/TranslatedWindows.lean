import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TranslatedWindows
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LargeValues
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gaps
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LargeValues
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.TranslatedWindows

open LocalUniformity LocalUniformity.GapsSpec

open private cutoff_exists positional_norm prime_norm prime_continuous prime_eq_band
  window_measurable split_windows scaled_majorant gap_integral_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gaps

private theorem overlap_nonneg {m : ℕ} (J : Fin m → Set ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1) : 0 ≤ overlap J b := by
  classical
  let weight (t : ℝ) := ∑ i, (J i).indicator (fun _ => b i) t
  have hle (t : ℝ) : weight t ≤ 1 := by
    rw [← hb₁]
    exact Finset.sum_le_sum fun i _ => by by_cases ht : t ∈ J i <;> simp [ht, hb]
  have hbd : BddAbove (range weight) := ⟨1, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  refine le_trans (show 0 ≤ weight 0 from Finset.sum_nonneg fun i _ => ?_)
    (le_ciSup hbd 0)
  by_cases ht : (0 : ℝ) ∈ J i <;> simp [ht, hb]

/-- The measure input is used only at the adopted width and at modulus one. -/
theorem translated_windows_conditional
    (largeValueMeasure : LargeValuesSpec.largeValueMeasureStatement) :
    TranslatedWindowsSpec.translatedWindowsStatement := by
  classical
  intro A L U B hA hL hLU hB
  obtain ⟨Φ, hΦ⟩ := cutoff_exists
  obtain ⟨C₁, hC₁, hlarge⟩ := largeValueMeasure Φ hΦ A A B hA (by linarith) le_rfl hB
  obtain ⟨C₂, hC₂, hmean⟩ := PositionalSquare.positionalMeanSquare L U hL hLU
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro T hT hκ
  have hparams : ∀ᶠ N : ℝ in atTop,
      2 ≤ T N ∧ 0 ≤ N ^ B ∧ 0 < (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ N ^ B ∧ N ^ B ≤ N ^ B := by
    filter_upwards [hT, eventually_ge_atTop (1 : ℝ)] with N hTN hN
    have hpow := Real.one_le_rpow hN hB
    exact ⟨hTN, zero_le_one.trans hpow, Nat.one_pos, by simpa using hpow, le_rfl⟩
  filter_upwards [hlarge T (fun N => N ^ B) (fun _ => 1) hparams hκ,
    eventually_ge_atTop (2 : ℝ)] with N hlargeN hN
  intro l r n M x c m J u b V hx hc hV hJ hb hb₁
  have hNpos : 0 < N := by linarith
  have hS : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  let P : ℝ := (GramSpec.primeBand (T N) l r).card
  let level := P * Real.log N ^ (-A)
  let Z := positionalSum x c
  let Q := primeSum (T N) l r
  let E := {t : ℝ | |t| ≤ N ^ B ∧ level ≤ ‖Q t‖}
  let F (t : ℝ) := ‖Z t * Q t‖ ^ 2
  let G (t : ℝ) := ‖Z t‖ ^ 2
  have hZ : Continuous Z := by
    apply continuous_finsetSum
    intro i _
    unfold phase
    fun_prop
  have hQ : Continuous Q := prime_continuous (T N) l r
  have hE : MeasurableSet E := (isClosed_le continuous_abs continuous_const).measurableSet.inter
    (isClosed_le continuous_const hQ.norm).measurableSet
  have hmeasure : volume E ≤ ENNReal.ofReal (C * Real.log N ^ (2 * A)) := by
    have hEq : E = GramSpec.largeValueSet (T N) (N ^ B) (Real.log N) A l r (fun _ => 1)
        (1 : DirichletCharacter ℂ 1) := by
      ext t
      simp only [E, level, P, Q, prime_eq_band, GramSpec.largeValueSet, mem_ofPred_eq]
    rw [hEq]
    refine (ENNReal.le_tsum (f := fun χ : DirichletCharacter ℂ 1 =>
      volume (GramSpec.largeValueSet (T N) (N ^ B) (Real.log N) A l r (fun _ => 1) χ))
        1).trans ?_
    exact (hlargeN l r (fun _ => 1) (by simp)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hfinite : volume E < ⊤ := hmeasure.trans_lt ENNReal.ofReal_lt_top
  have hreal : volume.real E ≤ C * Real.log N ^ (2 * A) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ C * Real.log N ^ (2 * A) by
      positivity)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  have hJm (i : Fin m) : MeasurableSet (J i) :=
    window_measurable (hJ i).1 (hJ i).2.1
  have hFi (i : Fin m) : IntegrableOn F (J i) :=
    (((hZ.mul hQ).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set (hJ i).2.1
  have hGi (i : Fin m) : IntegrableOn G (J i) :=
    (hZ.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set (hJ i).2.1
  have hsmall (i : Fin m) (t : ℝ) (ht : t ∈ J i \ E) : F t ≤ level ^ 2 * G t := by
    have hQt : ‖Q t‖ ≤ level := le_of_lt (lt_of_not_ge fun h =>
      ht.2 ⟨abs_le.mpr ((hJ i).2.2 ht.1), h⟩)
    simpa only [F, G, norm_mul, mul_pow, mul_comm] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hQt 2) (sq_nonneg ‖Z t‖)
  have hbig (i : Fin m) (t : ℝ) (_ : t ∈ J i ∩ E) : F t ≤ (P * n) ^ 2 := by
    change ‖Z t * Q t‖ ^ 2 ≤ _
    rw [norm_mul, mul_comm ‖Z t‖]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (prime_norm ..) (positional_norm x c hc t) (norm_nonneg _) (Nat.cast_nonneg _)) 2
  have hcoef : (∑ i, ‖c i‖ ^ 2) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
      _ = _ := by simp
  have hrow (i : Fin m) : (∫ t in J i, G t) ≤ C * M * (V + N) * n := by
    calc
      _ ≤ ∫ t in Icc (u i - V) (u i + V), G t :=
        setIntegral_mono_set ((hZ.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ ht => (hJ i).2.1 ht)
      _ ≤ C₂ * M * (V + N) * ∑ i, ‖c i‖ ^ 2 :=
        hmean Finset.univ x c N M (u i) V hNpos hV (fun v _ => hx.1 v) hx.2
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hweighted : (∑ i, b i * ∫ t in J i, G t) ≤ C * M * (V + N) * n := by
    calc
      _ ≤ ∑ i, b i * (C * M * (V + N) * n) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hb i)
      _ = _ := by rw [← Finset.sum_mul, hb₁, one_mul]
  have hW := overlap_nonneg J b hb hb₁
  have hlevel : level ^ 2 = P ^ 2 * Real.log N ^ (-2 * A) := by
    dsimp [level]
    rw [mul_pow, ← Real.rpow_mul_natCast hS]
    push_cast
    ring_nf
  change (∑ i, b i * ∫ t in J i, F t) ≤ _
  calc
    _ ≤ level ^ 2 * (∑ i, b i * ∫ t in J i, G t) +
        (P * n) ^ 2 * (overlap J b * volume.real E) :=
      split_windows J b hb hb₁ hJm hE hfinite F G hFi hGi (fun _ => sq_nonneg _)
        (sq_nonneg _) (sq_nonneg _) hsmall hbig
    _ ≤ level ^ 2 * (C * M * (V + N) * n) +
        (P * n) ^ 2 * (overlap J b * (C * Real.log N ^ (2 * A))) := by gcongr
    _ = _ := by rw [hlevel]; change _ = C * P ^ 2 * _; ring

/-- Fourier inversion at scale `ε / N` accommodates every translated centre. -/
theorem small_gaps_conditional
    (largeValueMeasure : LargeValuesSpec.largeValueMeasureStatement) :
    TranslatedWindowsSpec.smallGapsStatement := by
  classical
  intro A L U B hA hL hLU hB
  obtain ⟨C, hC, hwindows⟩ :=
    translated_windows_conditional largeValueMeasure A L U (1 + B) hA hL hLU (by positivity)
  obtain ⟨W, K, hK, hW, hmajor, hkernel⟩ := scaled_majorant
  refine ⟨2 * K * C, by positivity, ?_⟩
  intro T hT hκ
  filter_upwards [hwindows T hT hκ, eventually_ge_atTop (2 : ℝ)] with N hwindow hN
  intro l r n M x β ε hx hε hε₁
  have hNpos : 0 < N := by linarith
  have hS : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hεpos : 0 < ε := (Real.rpow_pos_of_pos hNpos _).trans_le hε
  let δ := ε / N
  have hδ : 0 < δ := div_pos hεpos hNpos
  let V := δ⁻¹
  let I := Icc (-V) V
  have hV_eq : V = N / ε := by simp [V, δ, inv_div]
  have hV : 1 ≤ V := by rw [hV_eq, le_div_iff₀ hεpos]; linarith
  have hheight : V ≤ N ^ (1 + B) := by
    rw [hV_eq, Real.rpow_add hNpos, Real.rpow_one, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    rw [Real.rpow_neg hNpos.le] at hε
    have hpow : 0 < N ^ B := Real.rpow_pos_of_pos hNpos _
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hpow) hε
  have hI : I ⊆ Icc (-(N ^ (1 + B))) (N ^ (1 + B)) :=
    fun _ ht => ⟨(neg_le_neg hheight).trans ht.1, ht.2.trans hheight⟩
  let J : Fin 1 → Set ℝ := fun _ => I
  have hO : overlap J (fun _ => 1) ≤ 1 := by
    unfold overlap
    apply ciSup_le
    intro t
    by_cases ht : t ∈ I <;> simp [J, ht]
  have hsingle := hwindow l r n M x (fun _ => 1) 1 J (fun _ => 0) (fun _ => 1) V
    hx (by simp) hV (fun _ => by
      simp only [zero_sub, zero_add]
      exact ⟨Ioo_subset_Icc_self, Subset.rfl, hI⟩) (by simp) (by simp)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at hsingle
  let P : ℝ := (GramSpec.primeBand (T N) l r).card
  let low := M * (n : ℝ) * Real.log N ^ (-2 * A)
  let high := (n : ℝ) ^ 2 * Real.log N ^ (2 * A)
  have hlow : 0 ≤ low := by dsimp [low]; positivity
  have hhigh : 0 ≤ high := by dsimp [high]; positivity
  have hsingle' : (∫ t in I, ‖positionalSum x (fun _ => 1) t * primeSum (T N) l r t‖ ^ 2)
      ≤ C * P ^ 2 * ((V + N) * low + high) := by
    refine hsingle.trans ?_
    change C * P ^ 2 * (_ + overlap J (fun _ => 1) * (n : ℝ) ^ 2 * _) ≤ _
    rw [show M * (V + N) * n * Real.log N ^ (-2 * A) = (V + N) * low by
      dsimp [low]; ring]
    rw [mul_assoc (overlap J (fun _ => 1))]
    gcongr
    calc
      overlap J (fun _ => 1) * high ≤ 1 * high := mul_le_mul_of_nonneg_right hO hhigh
      _ = high := one_mul _
  obtain ⟨G, hG, hbound, hinv⟩ := hkernel δ hδ
  have hxpos (i : Fin n) : 0 < x i := (mul_pos hL hNpos).trans_le (hx.1 i).1
  have hδV : δ * V = 1 := mul_inv_cancel₀ hδ.ne'
  have hδN : δ * N = ε := div_mul_cancel₀ _ hNpos.ne'
  have hδscale : δ * (V + N) ≤ 2 := by linarith [mul_add δ V N]
  calc
    _ ≤ K * δ * ∫ t in I, ‖positionalSum x (fun _ => 1) t * primeSum (T N) l r t‖ ^ 2 :=
      gap_integral_bound x (T N) l r hxpos W hW hmajor K δ β hδ G hG hbound hinv
    _ ≤ K * δ * (C * P ^ 2 * ((V + N) * low + high)) :=
      mul_le_mul_of_nonneg_left hsingle' (by positivity)
    _ = K * C * P ^ 2 * (δ * (V + N) * low + δ * high) := by ring
    _ ≤ K * C * P ^ 2 * (2 * low + 2 * (δ * high)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add (mul_le_mul_of_nonneg_right hδscale hlow)
      linarith [mul_nonneg hδ.le hhigh]
    _ = _ := by dsimp [P, low, high, δ]; ring

end OrdinaryV89.TranslatedWindows

theorem _root_.«OrdinaryV89».«TranslatedWindows».«small_gaps» : _root_.«OrdinaryV89».«TranslatedWindowsSpec».«smallGapsStatement» :=
  @_root_.«OrdinaryV89».«TranslatedWindows».«small_gaps_conditional» (@_root_.«OrdinaryV89».«LargeValues».«large_value_measure»)
theorem _root_.«OrdinaryV89».«TranslatedWindows».«translated_windows» : _root_.«OrdinaryV89».«TranslatedWindowsSpec».«translatedWindowsStatement» :=
  @_root_.«OrdinaryV89».«TranslatedWindows».«translated_windows_conditional» (@_root_.«OrdinaryV89».«LargeValues».«large_value_measure»)
