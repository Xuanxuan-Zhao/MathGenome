import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CenterHullScales
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace LocalUniformity.CenterHullScales

noncomputable section

open PairingSpec QuantSpec WeightMomSpec

abbrev oneGridMass := CenterHullScalesSpec.oneGridMass

open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
open private log_X_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
open private window_card_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

private theorem mem_mul_of_mem_divide (I : ShortInterval) {p : ℕ} (hp : 0 < p)
    {m : ℤ} (hm : m ∈ (I.divide p).integers) :
    (p : ℤ) * m ∈ I.integers := by
  rw [mem_integers] at hm ⊢
  have := (mem_divide I (p : ℝ) (m : ℝ) (by exact_mod_cast hp)).mp hm
  simpa [mul_comm] using this

private theorem divide_divide (I : ShortInterval) (p q : ℝ) :
    (I.divide p).divide q = I.divide (p * q) := by
  simp [ShortInterval.divide, div_div]

private def realAverage (I : ShortInterval) (f : ℤ → ℝ) : ℝ :=
  (∑ n ∈ I.integers, f n) / I.length

private theorem average_real (I : ShortInterval) (W f : ℤ → ℝ) :
    (I.average (fun n => (f n : ℂ)) W).re =
      realAverage I (fun n => W n * f n) := by
  unfold realAverage ShortInterval.average
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem norm_average_le (I : ShortInterval) (hI : 0 < I.length)
    (W g : ℤ → ℝ) (f : IntegerSequence) (hW : ∀ n, 0 ≤ W n)
    (hf : ∀ n ∈ I.integers, ‖f n‖ ≤ g n) :
    ‖I.average f W‖ ≤ realAverage I (fun n => W n * g n) := by
  rw [ShortInterval.average, norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le,
    realAverage]
  apply div_le_div_of_nonneg_right _ hI.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW n)]
  exact mul_le_mul_of_nonneg_left (hf n hn) (hW n)

private theorem measurable_realAverage {v V : ℝ → ℝ} (hv : Measurable v) (hV : Measurable V)
    (f : ℤ → ℝ) : Measurable (fun z => realAverage ⟨v z, V z⟩ f) := by
  have hi : Measurable (fun z : ℝ => (ShortInterval.mk (v z) (V z)).integers) :=
    (measurable_of_countable (fun p : ℤ × ℤ => Finset.Ioc p.1 p.2)).comp
      (hv.floor.prodMk (hv.add hV).floor)
  exact ((measurable_of_countable (fun S : Finset ℤ => ∑ n ∈ S, f n)).comp hi).div hV

/-- A window average of a nonnegative sequence is bounded in location mean
by its total mass on a containing interval. -/
private theorem location_average_le (a b Z L U : ℝ) (ha : 0 < a) (hZ : 0 < Z)
    (hL : 0 < L) (hU : 0 ≤ U) (V : ℝ → ℝ) (hV : Measurable V)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b)
    (hwin : ∀ z ∈ E, L ≤ V z ∧ V z ≤ U)
    (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    let J : ShortInterval := ⟨a * Z, b * Z + U - a * Z⟩
    IntegrableOn (fun z => realAverage ⟨z, V z⟩ f) E locationMeasure ∧
    (∫ z in E, realAverage ⟨z, V z⟩ f ∂locationMeasure) ≤
      (a * Z)⁻¹ * ((U / L) * ∑ n ∈ J.integers, f n) := by
  let J : ShortInterval := ⟨a * Z, b * Z + U - a * Z⟩
  let g : ℝ → ℝ := fun z => realAverage ⟨z, V z⟩ f
  let H : ℤ → Set ℝ := fun n => Set.Icc ((n : ℝ) - U) n
  let F : ℤ → ℝ → ℝ := fun n => (H n).indicator (fun _ => f n)
  have hmeas : Measurable g := measurable_realAverage measurable_id hV f
  have hmem {z : ℝ} (hz : z ∈ E) {n : ℤ} (hn : n ∈ (ShortInterval.mk z (V z)).integers) :
      n ∈ J.integers ∧ z ∈ H n := by
    have hn' := (mem_integers _ _).mp hn
    change z < (n : ℝ) ∧ (n : ℝ) ≤ z + V z at hn'
    obtain ⟨hlo, hhi⟩ := hsub hz
    constructor
    · rw [mem_integers]
      change a * Z < (n : ℝ) ∧ (n : ℝ) ≤ a * Z + (b * Z + U - a * Z)
      exact ⟨hlo.trans_lt hn'.1, by linarith [hn'.2, (hwin z hz).2]⟩
    · exact ⟨by linarith [hn'.2, (hwin z hz).2], hn'.1.le⟩
  have hgn (z : ℝ) (hz : z ∈ E) : 0 ≤ g z :=
    div_nonneg (Finset.sum_nonneg fun n _ => hf n) (hL.le.trans (hwin z hz).1)
  have hbound (z : ℝ) (hz : z ∈ E) :
      g z ≤ (∑ n ∈ J.integers, F n z) / L := by
    unfold g realAverage
    refine (div_le_div_of_nonneg_left (Finset.sum_nonneg fun n _ => hf n) hL
      (hwin z hz).1).trans (div_le_div_of_nonneg_right ?_ hL.le)
    refine (le_of_eq (Finset.sum_congr rfl (fun n hn => ?_))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (hmem hz hn).1)
        (fun n _ _ => Set.indicator_nonneg (fun _ _ => hf n) _))
    simp [F, (hmem hz hn).2]
  have hfinV : volume E < ⊤ := (measure_mono hsub).trans_lt
    (by simp [locationRange, Real.volume_Icc])
  have hfinL : locationMeasure E < ⊤ := by
    rw [locationMeasure, withDensity_apply _ hE]
    calc
      _ ≤ ∫⁻ _ in E, ENNReal.ofReal (a * Z)⁻¹ := by
        apply lintegral_mono_ae
        exact ae_restrict_of_forall_mem hE fun z hz =>
          ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos ha hZ) (hsub hz).1)
      _ < ⊤ := by simpa [setLIntegral_const] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinV
  have hint (m : Measure ℝ) (hm : m E < ⊤) : IntegrableOn g E m := by
    have : IsFiniteMeasure (m.restrict E) := ⟨by simpa [hE] using hm⟩
    apply Integrable.of_bound hmeas.aestronglyMeasurable ((∑ n ∈ J.integers, f n) / L)
    refine ae_restrict_of_forall_mem hE fun z hz => ?_
    rw [Real.norm_of_nonneg (hgn z hz)]
    exact (hbound z hz).trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun n _ => by
        by_cases hz' : z ∈ H n
        · simp [F, hz']
        · simpa [F, hz'] using hf n) hL.le)
  refine ⟨hint _ hfinL, ?_⟩
  refine (WeightMom.logarithmicUpperBound E g a Z 1 ha hZ one_pos
    (fun _ hz => (hsub hz).1) hE hmeas hgn (hint _ hfinV)).1.trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg ha.le hZ.le)))
  have hfint (n : ℤ) : Integrable (F n) := by
    apply (integrableOn_const (C := f n) (hs := by simp [H, Real.volume_Icc])).integrable_indicator
    exact measurableSet_Icc
  calc
    _ ≤ ∫ z in E, (∑ n ∈ J.integers, F n z) / L := by
      refine setIntegral_mono_on (hint _ hfinV)
        (((integrable_finsetSum _ fun n _ => hfint n).div_const L).integrableOn) hE hbound
    _ = (∑ n ∈ J.integers, ∫ z in E, F n z) / L := by
      rw [integral_div, integral_finsetSum _ fun n _ => (hfint n).integrableOn]
    _ ≤ (∑ n ∈ J.integers, f n * U) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      apply Finset.sum_le_sum
      intro n _
      calc
        _ ≤ ∫ z, F n z :=
          setIntegral_le_integral (hfint n) (ae_of_all _ fun z => Set.indicator_nonneg (fun _ _ => hf n) z)
        _ = f n * U := by
          simp [F, H, integral_indicator, measurableSet_Icc, Real.volume_real_Icc,
            max_eq_left hU, mul_comm]
    _ = (U / L) * ∑ n ∈ J.integers, f n := by rw [← Finset.sum_mul]; ring


private theorem large_location_lower {ι : Type*} {l : Filter ι} {t h P X : ι → ℝ}
    {s : ι → Finset ℕ} {ν : ι → ℕ → ℝ} (hs : LocalScale l t h P X s ν) (B : ℝ) :
    Tendsto (fun i => X i * Real.log (X i) ^ (-B)) l atTop := by
  refine ((tendsto_exp_div_rpow_atTop B).comp (log_X_tendsto hs)).congr' ?_
  filter_upwards [hs.2.choose_spec.2] with i hx
  simp only [Function.comp_apply, Real.exp_log (zero_lt_one.trans hx.1),
    Real.rpow_neg (Real.log_pos hx.1).le, div_eq_mul_inv]

private theorem location_windows_bounds {ι : Type*} {l : Filter ι} {t h P X Z : ι → ℝ}
    {s : ι → Finset ℕ} {ν : ι → ℕ → ℝ} (hs : LocalScale l t h P X s ν)
    (B c d : ℝ) (hB : 0 ≤ B) (hc : 0 < c) (hcd : c ≤ d) (J : ℕ)
    (hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧ Z i ≤ X i * Real.log (X i) ^ B) :
    ∀ᶠ i in l, 2 ≤ P i ∧ ∀ j : ℕ, j ≤ J →
      1 ≤ c * (h i * P i ^ j) ∧ d * (h i * P i ^ j) ≤ Z i := by
  have hh : Tendsto h l atTop := by
    apply tendsto_atTop_mono' l _ (Real.tendsto_exp_atTop.comp hs.1.1)
    filter_upwards [log_h_ge_rpow hs.1 1, hs.1.2.1] with i hlog hpos
    rw [Real.rpow_one] at hlog
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (zero_lt_one.trans hpos.1))
  have hsmall := (tendsto_order.mp (Quant.comparison_length l t h P hs.1)).2 1 zero_lt_one
  have hscale := WeightMom.rescaledLocationScale l t h P X Z s ν B (J + 1 : ℝ)
    hB (by positivity) hs hZ
  filter_upwards [hh.eventually_ge_atTop (max 2 c⁻¹), hsmall, hs.1.2.1, hscale,
    (large_location_lower hs (B + (J + 1 : ℝ))).eventually_ge_atTop d]
    with i hh hsmall hpos hscale hbig
  have hP : 0 < P i := zero_lt_one.trans hpos.2
  have hhp : h i ≤ P i := by simpa using ((div_lt_iff₀ hP).mp hsmall).le
  refine ⟨((le_max_left _ _).trans hh).trans hhp, fun j hj => ⟨?_, ?_⟩⟩
  · have hh' := (le_max_right 2 c⁻¹).trans hh
    have hpow := one_le_pow₀ hpos.2.le (n := j)
    calc
      1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ h i * c := mul_le_mul_of_nonneg_right hh' hc.le
      _ ≤ c * (h i * P i ^ j) := by
        have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le (zero_lt_one.trans hpos.1).le)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  · let δ := P i ^ (J + 1)
    have hδ : 0 < δ := pow_pos hP _
    have hδR : δ = P i ^ (J + 1 : ℝ) := by rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    have hlow := (hscale δ (one_le_pow₀ hpos.2.le) hδR.le).1
    calc
      _ ≤ d * δ := by
        apply mul_le_mul_of_nonneg_left _ (hc.le.trans hcd)
        calc
          _ ≤ P i * P i ^ J := mul_le_mul hhp (pow_le_pow_right₀ hpos.2.le hj)
            (by positivity) hP.le
          _ = δ := by simp [δ, pow_succ, mul_comm]
      _ ≤ Z i := (le_div_iff₀ hδ).mp (hbig.trans hlow)


private theorem location_measure_singleton (x : ℝ) : locationMeasure {x} = 0 := by
  simp [locationMeasure, withDensity_apply _ (measurableSet_singleton x)]

set_option maxHeartbeats 600000 in
private theorem uniform_interval_net {ι : Type*} (l : Filter ι) (t h P ζ : ι → ℝ)
    (k B : ℕ) (T : ι → Set IntegerSequence)
    (hs : GrowthRegime l t h P) (hζ : ∀ᶠ i in l, 0 < ζ i ∧ ζ i ≤ 1)
    (hζQ : QBound l t (fun i => (ζ i)⁻¹)) (hT : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ a ∈ T i, ControlledSpec.IsTestAt.{0,0} k (t i) C a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      ∀ (I : ShortInterval), (I.integers.card : ℝ) ≤ P i ^ B →
        ∃ (q : ℕ) (g : Fin q → IntegerSequence), (∀ j, g j ∈ T i) ∧
          (∀ F ∈ T i, ∃ j, ∀ n ∈ I.integers, ‖F n - g j n‖ ≤ ζ i) ∧
          Real.log (q : ℝ) ≤ Real.exp (t i ^ C) := by
  let f : ι × ShortInterval → ι := Prod.fst
  let E : Set (ι × ShortInterval) := {x | (x.2.integers.card : ℝ) ≤ P x.1 ^ B}
  let L := comap f l ⊓ 𝓟 E
  have hf : Tendsto f L l := tendsto_inf_left tendsto_comap
  obtain ⟨K, hK, hK'⟩ := hs.2.2.2
  have hscale : GrowthRegime L (t ∘ f) (h ∘ f) (P ∘ f) :=
    ⟨hs.1.comp hf, hf.eventually hs.2.1, hs.2.2.1.comp hf, K, hK, hf.eventually hK'⟩
  obtain ⟨Cζ, hCζ, hCζ'⟩ := hζQ
  have hζQ' : QBound L (t ∘ f) (fun x => (ζ (f x))⁻¹) :=
    ⟨Cζ, hCζ, hf.eventually hCζ'⟩
  obtain ⟨C, hC, hT'⟩ := hT
  have hlen : ∀ᶠ x in L, (x.2.integers.card : ℝ) ≤ (P ∘ f) x ^ B :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  obtain ⟨C', hC', hn⟩ := Net.controlled_net L (t ∘ f) (h ∘ f) (P ∘ f) (ζ ∘ f)
    (fun x => x.2.integers.card) (fun x => ⌊x.2.v⌋) k (T ∘ f) hscale ⟨B, hlen⟩
    (hf.eventually hζ) hζQ' ⟨C, hC, hf.eventually hT'⟩
  refine ⟨C', hC', ?_⟩
  have hh := eventually_comap.mp (eventually_inf_principal.mp hn)
  filter_upwards [hh] with i hi I hI
  obtain ⟨q, g, hg, hq⟩ := hi (i, I) rfl hI
  refine ⟨q, g, hg.1, ?_, hq⟩
  intro F hF
  obtain ⟨j, hnear⟩ := hg.2 F hF
  refine ⟨j, fun n hn => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (Quant.residue_coordinate I n).mp hn
  rw [initialSegment, Finset.mem_Icc] at ha
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have ha' : a < I.integers.card := by omega
  simpa [Nat.cast_add, add_assoc] using hnear ⟨a, ha'⟩

private theorem tail_mul_small {G a M B k q : ℝ} (hG : 100 ≤ G) (_ha : 0 ≤ a)
    (haG : Real.exp a ≤ G) (hM : G ^ (8 : ℕ) ≤ M)
    (hB : 0 ≤ B) (hBG : B ≤ G / M) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hlogk : Real.log k ≤ G) (hlogq : Real.log q ≤ G) :
    k * (q * BernSpec.tailBound 4 (1 / 32) (2 * B) (M * (2 * B)^2) (Real.exp (-a))) ≤
      Real.exp (-a) := by
  have hG0 : 0 < G := by linarith
  have hM0 : 0 < M := (pow_pos hG0 8).trans_le hM
  by_cases hb : B = 0
  · simp [hb, BernSpec.tailBound, Real.exp_nonneg]
  by_cases hk0 : k = 0
  · simp [hk0, Real.exp_nonneg]
  by_cases hq0 : q = 0
  · simp [hq0, Real.exp_nonneg]
  have hb0 := lt_of_le_of_ne hB (Ne.symm hb)
  have hu0 := Real.exp_pos (-a)
  have hu : G⁻¹ ≤ Real.exp (-a) := by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) haG
  have hsmall : 2 * B ≤ 2 * G / M := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hBG (by norm_num : (0 : ℝ) ≤ 2)
  have hvar : M * (2 * B)^2 ≤ 4 * G ^ 2 / M := by
    calc
      _ ≤ M * (2 * G / M)^2 := by gcongr
      _ = _ := by field_simp; ring
  have hterm₁ : G ^ 4 / 4 ≤ Real.exp (-a) ^ 2 / (M * (2 * B)^2) := by
    calc
      _ = G⁻¹ ^ 2 / (4 * G ^ 2 / G ^ (8 : ℕ)) := by field_simp
      _ ≤ _ := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (inv_nonneg.mpr hG0.le) hu 2)
          (by positivity)
        exact hvar.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hM)
  have hterm₂ : G ^ 4 / 4 ≤ Real.exp (-a) / (2 * B) := by
    calc
      _ ≤ G ^ 6 / 2 := by
        have hh : 1 ≤ G ^ 2 := one_le_pow₀ (by linarith)
        nlinarith only [mul_nonneg (show 0 ≤ G ^ 4 by positivity) (sub_nonneg.mpr hh)]
      _ = G⁻¹ / (2 * G / G ^ (8 : ℕ)) := by field_simp
      _ ≤ _ := div_le_div₀ (by positivity) hu (by positivity)
        (hsmall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hM))
  have hlarge : 128 * G ≤ G ^ 4 / 4 := by
    have hh : (100 : ℝ)^3 ≤ G^3 := pow_le_pow_left₀ (by norm_num) hG 3
    calc
      _ ≤ (100 : ℝ)^3 * G / 4 := by linarith only [hG0]
      _ ≤ _ := by
        rw [pow_succ G 3]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hG0.le) (by norm_num)
  have hmin := le_min (hlarge.trans hterm₁) (hlarge.trans hterm₂)
  have hal : a ≤ G := (by linarith [Real.add_one_le_exp a] : a ≤ Real.exp a).trans haG
  have hlog4 : Real.log 4 ≤ G := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [BernSpec.tailBound, ite_eq_right (not_or.mpr ⟨by positivity, by positivity⟩),
    ← Real.exp_log (show 0 < k from lt_of_le_of_ne hk (Ne.symm hk0)),
    ← Real.exp_log (show 0 < q from lt_of_le_of_ne hq (Ne.symm hq0)),
    ← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [hmin, hal, hlog4, hlogk, hlogq]

private theorem label_count_dominates_short_powers {ι : Type*} {l : Filter ι}
    {t h P X : ι → ℝ} {s : ι → Finset ℕ} {ν : ι → ℕ → ℝ}
    (hs : LocalScale l t h P X s ν) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ i in l, h i ^ D ≤ ((s i).card : ℝ) := by
  obtain ⟨C, hC, hband⟩ := hs.2
  have he := log_h_ge_rpow hs.1 C
  have hh := (tendsto_order.mp (Quant.short_length_subpower l t h P hs.1).2).2
    (1 / (D + 1)) (by positivity)
  filter_upwards [he, hh, hband, hs.1.2.1] with i he hh hband hpos
  have hhpos := zero_lt_one.trans hpos.1
  have hPpos := zero_lt_one.trans hpos.2
  have hl := (div_lt_iff₀ (Real.log_pos hpos.2)).mp hh
  have hl' : (D + 1) * Real.log (h i) ≤ Real.log (P i) := by
    have hh' := (lt_div_iff₀ (show 0 < D + 1 by positivity)).mp
      (by simpa [div_eq_inv_mul] using hl)
    linarith only [hh']
  calc
    h i ^ D = Real.exp (D * Real.log (h i)) := by rw [Real.rpow_def_of_pos hhpos]; congr 1; ring
    _ ≤ Real.exp (Real.log (P i) - t i ^ C) := Real.exp_le_exp.mpr (by linarith only [hl', he])
    _ = P i * Real.exp (-(t i ^ C)) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hPpos]
    _ ≤ _ := hband.2.2.2

private theorem prior_scale_short_power {ι : Type*} {l : Filter ι} {t h P R : ι → ℝ}
    {old : ι → Finset ℕ} {μ : ι → ℕ → ℝ}
    (hs : GrowthRegime l t h P) (ho : PreviousPrimeBand l t h R old μ) :
    ∀ᶠ i in l, R i ≤ h i ^ (3 / 2 : ℝ) := by
  have hlim := (tendsto_order.mp ho.2.1).2 (3 / 2 : ℝ) (by norm_num)
  filter_upwards [ho.1, hlim, hs.2.1] with i hi hl hp
  have hh := (div_lt_iff₀ (Real.log_pos hp.1)).mp hl
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hp.1)]
  exact (Real.exp_log hi.2.1).symm.le.trans (Real.exp_le_exp.mpr (by linarith only [hh]))

private theorem short_tendsto {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) : Tendsto h l atTop := by
  apply tendsto_atTop_mono' l _ (Real.tendsto_exp_atTop.comp hs.1)
  filter_upwards [log_h_ge_rpow hs 1, hs.2.1] with i hlog hpos
  rw [Real.rpow_one] at hlog
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (zero_lt_one.trans hpos.1))

private theorem previous_weight_bounds {R : ℝ} {s : Finset ℕ} {ν : ℕ → ℝ}
    (hs : PrimeBandLaw R s ν) {n : ℕ} :
    0 ≤ previousWeight (some (s, ν)) n ∧ previousWeight (some (s, ν)) n ≤ 4 * R ^ 2 := by
  rw [Quant.previous_weight_formula.2]
  have hν := hs.1.1
  refine ⟨Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq =>
    mul_nonneg (mul_nonneg (hν p hp) (hν q hq)) (ite_nonneg (Nat.cast_nonneg _) le_rfl), ?_⟩
  calc
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, (ν p * ν q) * (4 * R ^ 2) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hν p hp) (hν q hq))
      split_ifs
      · push_cast
        calc
          _ ≤ (2 * R) * (2 * R) :=
            mul_le_mul (hs.2 p hp).2.2.1 (hs.2 q hq).2.2.1 (Nat.cast_nonneg _) (by linarith [(hs.2 p hp).2.2.1, Nat.cast_nonneg (α := ℝ) p])
          _ = _ := by ring
      · positivity
    _ = _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hs.1.2, one_mul]

private theorem norm_average_le_uniform (I : ShortInterval) (hI : 0 < I.length)
    (W : ℤ → ℝ) (F : IntegerSequence) {U : ℝ}
    (hW : ∀ n, 0 ≤ W n ∧ W n ≤ U)
    (hF : ∀ n ∈ I.integers, ‖F n‖ ≤ 1) :
    ‖I.average F W‖ ≤ U * (1 + 1 / I.length) := by
  refine (norm_average_le I hI W (fun _ => 1) F (fun n => (hW n).1) hF).trans ?_
  simp only [realAverage, mul_one]
  calc
    _ ≤ ((I.integers.card : ℝ) * U) / I.length := by
      apply div_le_div_of_nonneg_right _ hI.le
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := I.integers) (fun n _ => (hW n).2)
    _ ≤ _ := by
      have h := window_card_bounds I hI.le
      have hU : 0 ≤ U := (hW 0).1.trans (hW 0).2
      apply (div_le_iff₀ hI).mpr
      convert mul_le_mul_of_nonneg_right h.2 hU using 1
      field_simp

private theorem one_grid_mass_eq (I : ShortInterval) {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hs : ∀ p ∈ s, p.Prime)
    (hW : ∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n) :
    oneGridMass I s ν W = realAverage I (fun n => W n * currentWeight s ν n.natAbs) := by
  have heq (n : ℤ) : transport s ν (fun _ _ => 1) n = (currentWeight s ν n.natAbs : ℂ) := by
    rw [Quant.current_weight_formula]
    simp only [transport, weightedAverage, Complex.real_smul, Complex.ofReal_sum,
      Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hh : p ∣ n.natAbs <;> simp [gridComponent, Int.natCast_dvd, hh]
  change (oneGrid I s ν W (fun _ _ => 1) (fun _ => 1)).re = _
  rw [Pairing.one_grid_transport I s ν W _ _ hs hW]
  simpa [heq, conjugate] using average_real I W (fun n => currentWeight s ν n.natAbs)

private theorem current_nonneg {s : Finset ℕ} {ν : ℕ → ℝ} (hs : IsProbabilityWeight s ν)
    (n : ℕ) : 0 ≤ currentWeight s ν n := by
  rw [Quant.current_weight_formula]
  exact Finset.sum_nonneg fun p hp =>
    mul_nonneg (hs.1 p hp) (ite_nonneg (Nat.cast_nonneg _) le_rfl)


private theorem row_bound (I : ShortInterval) {P h c : ℝ} {s : Finset ℕ} {ν : ℕ → ℝ}
    (hs : PrimeBandLaw P s ν) (hP : 0 < P) (hI : c * h * P ≤ I.length)
    (hh : 3 ≤ h) (hch : 2 ≤ c * h) {W : ℤ → ℝ}
    (hW : ∀ n, 0 ≤ W n ∧ W n ≤ 4 * h ^ 3)
    {p : ℕ} (hp : p ∈ s) (f F : IntegerSequence)
    (hf : ∀ n ∈ (I.divide (p : ℝ)).integers, ‖f n‖ ≤ 1)
    (hF : OneBoundedOnIntegers F) :
    ‖(ν p : ℂ) * (I.divide (p : ℝ)).average
      (fun n => f n * conjugate (F ((p : ℤ) * n))) W‖ ≤ h ^ 6 / (s.card : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hs.2 p hp).1.pos
  have hlen : 1 ≤ (I.divide (p : ℝ)).length := by
    change 1 ≤ I.length / (p : ℝ)
    apply (le_div_iff₀ hp0).mpr
    rw [one_mul]
    exact (hs.2 p hp).2.2.1.trans
      ((mul_le_mul_of_nonneg_right hch hP.le).trans hI)
  have hn := norm_average_le_uniform _ (zero_lt_one.trans_le hlen) W
    (fun n => f n * conjugate (F ((p : ℤ) * n))) hW (fun n hn => by
      rw [norm_mul]
      change ‖f n‖ * ‖(starRingEnd ℂ) (F _)‖ ≤ _
      rw [Complex.norm_conj]
      simpa only [one_mul] using
        mul_le_mul (hf n hn) (hF ((p : ℤ) * n)) (norm_nonneg _) zero_le_one)
  have hsmall : 1 / (I.divide (p : ℝ)).length ≤ 1 := by
    simpa [one_div] using inv_le_one_of_one_le₀ hlen
  have havg := hn.trans (mul_le_mul_of_nonneg_left
    (show 1 + 1 / (I.divide (p : ℝ)).length ≤ 2 by linarith) (by positivity))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs.1.1 p hp)]
  calc
    _ ≤ (2 / (s.card : ℝ)) * (4 * h ^ 3 * 2) :=
      mul_le_mul (hs.2 p hp).2.2.2.2 havg (norm_nonneg _) (by positivity)
    _ = (16 * h ^ 3) / (s.card : ℝ) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hh3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hh 3
      nlinarith only [mul_nonneg (show 0 ≤ h^3 by positivity) (show 0 ≤ h^3 - 16 by linarith)]

private theorem cross_bound (I : ShortInterval) (hI : 1 ≤ I.length)
    {s : Finset ℕ} {ν : ℕ → ℝ} {P : ℝ} (hs : PrimeBandLaw P s ν) (hP : 1 ≤ P)
    {W : ℤ → ℝ} (hW : ∀ n, 0 ≤ W n ∧ W n ≤ 4 * P ^ 3)
    (x y : GridArray)
    (hx : ∀ p ∈ s, ∀ n ∈ (I.divide (p : ℝ)).integers, ‖x p n‖ ≤ 1)
    (hy : ∀ p ∈ s, ∀ n ∈ (I.divide (p : ℝ)).integers, ‖y p n‖ ≤ 1) :
    ‖twoGrid I s ν W x y‖ ≤ 100 * P ^ 6 := by
  have hterm p (hp : p ∈ s) q (hq : q ∈ s) :
      ‖twoGridTerm I W x y p q‖ ≤ 100 * P ^ 6 := by
    have hp0 := (hs.2 p hp).1.pos
    have hq0 := (hs.2 q hq).1.pos
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    let L := I.divide ((p : ℝ) * q)
    have hL : 0 < L.length := div_pos (zero_lt_one.trans_le hI) (mul_pos hpR hqR)
    have hdiv : 1 / L.length ≤ 4 * P ^ 2 := by
      change 1 / (I.length / ((p : ℝ) * q)) ≤ _
      rw [div_div_eq_mul_div, one_mul]
      apply (div_le_iff₀ (zero_lt_one.trans_le hI)).mpr
      calc
        _ ≤ (2 * P) * (2 * P) :=
          mul_le_mul (hs.2 p hp).2.2.1 (hs.2 q hq).2.2.1 hqR.le (by positivity)
        _ = 4 * P ^ 2 := by ring
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hI
    refine (norm_average_le_uniform L hL W _ hW (fun n hn => ?_)).trans ?_
    · rw [norm_mul]
      change ‖x p _‖ * ‖(starRingEnd ℂ) (y q _)‖ ≤ _
      rw [Complex.norm_conj]
      have hxp := mem_mul_of_mem_divide (I.divide (p : ℝ)) hq0
        (by rwa [divide_divide])
      have hyq := mem_mul_of_mem_divide (I.divide (q : ℝ)) hp0
        (by rwa [divide_divide, mul_comm (q : ℝ)])
      simpa only [one_mul] using
        mul_le_mul (hx p hp _ hxp) (hy q hq _ hyq) (norm_nonneg _) zero_le_one
    · calc
        _ ≤ 4 * P ^ 3 * (1 + 4 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hdiv _) (by positivity)
        _ ≤ 4 * P ^ 3 * (5 * P ^ 2) := by
          have hp2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
          gcongr
          linarith
        _ = 20 * P ^ 5 := by ring
        _ ≤ _ := by
          rw [pow_succ P 5]
          nlinarith only [mul_nonneg (show 0 ≤ P^5 by positivity) (show 0 ≤ P - 1 by linarith),
            show 0 ≤ P^5 by positivity]
  unfold twoGrid weightedAverage
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ s, ν p * (∑ q ∈ s, ν q * (100 * P ^ 6)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_smul, Real.norm_of_nonneg (hs.1.1 p hp)]
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) (hs.1.1 p hp)
      intro q hq
      rw [norm_smul, Real.norm_of_nonneg (hs.1.1 q hq)]
      exact mul_le_mul_of_nonneg_left (hterm p hp q hq) (hs.1.1 q hq)
    _ = _ := by simp_rw [← Finset.sum_mul, hs.1.2, one_mul]


/-- A single exceptional set controls every member of a finite family
of nonnegative location averages. -/
private theorem exceptional_family {a b Z L T : ℝ} (ha : 0 < a) (hZ : 0 < Z)
    (_hL : 0 ≤ L) (hT : 0 < T)
    (J : ℕ) (f : Fin J → ℝ → ℝ)
    (hf : ∀ j, Measurable (f j) ∧ IntegrableOn (f j) (locationRange Z a b) locationMeasure ∧
      (∀ z ∈ locationRange Z a b, 0 ≤ f j z) ∧
      (∫ z in locationRange Z a b, f j z ∂locationMeasure) ≤ L) :
    ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange Z a b ∧
      locationMeasure bad ≤ ENNReal.ofReal ((J : ℝ) * L / T) ∧
      ∀ j z, z ∈ locationRange Z a b \ bad → f j z ≤ T := by
  let S := locationRange Z a b
  let g : ℝ → ℝ := fun z => ∑ j, f j z
  let bad := {z | T ≤ g z} ∩ S
  have hS : MeasurableSet S := measurableSet_Icc
  have hg : Measurable g := Finset.measurable_sum _ fun j _ => (hf j).1
  have hb₀ : MeasurableSet {z | T ≤ g z} := measurableSet_le measurable_const hg
  have hgn : ∀ z ∈ S, 0 ≤ g z := fun z hz =>
    Finset.sum_nonneg fun j _ => (hf j).2.2.1 z hz
  have hgi : IntegrableOn g S locationMeasure :=
    integrable_finsetSum _ (fun j _ => (hf j).2.1)
  have hbfin : locationMeasure bad ≠ ⊤ := by
    have hfinV : volume S < ⊤ := by simp [S, locationRange, Real.volume_Icc]
    have hfinL : locationMeasure S < ⊤ := by
      rw [locationMeasure, withDensity_apply _ hS]
      calc
        _ ≤ ∫⁻ _ in S, ENNReal.ofReal (a * Z)⁻¹ := by
          apply lintegral_mono_ae
          exact ae_restrict_of_forall_mem hS fun z hz =>
            ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos ha hZ) hz.1)
        _ < ⊤ := by simpa [setLIntegral_const] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinV
    exact ((measure_mono Set.inter_subset_right).trans_lt hfinL).ne
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_restrict_of_forall_mem hS hgn) hgi T
  rw [measureReal_restrict_apply hb₀] at hm
  refine ⟨bad, hb₀.inter hS, Set.inter_subset_right, ?_, ?_⟩
  · have hv : locationMeasure.real bad ≤ (J : ℝ) * L / T := by
      apply (le_div_iff₀ hT).mpr
      rw [mul_comm]
      refine hm.trans ?_
      dsimp [g]
      rw [integral_finsetSum _ (fun j _ => (hf j).2.1)]
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J)))
        (fun j _ => (hf j).2.2.2)
    have hh := ENNReal.ofReal_le_ofReal hv
    simpa [measureReal_def, ENNReal.ofReal_toReal hbfin] using hh
  · intro j z hz
    have hgt : g z < T := lt_of_not_ge (fun h => hz.2 ⟨h, hz.1⟩)
    exact (Finset.single_le_sum (fun k _ => (hf k).2.2.1 z hz.1)
      (Finset.mem_univ j)).trans hgt.le

/-- Use a measurable constant or proportional extension of the window length
and bound the location integral by the first moment on a long interval. -/
private theorem location_mass_bound {a b Z c d H : ℝ}
    (ha : 0 < a) (hab : a < b) (hZ : 0 < Z) (hc : 0 < c) (hcd : c ≤ d)
    (hH : 0 < H) (hU : d * H ≤ Z) (V : ℝ → ℝ)
    (hwin : ∀ z ∈ locationRange Z a b, c * H ≤ V z ∧ V z ≤ d * H)
    (hform : ∃ v : ℝ, 0 < v ∧
      ((∀ z ∈ locationRange Z a b, V z = v) ∨
       (∀ z ∈ locationRange Z a b, V z = v * z)))
    (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) {L : ℝ} (hL : 0 ≤ L)
    (hmom : realAverage ⟨a * Z, b * Z + d * H - a * Z⟩ f ≤ L) :
    ∃ g : ℝ → ℝ, Measurable g ∧ IntegrableOn g (locationRange Z a b) locationMeasure ∧
      (∀ z ∈ locationRange Z a b, 0 ≤ g z) ∧
      (∀ z ∈ locationRange Z a b, g z = realAverage ⟨z, V z⟩ f) ∧
      (∫ z in locationRange Z a b, g z ∂locationMeasure) ≤
        ((b - a + 1) / a * (d / c)) * L := by
  obtain ⟨V', hV', heq⟩ : ∃ V' : ℝ → ℝ, Measurable V' ∧
      ∀ z ∈ locationRange Z a b, V z = V' z := by
    obtain ⟨v, _, hh | hh⟩ := hform
    · exact ⟨fun _ => v, measurable_const, hh⟩
    · exact ⟨fun z => v * z, measurable_const.mul measurable_id, hh⟩
  let Q : ShortInterval := ⟨a * Z, b * Z + d * H - a * Z⟩
  have hQ : 0 < Q.length := by
    dsimp [Q]
    nlinarith only [mul_pos (sub_pos.mpr hab) hZ, mul_nonneg (hc.le.trans hcd) hH.le]
  have hVL z (hz : z ∈ locationRange Z a b) := (heq z hz) ▸ hwin z hz
  obtain ⟨hint, hi⟩ := location_average_le a b Z (c * H) (d * H) ha hZ
    (mul_pos hc hH) (mul_nonneg (hc.le.trans hcd) hH.le)
    V' hV' _ measurableSet_Icc (fun _ hz => hz) hVL f hf
  refine ⟨fun z => realAverage ⟨z, V' z⟩ f, measurable_realAverage measurable_id hV' f,
    hint, fun z hz => div_nonneg (Finset.sum_nonneg fun n _ => hf n)
      ((mul_pos hc hH).le.trans (hVL z hz).1), fun z hz => by rw [heq z hz], hi.trans ?_⟩
  have hsum : (∑ n ∈ Q.integers, f n) ≤ Q.length * L := by
    simpa only [mul_comm] using (div_le_iff₀ hQ).mp hmom
  have hratio : Q.length / (a * Z) ≤ (b - a + 1) / a := by
    rw [div_le_div_iff₀ (mul_pos ha hZ) ha]
    dsimp [Q]
    nlinarith only [mul_le_mul_of_nonneg_right hU ha.le]
  rw [mul_div_mul_right _ _ hH.ne']
  have hdc := div_nonneg (hc.le.trans hcd) hc.le
  calc
    _ ≤ (a * Z)⁻¹ * (d / c * (Q.length * L)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hdc)
        (inv_nonneg.mpr (mul_nonneg ha.le hZ.le))
    _ = Q.length / (a * Z) * (d / c) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hratio hdc) hL

private theorem exp_le_short {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) (C : ℝ) :
    ∀ᶠ i in l, Real.exp (t i ^ C) ≤ h i := by
  filter_upwards [log_h_ge_rpow hs C, hs.2.1] with i hi hp
  exact (Real.exp_le_exp.mpr hi).trans_eq (Real.exp_log (zero_lt_one.trans hp.1))

private theorem decay_gap {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) {c A B : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hB : A + 1 ≤ B) :
    ∀ᶠ i in l, c * Real.exp (-(t i ^ B)) < Real.exp (-(t i ^ A)) := by
  filter_upwards [ht.eventually_ge_atTop (max 1 (Real.log c + 2))] with i hi
  have h1 : 1 ≤ t i := (le_max_left _ _).trans hi
  have hp : 1 ≤ t i ^ A := Real.one_le_rpow h1 hA
  have hle := Real.rpow_le_rpow_of_exponent_le h1 hB
  rw [Real.rpow_add_one (by linarith : t i ≠ 0)] at hle
  have hl := (le_max_right 1 _).trans hi
  rw [← Real.exp_log hc, ← Real.exp_add, Real.exp_lt_exp]
  nlinarith only [hle, hl, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h1)]

private theorem weight_bounds {ι : Type*} {l : Filter ι}
    {t h P X R : ι → ℝ} {s old : ι → Finset ℕ} {ν μ : ι → ℕ → ℝ}
    {useOld : Bool} (hs : LocalScale l t h P X s ν)
    (ho : useOld = true → PreviousPrimeBand l t h R old μ) :
    ∀ᶠ i in l, let W := previousGridWeight (oldLaw useOld old μ i)
    (∀ n, 0 ≤ W n ∧ W n ≤ 4 * h i ^ 3) ∧
      (∀ p ∈ s i, ∀ n : ℤ, W ((p : ℤ) * n) = W n) := by
  cases useOld
  · filter_upwards [hs.1.2.1] with i hp
    refine ⟨fun n => ⟨zero_le_one, ?_⟩, fun p hp n => rfl⟩
    change 1 ≤ 4 * h i ^ 3
    have hh : 1 ≤ h i ^ 3 := one_le_pow₀ hp.1.le
    linarith
  · have hold := ho rfl
    have hband := hs.2.choose_spec.2.mono (fun _ hi => hi.2.2.1)
    filter_upwards [hs.1.2.1, hold.1, prior_scale_short_power hs.1 hold,
      Quant.previous_band_disjoint l t h P R s old ν μ hs.1 hold hband, hband]
      with i hp hprev hR hd hband
    refine ⟨fun n => ?_, Pairing.previous_grid_weight_dilation _ _ _ _ hband ?_⟩
    · have hb := previous_weight_bounds hprev.2.2 (n := n.natAbs)
      refine ⟨hb.1, hb.2.trans ?_⟩
      have hr := pow_le_pow_left₀ hprev.2.1.le hR 2
      rw [← Real.rpow_mul_natCast (zero_lt_one.trans hp.1).le] at hr
      norm_num at hr
      exact mul_le_mul_of_nonneg_left hr (by norm_num)
    · intro b m hb
      simp [oldLaw] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨hd, fun p hp => (hprev.2.2.2 p hp).1⟩

private theorem uniform_mass_bounds {ι : Type*} {l : Filter ι}
    {t h P X R Z : ι → ℝ} {s old : ι → Finset ℕ} {ν μ : ι → ℕ → ℝ}
    {useOld : Bool} {a b : ℝ} {J : ℕ} {V : ι → ℕ → ℝ → ℝ}
    (hs : LocalScale l t h P X s ν)
    (ho : useOld = true → PreviousPrimeBand l t h R old μ)
    (hreg : IntervalRegime l h P X Z a b J V) {E : ℝ} (hE : 0 < E) :
    ∃ K T : ℝ, 0 < K ∧ 0 < T ∧ ∀ᶠ i in l,
      let W := previousGridWeight (oldLaw useOld old μ i)
      ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
        locationMeasure bad ≤ ENNReal.ofReal (K * Real.exp (-(t i ^ E))) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ z ∈ locationRange (Z i) a b \ bad,
          ∀ W' : ℤ → ℝ, W' = W ∨ W' = (fun _ => 1) →
            oneGridMass ⟨z, V i j z⟩ (s i) (ν i) W' ≤ Real.exp (t i ^ T) := by
  obtain ⟨ha, hab, hJ, c, d, B, hc, hcd, hB, hreg⟩ := hreg
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨1, 1, one_pos, one_pos, ?_⟩
    filter_upwards with i
    refine ⟨{a * Z i}, measurableSet_singleton _, ?_, ?_, ?_⟩
    · simp [locationRange]
    · simp [location_measure_singleton]
    · simp [locationRange]
  have hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧ Z i ≤ X i * Real.log (X i) ^ B :=
    hreg.mono (fun i hi => ⟨hi.2.2.1, hi.2.2.2.1⟩)
  have hwin := location_windows_bounds hs B c d hB hc hcd J hZ
  obtain ⟨C₁, hC₁, hm₁⟩ := (WeightMom.longWeightMoments l t h P X R s old ν μ useOld hs ho .current).1 1
  obtain ⟨C₂, hC₂, hm₂⟩ := (WeightMom.longWeightMoments l t h P X R s old ν μ useOld hs ho .product).1 1
  let C₀ := max C₁ C₂
  let T := max C₀ E + 2
  let K := (J : ℝ) * (((b - a + 1) / a) * (d / c)) * 2
  have hK : 0 < K := by
    have hj : (0 : ℝ) < J := by exact_mod_cast (zero_lt_one.trans_le hJ)
    have hab' : 0 < b - a + 1 := by linarith
    dsimp [K]
    exact mul_pos (mul_pos hj (mul_pos (div_pos hab' ha) (div_pos (hc.trans_le hcd) hc))) (by norm_num)
  have hT : 0 < T := by
    dsimp [T]
    linarith [le_max_right C₀ E]
  refine ⟨K, T, hK, hT, ?_⟩
  filter_upwards [hreg, hwin, hs.1.2.1, hs.2.choose_spec.2, weight_bounds hs ho,
    hm₁ (B+1) (by positivity), hm₂ (B+1) (by positivity),
    (log_X_tendsto hs).eventually_ge_atTop (max 1 (b-a)⁻¹),
    hs.1.1.eventually_ge_atTop 2] with i hi hwin hh hband hW hm₁ hm₂ hlog ht
  let W := previousGridWeight (oldLaw useOld old μ i)
  let w := fun n : ℤ => currentWeight (s i) (ν i) n.natAbs
  let f := fun n => w n + W n * w n
  let L := 2 * Real.exp (t i ^ C₀)
  have hZp := hi.2.1
  have hw n : 0 ≤ w n := current_nonneg hband.2.2.1.1 _
  have hf n : 0 ≤ f n := add_nonneg (hw n) (mul_nonneg (hW.1 n).1 (hw n))
  have hLp : 0 ≤ L := by positivity
  have hlong (Q : ShortInterval) (hQv : 0 ≤ Q.v)
      (hQL : X i * Real.log (X i) ^ (-(B+1)) ≤ Q.length) :
      realAverage Q f ≤ L := by
    have hEq : realAverage Q f =
      longMean Q (localWeight .current (s i) (ν i) (oldLaw useOld old μ i)) +
      longMean Q (localWeight .product (s i) (ν i) (oldLaw useOld old μ i)) := by
      unfold realAverage longMean
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : 0 ≤ n := by
        have hnv := (mem_integers Q n).mp hn
        exact_mod_cast hQv.trans hnv.1.le
      have habs : n.natAbs = n.toNat := by
        lift n to ℕ using hn0
        simp
      simp [f, w, W, habs, previousGridWeight, localWeight]
    rw [hEq]
    have H₁ := (le_abs_self _).trans (by simpa only [pow_one] using hm₁ Q hQv hQL)
    have H₂ := (le_abs_self _).trans (by simpa only [pow_one] using hm₂ Q hQv hQL)
    have H₁' := H₁.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left C₁ C₂)))
    have H₂' := H₂.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right C₁ C₂)))
    dsimp [L, C₀]
    linarith only [H₁', H₂']
  have hlogp : 0 < Real.log (X i) := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  have hgap : 1 ≤ (b-a) * Real.log (X i) := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlog) (sub_nonneg.mpr hab.le)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne')] at this
  have hfamily (j : Fin J) :
      ∃ g : ℝ → ℝ, Measurable g ∧ IntegrableOn g (locationRange (Z i) a b) locationMeasure ∧
        (∀ z ∈ locationRange (Z i) a b, 0 ≤ g z) ∧
        (∀ z ∈ locationRange (Z i) a b,
          g z = realAverage ⟨z, V i (j.val + 1) z⟩ f) ∧
        (∫ z in locationRange (Z i) a b, g z ∂locationMeasure) ≤
          ((b-a+1)/a * (d/c)) * L := by
    let j' := j.val + 1
    have hj' : j' ≤ J := Nat.succ_le_of_lt j.isLt
    let H := h i * P i ^ j'
    have hH : 0 < H := mul_pos (zero_lt_one.trans hh.1)
      (pow_pos (zero_lt_one.trans hh.2) _)
    obtain ⟨hw', hform⟩ := hi.2.2.2.2 j' (by dsimp [j']; omega) hj'
    apply location_mass_bound ha hab hZp hc hcd hH (hwin.2 j' hj').2 _ hw' hform f hf hLp
    apply hlong _ (by positivity)
    change _ ≤ b * Z i + d * H - a * Z i
    calc
      _ = (X i * Real.log (X i) ^ (-B)) / Real.log (X i) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hlogp]
        congr 2
        ring
      _ ≤ (b-a) * Z i := by
        apply (div_le_iff₀ hlogp).mpr
        exact hi.2.2.1.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hgap) hZp.le])
      _ ≤ _ := by nlinarith only [mul_nonneg (hc.le.trans hcd) hH.le]
  choose g hg using hfamily
  have hpos : 0 ≤ (b - a + 1) / a * (d / c) := by
    exact mul_nonneg (div_nonneg (by linarith) ha.le) (div_nonneg (hc.le.trans hcd) hc.le)
  obtain ⟨bad, hbad, hsub, hmeasure, hgood⟩ := exceptional_family ha hZp
    (mul_nonneg hpos hLp) (Real.exp_pos (t i ^ T)) J g
    (fun j => ⟨(hg j).1, (hg j).2.1, (hg j).2.2.1, (hg j).2.2.2.2⟩)
  have hrate : Real.exp (t i ^ C₀) / Real.exp (t i ^ T) ≤ Real.exp (-(t i ^ E)) := by
    rw [← Real.exp_sub, Real.exp_le_exp]
    have h1 : 1 ≤ t i := by linarith
    have h0 : 0 < t i := by linarith
    have hC' := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left C₀ E)
    have hE' := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right C₀ E)
    dsimp [T]
    rw [Real.rpow_add h0, Real.rpow_two]
    nlinarith only [hC', hE', mul_nonneg (Real.rpow_nonneg h0.le (max C₀ E))
      (show 0 ≤ t i ^ 2 - 2 by nlinarith)]
  refine ⟨bad, hbad, hsub, hmeasure.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · convert mul_le_mul_of_nonneg_left hrate hK.le using 1
    dsimp [K, L]
    ring
  · intro j hj hjJ z hz U hU
    let k : Fin J := ⟨j-1, by omega⟩
    have hk : k.val + 1 = j := by dsimp [k]; omega
    have hg' := hgood k z hz
    rw [(hg k).2.2.2.1 z hz.1, hk] at hg'
    rw [one_grid_mass_eq _ (fun p hp => (hband.2.2.1.2 p hp).1) (by
      rcases hU with rfl | rfl
      · exact hW.2
      · intros; rfl)]
    refine le_trans ?_ hg'
    apply div_le_div_of_nonneg_right (Finset.sum_le_sum ?_)
    · exact (mul_nonneg hc.le (mul_nonneg (zero_le_one.trans hh.1.le)
        (pow_nonneg (zero_le_one.trans hh.2.le) _))).trans ((hi.2.2.2.2 j hj hjJ).1 z hz.1).1
    · intro n _
      rcases hU with rfl | rfl
      · dsimp [f, w, W]
        linarith only [hw n]
      · change 1 * w n ≤ w n + W n * w n
        rw [one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (hW.1 n).1 (hw n))


private theorem tail_mono {D M u v : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    BernSpec.tailBound 4 (1/32) (2*D) (M*(2*D)^2) v ≤
      BernSpec.tailBound 4 (1/32) (2*D) (M*(2*D)^2) u := by
  unfold BernSpec.tailBound
  split_ifs with he
  · exact le_rfl
  · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    apply mul_le_mul_of_nonpos_left _ (by norm_num)
    exact min_le_min (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu huv 2) (by positivity))
      (div_le_div_of_nonneg_right huv (by positivity))

set_option maxHeartbeats 650000 in
theorem rounding_scales.{w} : CenterHullScalesSpec.roundingScalesStatement.{w} := by
  intro ι l t h P X R Z s old ν μ useOld a b J V hs ho hreg A C d hA hC E hE
  obtain ⟨K, T, hK, hT, hmass⟩ := uniform_mass_bounds hs ho hreg hE
  let H := max T (C+1) + 2
  let ζ := fun i => Real.exp (-(t i ^ H))
  let S := fun i => {F : IntegerSequence | ControlledSpec.IsTestAt.{0,0} d (t i) C F}
  have hH : 0 < H := by dsimp [H]; linarith [le_max_left T (C+1)]
  have hζ : ∀ᶠ i in l, 0 < ζ i ∧ ζ i ≤ 1 := by
    filter_upwards [hs.1.1.eventually_ge_atTop 1] with i ht
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by linarith) _))⟩
  have hζQ : QBound l t (fun i => (ζ i)⁻¹) := by
    refine ⟨H, hH, Eventually.of_forall fun i => ?_⟩
    simp [ζ, Real.exp_neg, abs_of_pos (Real.exp_pos _)]
  obtain ⟨_, N, _, hN⟩ := WeightMom.intervalRegimeLocationInputs l t h P X Z a b J V hs.1 hreg
  obtain ⟨Cnet, hCnet, hnet⟩ := uniform_interval_net l t h P ζ d ⌈N⌉₊ S hs.1 hζ hζQ
    ⟨C, hC, Eventually.of_forall fun _ _ hF => hF⟩
  obtain ⟨ha, hab, hJ, c, b₀, B₀, hc, hcb, hB₀, hreg⟩ := hreg
  have hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B₀) ≤ Z i ∧ Z i ≤ X i * Real.log (X i) ^ B₀ :=
    hreg.mono (fun i hi => ⟨hi.2.2.1, hi.2.2.2.1⟩)
  have hwin := location_windows_bounds hs B₀ c b₀ hB₀ hc hcb J hZ
  let F := max A (C+1) + 1
  have hAF : A+1 ≤ F := by dsimp [F]; linarith [le_max_left A (C+1)]
  have hCF : C+1 ≤ F := by dsimp [F]; linarith [le_max_right A (C+1)]
  obtain ⟨Clog, hClog, hlog⟩ := Quant.log_powers_qBound l t h P hs.1 1
  refine ⟨K, H, hK, hH, ?_⟩
  filter_upwards [hmass, hnet, hN, hreg, hwin, hs.1.2.1, hs.2.choose_spec.2,
    weight_bounds hs ho, (short_tendsto hs.1).eventually_ge_atTop (max 5 (2/c)),
    (tendsto_order.mp (Quant.comparison_length l t h P hs.1)).2 1 zero_lt_one,
    hs.1.1.eventually_ge_atTop 2, label_count_dominates_short_powers hs 48 (by norm_num),
    exp_le_short hs.1 F, exp_le_short hs.1 Cnet, exp_le_short hs.1 Clog, hlog,
    decay_gap hs.1.1 (c := 8) (by norm_num) hA.le hAF,
    decay_gap hs.1.1 (c := 8) (by norm_num) hC.le (le_refl (C+1))]
    with i hmass hnet hN hreg hwin hpos hband hW hh hhp ht hcount hF hnetH hlogH hlog hdec hdecC
  let W := previousGridWeight (oldLaw useOld old μ i)
  obtain ⟨bad, hb, hbsub, hbm, hmass⟩ := hmass
  refine ⟨fun n => (hW.1 n).1, hW.2, bad, hb, hbsub, hbm, ?_⟩
  intro j hj hjJ z hz
  let I : ShortInterval := ⟨z, V i j z⟩
  have hI : 1 ≤ I.length := (hwin.2 j hjJ).1.trans ((hreg.2.2.2.2 j hj hjJ).1 z hz.1).1
  have hp0 : 0 < P i := zero_lt_one.trans hpos.2
  have hIP : c * h i * P i ≤ I.length := by
    have hpow : P i ^ 1 ≤ P i ^ j := pow_le_pow_right₀ hpos.2.le hj
    rw [pow_one] at hpow
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hc.le (zero_le_one.trans hpos.1.le))).trans
        (by simpa only [mul_assoc] using ((hreg.2.2.2.2 j hj hjJ).1 z hz.1).1)
  have hch : 2 ≤ c * h i := by
    have hh' := (le_max_right 5 _).trans hh
    have hm := mul_le_mul_of_nonneg_left hh' hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at hm
  obtain ⟨n, hn, hn', _⟩ := hN j hj hjJ
  have hcard : (I.integers.card : ℝ) ≤ P i ^ ⌈N⌉₊ := by
    calc
      _ ≤ (n : ℝ) + 1 := by
        have hh : (I.integers.card : ℝ) ≤ n := by exact_mod_cast (hn' z hz.1).2
        linarith
      _ ≤ P i ^ N := hn
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hpos.2.le (Nat.le_ceil _)
  obtain ⟨q, g, hg, hnear, hq⟩ := hnet I hcard
  let M : ℝ := (s i).card
  let G := h i ^ (6 : ℕ)
  let D := G / M
  let B := 100 * P i ^ (6 : ℕ)
  have hh5 : 5 ≤ h i := (le_max_left 5 _).trans hh
  have hG : 100 ≤ G := by
    exact (by norm_num : (100 : ℝ) ≤ 5^6).trans (pow_le_pow_left₀ (by norm_num) hh5 6)
  have hGM : G ^ (8 : ℕ) ≤ M := by
    change ((h i)^6)^8 ≤ _
    rw [← pow_mul]
    exact (Real.rpow_natCast (h i) 48).symm.le.trans hcount
  have hhP : h i ≤ P i := by simpa using ((div_lt_iff₀ hp0).mp hhp).le
  have hgUnit k : OneBoundedOnIntegers (g k) := Controlled.test_oneBounded d _ _ _ _ (hg k)
  refine ⟨q, g, D, B, by positivity, by positivity, fun k => ⟨hg k, hgUnit k⟩, hnear, ?_, ?_, ?_⟩
  · intro U hU
    constructor
    · intro p hp k f hf
      apply row_bound I hband.2.2.1 hp0 hIP (by linarith) hch _ hp f (g k) hf (hgUnit k)
      intro n
      rcases hU with rfl | rfl
      · exact hW.1 n
      · refine ⟨zero_le_one, ?_⟩
        have hh' : 1 ≤ h i ^ 3 := one_le_pow₀ hpos.1.le
        linarith
    · have hmesh : Real.exp (t i ^ T) * ζ i ≤ Real.exp (-(t i ^ (C+1))) := by
        dsimp [ζ, H]
        rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add (by linarith : 0 < t i), Real.rpow_two]
        have h₁ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t i) (le_max_left T (C+1))
        have h₂ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t i) (le_max_right T (C+1))
        nlinarith only [h₁, h₂, mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ t i) (max T (C+1)))
          (show 0 ≤ t i ^ 2 - 2 by nlinarith)]
      have h := mul_le_mul_of_nonneg_left (hmass j hj hjJ z hz U hU) (Real.exp_pos (-(t i ^ H))).le
      change 2 * Real.exp (-(t i ^ (C+1))) + 2 * ζ i * oneGridMass I (s i) (ν i) U ≤ _
      nlinarith only [h, hmesh, hdecC]
  · intro x y hx hy
    apply cross_bound I hI hband.2.2.1 hpos.2.le _ x y hx hy
    intro n
    exact ⟨(hW.1 n).1, (hW.1 n).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhP _) (by norm_num))⟩
  · have hhG : h i ≤ G := by
      dsimp [G]
      simpa only [pow_one] using pow_le_pow_right₀ hpos.1.le (show 1 ≤ (6 : ℕ) by norm_num)
    have hlogP : Real.log (P i) ≤ h i := by
      rw [Real.rpow_one, abs_of_nonneg (Real.log_nonneg hpos.2.le)] at hlog
      exact hlog.trans hlogH
    have hlogB : Real.log (2 * B) ≤ G := by
      have hB' : 2 * B = 200 * P i ^ (6 : ℕ) := by dsimp [B]; ring
      rw [hB', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hh6 : (h i) ^ 6 = (h i)^5 * h i := pow_succ _ _
      have hh5' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hh5 5
      dsimp [G]
      rw [hh6]
      norm_num at hh5'
      nlinarith only [hlogP, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200),
        mul_nonneg (sub_nonneg.mpr hh5')
          (show 0 ≤ h i by positivity), hh5]
    have htF : 0 ≤ t i ^ F := Real.rpow_nonneg (by linarith) _
    have htt := tail_mul_small (G := G) (a := t i ^ F) (M := M) (B := D)
      (k := 2 * B) (q := q) hG htF (hF.trans hhG) hGM (by positivity) le_rfl
      (by positivity) (by positivity) hlogB (hq.trans (hnetH.trans hhG))
    have huv : Real.exp (-(t i ^ F)) ≤ Real.exp (-(t i ^ (C+1))) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by linarith) hCF))
    have hmono := tail_mono (D := D) (M := M) (by positivity) (by positivity) (Real.exp_pos _).le huv
    calc
      _ ≤ B * (2 * (q : ℝ) * BernSpec.tailBound 4 (1/32) (2*D) (M*(2*D)^2)
          (Real.exp (-(t i ^ F)))) := by gcongr
      _ = (2 * B) * ((q : ℝ) * BernSpec.tailBound 4 (1/32) (2*D) (M*(2*D)^2)
          (Real.exp (-(t i ^ F)))) := by ring
      _ ≤ Real.exp (-(t i ^ F)) := htt
      _ < _ := by linarith only [hdec]

end
end LocalUniformity.CenterHullScales
