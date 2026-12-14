import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MeanRestriction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RestrictionVariance
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bern
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import Mathlib.Probability.UniformOn
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace LocalUniformity.MeanRestriction

noncomputable section

open QuantSpec WeightMomSpec LocalWeightsSpec MeanRestrictionSpec

theorem averageVariance : RestrictionVarianceSpec.averageVarianceStatement :=
  RestrictionVariance.averageVariance

open private numeratorSup numerator_bdd testSup_eq testSup_le
  location_measure_le controlled_isOneBounded from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

private theorem testSup_add_le (T : Set IntegerSequence) (I : ShortInterval)
    (f g : IntegerSequence) (ht : ∀ B ∈ T, OneBoundedOnIntegers B)
    (hI : 0 < I.length) :
    testSup T I (fun n => f n + g n) ≤ testSup T I f + testSup T I g := by
  have ha (a : IntegerSequence) : 0 ≤ testSup T I a := by
    rw [testSup_eq T a I ht hI]
    exact div_nonneg (le_csSup (numerator_bdd T a I.integers ht) (Set.mem_insert _ _)) hI.le
  refine (testSup_le T _ I ht hI _ (add_nonneg (ha f) (ha g)) ?_).2
  intro B hB
  have hmem (a : IntegerSequence) : ‖I.average (fun n => a n * B n)‖ ≤ testSup T I a := by
    rw [testSup_eq T a I ht hI]
    simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hI.le]
    exact div_le_div_of_nonneg_right
      (le_csSup (numerator_bdd T a I.integers ht) (Set.mem_insert_of_mem _ ⟨B, hB, rfl⟩)) hI.le
  calc
    _ = ‖I.average (fun n => f n * B n) + I.average (fun n => g n * B n)‖ := by
      simp only [ShortInterval.average, Complex.ofReal_one, one_mul, add_mul, Finset.sum_add_distrib, add_div]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hmem f) (hmem g))

private theorem testSup_neg (T : Set IntegerSequence) (I : ShortInterval)
    (f : IntegerSequence) : testSup T I (fun n => -f n) = testSup T I f := by
  unfold testSup
  simp only [ShortInterval.average, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_div, norm_neg]

private theorem integrable_testSup (m : Measure ℝ) (T : Set IntegerSequence) (f : IntegerSequence)
    (ht : ∀ B ∈ T, OneBoundedOnIntegers B) (v V : ℝ → ℝ)
    (hv : Measurable v) (hV : Measurable V) (E : Set ℝ) (hE : MeasurableSet E)
    (hfin : m E < ⊤) (L : ℝ) (hL : 0 < L) (S : Finset ℤ)
    (hwin : ∀ z ∈ E, L ≤ V z ∧ (ShortInterval.mk (v z) (V z)).integers ⊆ S) :
    IntegrableOn (fun z => testSup T ⟨v z, V z⟩ f) E m := by
  classical
  have hm : Measurable (fun z => (ShortInterval.mk (v z) (V z)).integers) :=
    (measurable_of_countable (fun p : ℤ × ℤ => Finset.Ioc p.1 p.2)).comp
      (hv.floor.prodMk (hv.add hV).floor)
  have hmeas : AEMeasurable (fun z => testSup T ⟨v z, V z⟩ f)
      (m.restrict E) :=
    (((measurable_of_countable (numeratorSup T f)).comp hm).div hV).aemeasurable.congr
      (ae_restrict_of_forall_mem hE fun z hz =>
        (testSup_eq T f ⟨v z, V z⟩ ht (hL.trans_le (hwin z hz).1)).symm)
  letI : IsFiniteMeasure (m.restrict E) := ⟨by simpa [hE] using hfin⟩
  apply Integrable.of_bound hmeas.aestronglyMeasurable ((∑ n ∈ S, ‖f n‖) / L)
  refine ae_restrict_of_forall_mem hE fun z hz => ?_
  let I : ShortInterval := ⟨v z, V z⟩
  have hpos : 0 < I.length := hL.trans_le (hwin z hz).1
  change ‖testSup T I f‖ ≤ _
  rw [testSup_eq T f I ht hpos, Real.norm_eq_abs, abs_of_nonneg]
  · apply div_le_div_of_nonneg_right _ hpos.le |>.trans
      (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) hL (hwin z hz).1)
    apply csSup_le (Set.insert_nonempty _ _)
    rintro x (rfl | ⟨B, hB, rfl⟩)
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · calc
        _ ≤ ∑ n ∈ I.integers, ‖f n * B n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ I.integers, ‖f n‖ := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (ht B hB n)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hwin z hz).2
          (fun n _ _ => norm_nonneg _)
  · exact div_nonneg (le_csSup (numerator_bdd T f I.integers ht) (Set.mem_insert _ _)) hpos.le

private theorem measurable_length_extension {Z a b : ℝ} {V : ℝ → ℝ}
    (h : (∃ v : ℝ, 0 ≤ v ∧ ∀ z ∈ locationRange Z a b, V z = v) ∨
      (∃ θ : ℝ, 0 ≤ θ ∧ ∀ z ∈ locationRange Z a b, V z = θ * z)) :
    ∃ V' : ℝ → ℝ, Measurable V' ∧ ∀ z ∈ locationRange Z a b, V z = V' z := by
  rcases h with ⟨v, _, hv⟩ | ⟨θ, _, hθ⟩
  · exact ⟨fun _ => v, measurable_const, hv⟩
  · exact ⟨fun z => θ * z, measurable_const.mul measurable_id, hθ⟩

private theorem integrable_divided_testSup (m : Measure ℝ)
    (T : Set IntegerSequence) (f : IntegerSequence) (ht : ∀ B ∈ T, OneBoundedOnIntegers B)
    (a b Z δ L U : ℝ) (ha : 0 < a) (hab : a < b) (hZ : 0 < Z) (hδ : 0 < δ)
    (hL : 0 < L) (V : ℝ → ℝ) (hV : WindowLength Z a b L U V)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b)
    (hfin : m E < ⊤) :
    IntegrableOn (fun z => testSup T ((ShortInterval.mk z (V z)).divide δ) f)
      E m := by
  obtain ⟨V', hm, heq⟩ := measurable_length_extension hV.2
  have h := integrable_testSup m T f ht (fun z => z / δ) (fun z => V' z / δ)
    (measurable_id.div_const _) (hm.div_const _) E hE hfin (L / δ) (div_pos hL hδ)
    (Finset.Icc ⌊a * Z / δ⌋ ⌊(b * Z + U) / δ⌋) (by
      intro z hz
      obtain ⟨hlo, hhi⟩ := hV.1 _ (hsub hz)
      rw [← heq z (hsub hz)]
      refine ⟨div_le_div_of_nonneg_right hlo hδ.le, ?_⟩
      intro n hn
      rw [ShortInterval.integers, Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      refine ⟨(Int.floor_mono (div_le_div_of_nonneg_right (hsub hz).1 hδ.le)).trans hn.1.le,
        hn.2.trans (Int.floor_mono ?_)⟩
      rw [← add_div]
      exact div_le_div_of_nonneg_right (add_le_add (hsub hz).2 hhi) hδ.le)
  apply h.congr_fun _ hE
  intro z hz
  simp only [ShortInterval.divide, heq z (hsub hz)]

private theorem divided_testSup_integral
    (T : Set IntegerSequence) (f : IntegerSequence) (ht : ∀ B ∈ T, OneBoundedOnIntegers B)
    (a b Z δ L U : ℝ) (ha : 0 < a) (hab : a < b) (hZ : 0 < Z) (hδ : 0 < δ)
    (hL : 0 < L) (V : ℝ → ℝ) (hV : WindowLength Z a b L U V)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b) :
    (∫ z in E, testSup T ((ShortInterval.mk z (V z)).divide δ) f ∂locationMeasure) =
      ∫ y in (fun z : ℝ => z / δ) '' E,
        testSup T ⟨y, V (δ * y) / δ⟩ f ∂locationMeasure := by
  obtain ⟨V', hm, heq⟩ := measurable_length_extension hV.2
  let g : ℝ → ℝ := fun z => numeratorSup T f
    (ShortInterval.mk (z / δ) (V' z / δ)).integers / (V' z / δ)
  have hg : Measurable g :=
    ((measurable_of_countable (numeratorSup T f)).comp
      ((measurable_of_countable (fun p : ℤ × ℤ => Finset.Ioc p.1 p.2)).comp
        ((measurable_id.div_const δ).floor.prodMk
          ((measurable_id.div_const δ).add (hm.div_const δ)).floor))).div (hm.div_const δ)
  have hpoint z (hz : z ∈ E) :
      testSup T ((ShortInterval.mk z (V z)).divide δ) f = g z := by
    have hx : 0 < V z / δ := div_pos (hL.trans_le (hV.1 _ (hsub hz)).1) hδ
    rw [testSup_eq T f _ ht hx]
    simp only [g, ShortInterval.divide, heq z (hsub hz)]
  have hgin : IntegrableOn g E := by
    have hmass : volume E < ⊤ :=
      (measure_mono hsub).trans_lt (by simp [locationRange])
    exact (integrable_divided_testSup volume T f ht a b Z δ L U ha hab hZ hδ hL
      V hV E hE hsub hmass).congr_fun hpoint hE
  have hE' : MeasurableSet ((fun z : ℝ => z / δ) '' E) := by
    have he : (fun z : ℝ => z / δ) '' E = (fun y : ℝ => δ * y) ⁻¹' E := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [mul_div_cancel₀, mul_comm δ z, hδ.ne'] using hz
      · intro hy
        exact ⟨δ * y, hy, by dsimp; rw [mul_comm, mul_div_cancel_right₀ _ hδ.ne']⟩
    rw [he]
    exact hE.preimage (measurable_const.mul measurable_id)
  rw [setIntegral_congr_fun hE hpoint]
  rw [← (WeightMom.logarithmicUpperBound E g a Z δ ha hZ hδ (fun z hz => (hsub hz).1)
    hE hg (fun z hz => by
      have hpos := div_pos (hL.trans_le (hV.1 _ (hsub hz)).1) hδ
      rw [← hpoint z hz, testSup_eq T f _ ht hpos]
      exact div_nonneg (le_csSup (numerator_bdd T f _ ht) (Set.mem_insert _ _)) hpos.le) hgin).2]
  apply setIntegral_congr_fun hE'
  rintro y ⟨z, hz, rfl⟩
  have he : δ * (z / δ) = z := by field_simp
  change g (δ * (z / δ)) = testSup T ⟨z / δ, V (δ * (z / δ)) / δ⟩ f
  rw [he]
  exact (hpoint z hz).symm


private theorem localScale_pullback {ι κ : Type*} {l : Filter ι} {m : Filter κ}
    {t h P X : ι → ℝ} {s : ι → Finset ℕ} {ν : ι → ℕ → ℝ}
    {f : κ → ι} (hf : Tendsto f m l) (hs : LocalScale l t h P X s ν) :
    LocalScale m (t ∘ f) (h ∘ f) (P ∘ f) (X ∘ f) (s ∘ f) (ν ∘ f) := by
  obtain ⟨⟨ht, hb, hh, K, hK, hP⟩, C, hC, hdata⟩ := hs
  exact ⟨⟨ht.comp hf, hf.eventually hb, hh.comp hf, K, hK, hf.eventually hP⟩,
    C, hC, hf.eventually hdata⟩

private theorem previousBand_pullback {ι κ : Type*} {l : Filter ι} {m : Filter κ}
    {t h R : ι → ℝ} {s : ι → Finset ℕ} {ν : ι → ℕ → ℝ}
    {f : κ → ι} (hf : Tendsto f m l) (hs : PreviousPrimeBand l t h R s ν) :
    PreviousPrimeBand m (t ∘ f) (h ∘ f) (R ∘ f) (s ∘ f) (ν ∘ f) := by
  obtain ⟨hb, hh, C, hC, hdata⟩ := hs
  exact ⟨hf.eventually hb, hh.comp hf, C, hC, hf.eventually hdata⟩

open private log_P_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

/-- Apply the weight estimate uniformly across a moving range of rescaling factors. -/
private theorem rescaledWeightEstimates {ι : Type*} (l : Filter ι)
    (t h P X R Z : ι → ℝ) (primes old : ι → Finset ℕ)
    (ν μ : ι → ℕ → ℝ) (useOld : Bool) (a b : ℝ) (J : ℕ)
    (V : ι → ℕ → ℝ → ℝ) (T : ι × ℝ → Set IntegerSequence)
    (hs : LocalScale l t h P X primes ν)
    (ho : useOld = true → PreviousPrimeBand l t h R old μ)
    (hi : IntervalRegime l h P X Z a b J V) (hab : a < b)
    (d : ℕ) (D : ℝ) (hD : 0 < D)
    (htests : ∀ᶠ i in l, ∀ δ ∈ Set.Icc 1 (2 * P i), ∀ C ∈ T (i, δ),
      ControlledSpec.IsTestAt.{0,0} d (t i) D C)
    (kind : WeightKind) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ δ ∈ Set.Icc 1 (2 * P i),
      ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ E : Set ℝ, MeasurableSet E →
      E ⊆ locationRange (Z i) a b →
      (∫ z in E, testSup (T (i, δ)) ((ShortInterval.mk z (V i j z)).divide δ)
        (centered kind (primes i) (ν i) (oldLaw useOld old μ i)) ∂locationMeasure) ≤
        K * Real.exp (-(t i ^ A)) := by
  obtain ⟨ha, _, _, c, e, B, hc, hce, hB, hreg⟩ := hi
  let f : ι × ℝ → ι := Prod.fst
  let S : Set (ι × ℝ) := {x | x.2 ∈ Set.Icc 1 (2 * P x.1)}
  let m := comap f l ⊓ 𝓟 S
  have hf : Tendsto f m l := tendsto_inf_left tendsto_comap
  let Z' : ι × ℝ → ℝ := fun x => Z x.1 / x.2
  have hδS : ∀ᶠ x in m, x.2 ∈ Set.Icc 1 (2 * P x.1) :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hPh : ∀ᶠ i in l, h i ≤ P i := by
    have hh := Quant.short_length_subpower l t h P hs.1
    filter_upwards [hh.1, (tendsto_order.mp hh.2).2 1 one_pos] with i hp hlim
    exact (Real.log_le_log_iff hp.1 (zero_lt_one.trans hp.2)).1
      (by simpa using ((div_lt_iff₀ (Real.log_pos hp.2)).mp hlim).le)
  have hPbig : ∀ᶠ i in l, max 2 e ≤ P i := by
    filter_upwards [(log_P_tendsto hs.1).eventually_ge_atTop (max 2 e), hs.1.2.1] with i hp hh
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hh.2)]
  have hZ' : ∀ᶠ x in m, X (f x) * Real.log (X (f x)) ^ (-(B + 2)) ≤ Z' x ∧
      Z' x ≤ X (f x) * Real.log (X (f x)) ^ (B + 2) := by
    have hscale := WeightMom.rescaledLocationScale l t h P X Z primes ν B 2 hB (by norm_num)
      hs (hreg.mono fun i hi => ⟨hi.2.2.1, hi.2.2.2.1⟩)
    filter_upwards [hf.eventually hscale, hf.eventually hPbig, hδS] with x hx hp hδ
    exact hx x.2 hδ.1 (hδ.2.trans (by
      rw [Real.rpow_two]
      have hp' := (le_max_left 2 e).trans hp
      nlinarith [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ P x.1 by linarith)]))
  have hs' := localScale_pullback hf hs
  have ho' (huse : useOld = true) := previousBand_pullback hf (ho huse)
  let U : ℝ := (J + 2 : ℕ)
  obtain ⟨K, hK, hbound⟩ := LocalWeights.controlledTests.{0,0,_} m
    (t ∘ f) (h ∘ f) (P ∘ f) (X ∘ f) (R ∘ f) Z' (primes ∘ f) (old ∘ f)
    (ν ∘ f) (μ ∘ f) useOld hs' ho' kind d D hD a b (c / 2) (B + 2) U ha hab
    (by positivity) (by positivity) hZ' A hA
  refine ⟨K, hK, ?_⟩
  have hbound' := eventually_comap.mp (eventually_inf_principal.mp hbound)
  filter_upwards [hbound', htests, hreg, hs.1.2.1, hPh, hPbig]
    with i hbound' ht hr hp hPh hPb δ hδ j hj hj' E hE hsub
  have hδpos : 0 < δ := zero_lt_one.trans_le hδ.1
  have hhi : 0 ≤ h i := (zero_lt_one.trans hp.1).le
  have hPi : 0 ≤ P i := (zero_lt_one.trans hp.2).le
  obtain ⟨hlength, v, hv, hshape⟩ := hr.2.2.2.2 j hj hj'
  have hU : e * (h i * P i ^ j) ≤ P i ^ U := by
    have hh := mul_le_mul ((le_max_right 2 e).trans hPb)
      (mul_le_mul hPh (pow_le_pow_right₀ hp.2.le hj') (pow_nonneg hPi _) hPi)
      (by positivity) hPi
    dsimp [U]
    rw [Real.rpow_natCast]
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have hlow : δ * (c / 2 * h i) ≤ c * (h i * P i ^ j) := calc
    _ ≤ (2 * P i) * (c / 2 * h i) := mul_le_mul_of_nonneg_right hδ.2 (by positivity)
    _ = c * h i * P i := by ring
    _ ≤ c * h i * P i ^ j := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ hp.2.le hj) (by positivity)
    _ = _ := by ring
  have hWin : WindowLength (Z i) a b (δ * (c / 2 * h i)) (δ * P i ^ U) (V i j) := by
    refine ⟨fun z hz => ⟨hlow.trans (hlength z hz).1, (hlength z hz).2.trans
      (hU.trans (le_mul_of_one_le_left (Real.rpow_nonneg hPi _) hδ.1))⟩, ?_⟩
    exact hshape.imp (fun h => ⟨v, hv.le, h⟩) (fun h => ⟨v, hv.le, h⟩)
  let V' : ℝ → ℝ := fun z => V i j (δ * z) / δ
  have hW' : WindowLength (Z i / δ) a b (c / 2 * h i) (P i ^ U) V' :=
    LocalWeights.windowLength_divide _ _ _ _ _ _ _ hδpos hWin
  let E' := (fun z : ℝ => z / δ) '' E
  have hE' : MeasurableSet E' := by
    have he : E' = (fun y : ℝ => δ * y) ⁻¹' E := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have : δ * (z / δ) = z := by field_simp
        simpa [this] using hz
      · intro hy
        exact ⟨δ * y, hy, by field_simp⟩
    rw [he]
    exact hE.preimage (measurable_const.mul measurable_id)
  have hsub' : E' ⊆ locationRange (Z i / δ) a b := by
    rintro y ⟨z, hz, rfl⟩
    apply ((WeightMom.rescaledLocationWindow (Z i) a b δ (V i j) hδpos).1 _).2
    have he : δ * (z / δ) = z := by field_simp
    simpa [he] using hsub hz
  have hLpos : 0 < δ * (c / 2 * h i) :=
    mul_pos hδpos (mul_pos (div_pos hc (by norm_num)) (zero_lt_one.trans hp.1))
  rw [divided_testSup_integral _ _ (fun C hC => controlled_isOneBounded (ht δ hδ C hC))
    _ _ _ _ _ _ ha hab hr.2.1 hδpos hLpos _ hWin E hE hsub]
  exact hbound' (i, δ) rfl hδ E' V' (T (i, δ)) hE' hsub' hW' (ht δ hδ)

private theorem nullLocation {Z a : ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a a) :
    locationMeasure E = 0 := by
  have hm : (volume : Measure ℝ) E = 0 :=
    measure_mono_null hsub (by simp [locationRange])
  rw [locationMeasure, withDensity_apply _ hE, Measure.restrict_eq_zero.mpr hm, lintegral_zero_measure]

theorem shortWeightInMean : shortWeightInMeanStatement := by
  classical
  intro ι l t h P X R Z primes old ν μ useOld a b J V T hs ho hi ht A hA
  by_cases hab : a < b
  · obtain ⟨d, D, hD, htests⟩ := ht
    have hBoth kind := rescaledWeightEstimates l t h P X R Z primes old ν μ useOld a b J V
      (fun x => T x.1) hs ho hi hab d D hD
      (htests.mono fun i hi δ hδ => hi) kind A hA
    obtain ⟨K₁, hK₁, hprev⟩ := hBoth .previous
    obtain ⟨K₂, hK₂, hprod⟩ := hBoth .product
    obtain ⟨ha, _, _, c, e, B, hc, _, _, hreg⟩ := hi
    obtain ⟨_, _, hdata⟩ := hs.2
    refine ⟨K₂ + K₁, add_pos hK₂ hK₁, ?_⟩
    filter_upwards [hprev, hprod, hdata, hreg, htests, hs.1.2.1]
      with i hprev hprod hdata hreg ht hpos j hj hj' E hE hsub
    let o := oldLaw useOld old μ i
    let f : IntegerSequence := fun n => (previousWeight o n.toNat : ℂ) *
      ((currentWeight (primes i) (ν i) n.toNat : ℂ) - 1)
    let f₁ := centered .previous (primes i) (ν i) o
    let f₂ := centered .product (primes i) (ν i) o
    have hf : f = fun n => f₂ n + -f₁ n := by
      funext n
      simp only [f, f₁, f₂, centered, localWeight, Complex.ofReal_mul]
      ring
    let I : ℝ → ShortInterval := fun z => ⟨z, V i j z⟩
    let g (f : IntegerSequence) (q : ℕ) (z : ℝ) :=
      testSup (T i) ((I z).divide (q : ℝ)) f
    have hprob := hdata.2.2.1
    have hq (q : ℕ) (hq : q ∈ primes i) : (q : ℝ) ∈ Set.Icc (1 : ℝ) (2 * P i) :=
      ⟨hpos.2.le.trans (hprob.2 q hq).2.1, (hprob.2 q hq).2.2.1⟩
    have hqpos (q : ℕ) (hq' : q ∈ primes i) := zero_lt_one.trans_le (hq q hq').1
    obtain ⟨hlength, v, hv, hshape⟩ := hreg.2.2.2.2 j hj hj'
    have hwin : WindowLength (Z i) a b (c * (h i * P i ^ j))
        (e * (h i * P i ^ j)) (V i j) :=
      ⟨hlength, hshape.imp (fun h => ⟨v, hv.le, h⟩) (fun h => ⟨v, hv.le, h⟩)⟩
    have hL : 0 < c * (h i * P i ^ j) := by
      exact mul_pos hc (mul_pos (zero_lt_one.trans hpos.1) (pow_pos (zero_lt_one.trans hpos.2) _))
    have hfin := (location_measure_le a b (Z i) ha hreg.2.1 E hE hsub hab).trans_lt
      ENNReal.ofReal_lt_top
    have ht' : ∀ C ∈ T i, OneBoundedOnIntegers C := fun C hC => controlled_isOneBounded (ht C hC)
    have hInt (F : IntegerSequence) (q : ℕ) (hq' : q ∈ primes i) :
        IntegrableOn (g F q) E locationMeasure :=
      integrable_divided_testSup locationMeasure (T i) F ht' _ _ _ _ _ _ ha hab
        hreg.2.1 (hqpos q hq') hL _ hwin E hE hsub hfin
    change (∫ z in E, ∑ q ∈ primes i, ν i q * g f q z ∂locationMeasure) ≤ _
    rw [integral_finsetSum _ (fun q hq' => (hInt f q hq').const_mul _)]
    rw [← mul_one ((K₂ + K₁) * Real.exp (-(t i ^ A))), ← hprob.1.2, Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq' => by
      rw [integral_const_mul, mul_comm ((K₂ + K₁) * Real.exp (-(t i ^ A)))]
      apply mul_le_mul_of_nonneg_left _ (hprob.1.1 q hq')
      have hpt z (hz : z ∈ E) : g f q z ≤ g f₂ q z + g f₁ q z := by
        have hlength_pos : 0 < ((I z).divide (q : ℝ)).length :=
          div_pos (hL.trans_le (hlength z (hsub hz)).1) (hqpos q hq')
        dsimp only [g]
        rw [hf]
        exact (testSup_add_le (T i) _ f₂ (fun n => - f₁ n) ht' hlength_pos).trans_eq
          (by rw [testSup_neg])
      refine (setIntegral_mono_on (hInt f q hq') ((hInt f₂ q hq').add (hInt f₁ q hq'))
        hE hpt).trans ?_
      change (∫ z in E, g f₂ q z + g f₁ q z ∂locationMeasure) ≤ _
      rw [integral_add (hInt f₂ q hq') (hInt f₁ q hq'), add_mul]
      exact add_le_add (hprod q (hq q hq') j hj hj' E hE hsub)
        (hprev q (hq q hq') j hj hj' E hE hsub)
  · have heq : b = a := le_antisymm (le_of_not_gt hab) hi.2.1
    subst b
    refine ⟨1, one_pos, Eventually.of_forall fun i j hj hj' E hE hsub => ?_⟩
    rw [Measure.restrict_eq_zero.mpr (nullLocation hE hsub), integral_zero_measure]
    positivity

/-- Integrate the finite supremum by bounding its excess with a union of tail events. -/
private theorem finiteFamilyMeanBound {Ω J : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] [Fintype J]
    (m : Measure Ω) [IsProbabilityMeasure m] (U : J → Ω → ℝ)
    (L θ : ℝ) (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (hU : ∀ j x, 0 ≤ U j x ∧ U j x ≤ L) :
    (∫ x, sSup (insert 0 (Set.range (fun j => U j x))) ∂m) ≤
      θ + L * ∑ j, m.real {x | θ < U j x} := by
  classical
  let F : Ω → ℝ := fun x => sSup (insert 0 (Set.range (fun j => U j x)))
  let E : Set Ω := ⋃ j, {x | θ < U j x}
  have hb x : ∀ y ∈ insert 0 (Set.range (fun j => U j x)), y ≤ L := by
    rintro y (rfl | ⟨j, rfl⟩)
    · exact hL
    · exact (hU j x).2
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hbound x : F x ≤ θ + E.indicator (fun _ => L) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact (csSup_le (Set.insert_nonempty _ _) (hb x)).trans
        (le_add_of_nonneg_left hθ)
    · rw [Set.indicator_of_notMem hx, add_zero]
      apply csSup_le (Set.insert_nonempty _ _)
      rintro y (rfl | ⟨j, rfl⟩)
      · exact hθ
      · exact le_of_not_gt fun hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hmono := integral_mono (μ := m) (f := F)
    (g := fun x => θ + E.indicator (fun _ => L) x)
    Integrable.of_finite Integrable.of_finite hbound
  change (∫ x, F x ∂m) ≤ _
  refine hmono.trans ?_
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_indicator_const L hE, smul_eq_mul, mul_comm (m.real E)]
  apply add_le_add_right (mul_le_mul_of_nonneg_left _ hL)
  exact measureReal_iUnion_fintype_le (fun j => {x | θ < U j x})

private theorem independentDeviationTail {Ω I : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] [Fintype I]
    (m : Measure Ω) [IsProbabilityMeasure m] (Y : I → Ω → ℝ)
    (b : ℝ) (hb : 0 < b) (u : ℝ) (hu : 0 < u)
    (hI : 0 < Fintype.card I)
    (hY : ∀ i x, 0 ≤ Y i x ∧ Y i x ≤ b / Fintype.card I)
    (hInd : ProbabilityTheory.iIndepFun Y m) :
    m.real {x | u + ∑ i, (∫ x, Y i x ∂m) < ∑ i, Y i x} ≤
      2 * Real.exp (-(1 / 8 : ℝ) *
        min (u ^ 2 / (b ^ 2 / Fintype.card I)) (u / (b / Fintype.card I))) := by
  classical
  let W : I → Ω → ℝ := fun i x => Y i x - ∫ y, Y i y ∂m
  have hm (i : I) : Measurable (W i) := measurable_of_countable _
  have hInd' : ProbabilityTheory.iIndepFun W m :=
    hInd.comp (fun i x => x - ∫ y, Y i y ∂m) (fun i => measurable_id.sub_const _)
  have hC (i : I) : ∫ x, W i x ∂m = 0 := by
    simp [W, integral_sub Integrable.of_finite (integrable_const _)]
  have hcard : (0 : ℝ) < Fintype.card I := by exact_mod_cast hI
  have hB : 0 < b / Fintype.card I := div_pos hb hcard
  have hv : 0 < b ^ 2 / Fintype.card I := div_pos (sq_pos_of_pos hb) hcard
  have hW i x : ‖W i x‖ ≤ b / Fintype.card I := by
    have hmean₀ : 0 ≤ ∫ x, Y i x ∂m := integral_nonneg fun x => (hY i x).1
    have hmean₁ : (∫ x, Y i x ∂m) ≤ b / Fintype.card I := by
      simpa using integral_mono (μ := m) (f := Y i) (g := fun _ => b / Fintype.card I)
        Integrable.of_finite (integrable_const _) (fun x => (hY i x).2)
    rw [Real.norm_eq_abs, abs_le]
    dsimp [W]
    constructor <;> linarith only [hmean₀, hmean₁, (hY i x).1, (hY i x).2]
  have hBounds : BernSpec.Bounds m W (b / Fintype.card I) (b ^ 2 / Fintype.card I) := by
    refine ⟨fun i => Eventually.of_forall (hW i), ?_⟩
    calc
      _ ≤ ∑ i : I, (b / Fintype.card I) ^ 2 := by
        exact Finset.sum_le_sum fun i _ => by
          simpa using integral_mono (μ := m)
            (f := fun x => ‖W i x‖ ^ 2) (g := fun _ => (b / Fintype.card I) ^ 2)
            Integrable.of_finite (integrable_const _) (fun x => pow_le_pow_left₀ (norm_nonneg _) (hW i x) 2)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have htail := Bern.real m W hInd' hm hC _ _ u hB.le hv.le hu hBounds
  rw [BernSpec.tailBound, ite_eq_right (not_or.mpr ⟨hB.ne', hv.ne'⟩)] at htail
  refine (measureReal_mono (μ := m) (fun x hx => ?_)).trans htail
  change u < |∑ i, W i x|
  change u + ∑ i, (∫ y, Y i y ∂m) < ∑ i, Y i x at hx
  rw [show (∑ i, W i x) = (∑ i, Y i x) - ∑ i, (∫ y, Y i y ∂m) by simp [W, Finset.sum_sub_distrib]]
  exact (by linarith only [hx] : u < (∑ i, Y i x) - ∑ i, (∫ y, Y i y ∂m)).trans_le (le_abs_self _)

private theorem locationCRTUpper {ι : Type*} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (s : ι → Finset ℕ) (ν : ι → ℕ → ℝ) (a b B ε : ℝ) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hs : LocalScale l t h P X s ν)
    (hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i) :
    ∀ᶠ i in l, 0 < Z i → ∀ (H : (∀ p : (s i ∪ ∅ : Finset ℕ),
      ZMod (squaredPrimeModulus (s i ∪ ∅) p)) → ℝ),
      (∀ r, 0 ≤ H r ∧ H r ≤ 6) →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ locationRange (Z i) a b →
      (∫ z in E, H (residueAt _ ⌊z⌋) ∂locationMeasure) ≤
        (b - a) / a * (residueMean _ H + X i ^ (-1 + ε)) := by
  have hc := WeightMom.normalizedLocationCRT l t h P X R Z s (fun _ => ∅) ν ν hs
    (Or.inl (Eventually.of_forall fun _ => rfl)) a b B 1 ha hab hZ ε hε
  have hP : ∀ᶠ i in l, 6 ≤ P i := by
    filter_upwards [(log_P_tendsto hs.1).eventually_ge_atTop 6, hs.1.2.1] with i h hi
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hi.2)]
  filter_upwards [hc, hP] with i hc hi hZpos H hH E hE hsub
  let g : ℝ → ℝ := fun z => H (residueAt _ ⌊z⌋)
  have hg : Measurable g := (measurable_of_countable (fun n : ℤ => H (residueAt _ n))).comp Int.measurable_floor
  let E₀ := locationRange (Z i) a b
  let E₁ := Set.Ioc (a * Z i) (b * Z i)
  have hE₀ : MeasurableSet E₀ := measurableSet_Icc
  have hE₁ : MeasurableSet E₁ := measurableSet_Ioc
  have hfin : locationMeasure E₀ < ⊤ :=
    (location_measure_le a b (Z i) ha hZpos E₀ hE₀ (fun _ h => h) hab).trans_lt ENNReal.ofReal_lt_top
  have hint : IntegrableOn g E₀ locationMeasure := by
    letI : IsFiniteMeasure (locationMeasure.restrict E₀) := ⟨by simpa [hE₀] using hfin⟩
    apply Integrable.of_bound hg.aestronglyMeasurable 6
    exact Eventually.of_forall fun z => by simpa [g, Real.norm_eq_abs, abs_of_nonneg (hH (residueAt _ ⌊z⌋)).1] using (hH (residueAt _ ⌊z⌋)).2
  have hint' : IntegrableOn g E₁ := by
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict E₁) := ⟨by simp [E₁, Measure.restrict_apply]⟩
    apply Integrable.of_bound hg.aestronglyMeasurable 6
    exact Eventually.of_forall fun z => by simpa [g, Real.norm_eq_abs, abs_of_nonneg (hH (residueAt _ ⌊z⌋)).1] using (hH (residueAt _ ⌊z⌋)).2
  have hcompare : (∫ z in E, g z ∂locationMeasure) ≤
      (a * Z i)⁻¹ * ∫ z in E₁, g z := by
    refine (setIntegral_mono_set hint (Eventually.of_forall fun z => (hH _).1)
      (Eventually.of_forall hsub)).trans ?_
    have hm : locationMeasure {a * Z i} = 0 := by
      rw [locationMeasure, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr (measure_singleton _), lintegral_zero_measure]
    have heq : E₀ =ᵐ[locationMeasure] E₁ := by
      have hev : ∀ᵐ z ∂locationMeasure, z ∉ ({a * Z i} : Set ℝ) := compl_mem_ae_iff.mpr hm
      filter_upwards [hev] with z hz
      have hne : z ≠ a * Z i := by simpa using hz
      exact propext ⟨fun hz => ⟨lt_of_le_of_ne hz.1 (Ne.symm hne), hz.2⟩,
        fun hz => ⟨hz.1.le, hz.2⟩⟩
    rw [setIntegral_congr_set heq]
    exact (WeightMom.logarithmicUpperBound E₁ g a (Z i) 1 ha hZpos one_pos
      (fun _ hz => hz.1.le) hE₁ hg (fun _ _ => (hH _).1) hint').1
  have hcrt := hc 0 (fun _ => 0) (by simp [ShortInterval.integers])
    (Or.inl ⟨0, le_rfl, fun _ _ => rfl⟩) 6 (by norm_num)
    (by simpa using hi) (fun _ _ r => H r)
    (fun _ _ _ _ r => by simp [abs_of_nonneg (hH r).1, (hH r).2])
    (fun _ _ => measurable_const)
  have hlength : 0 < (b - a) * Z i := mul_pos (sub_pos.mpr hab) hZpos
  have hrange : volume.real E₁ = (b - a) * Z i := by
    change (volume (Set.Ioc (a * Z i) (b * Z i))).toReal = _
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal]
    · ring
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hab.le hZpos.le)
  have hmain : (∫ z in E₁, g z) ≤
      ((b - a) * Z i) * (residueMean _ H + X i ^ (-1 + ε)) := by
    have hdiff := (le_abs_self _).trans ((div_le_iff₀ hlength).mp hcrt)
    change (∫ z in E₁, g z) - (∫ _ in E₁, residueMean _ H) ≤ _ at hdiff
    rw [setIntegral_const, smul_eq_mul, hrange] at hdiff
    linarith only [hdiff, mul_add ((b - a) * Z i) (residueMean _ H) (X i ^ (-1 + ε))]
  refine hcompare.trans ((mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq ?_)
  field_simp

private theorem intervalMean_coordinate (I : ShortInterval) (C : IntegerSequence) :
    I.average C = RestrictionVarianceSpec.intervalMean I.integers.card I.length
      (fun i => C (⌊I.v⌋ + (i : ℤ))) := by
  simp only [ShortInterval.average, Complex.ofReal_one, one_mul, RestrictionVarianceSpec.intervalMean]
  congr 1
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => ⌊I.v⌋ + (i : ℤ))
  · intro i hi
    exact (Quant.residue_coordinate I _).2 ⟨i, hi, rfl⟩
  · intro i _ j _ h
    exact_mod_cast (add_left_cancel h)
  · intro n hn
    obtain ⟨i, hi, hn'⟩ := (Quant.residue_coordinate I n).1 hn
    exact ⟨i, hi, hn'.symm⟩
  · simp

private theorem restrictedMean_coordinate (I : ShortInterval) (C : IntegerSequence)
    (p : ℕ) (hp : 0 < p) :
    (I.divide (p : ℝ)).average (fun n => C ((p : ℤ) * n)) =
      RestrictionVarianceSpec.restrictedMean p I.integers.card I.length
        (fun i => C (⌊I.v⌋ + (i : ℤ))) ((-⌊I.v⌋ : ℤ) : ZMod p) := by
  classical
  have hpℤ : (0 : ℤ) < p := by exact_mod_cast hp
  have hpℝ : (0 : ℝ) < p := by exact_mod_cast hp
  let L := (initialSegment I.integers.card).filter
    (fun (i : ℕ) => (i : ZMod p) = ((-⌊I.v⌋ : ℤ) : ZMod p))
  have hsum :
      (∑ i ∈ L, C (⌊I.v⌋ + (i : ℤ))) =
        ∑ n ∈ (I.divide ↑p).integers, C ((p : ℤ) * n) := by
    apply Finset.sum_bij' (fun (i : ℕ) _ => (⌊I.v⌋ + (i : ℤ)) / (p : ℤ))
      (fun (n : ℤ) _ => ((p : ℤ) * n - ⌊I.v⌋).toNat)
    · intro i hi
      obtain ⟨hseg, hres⟩ := Finset.mem_filter.1 hi
      have hdiv : (p : ℤ) ∣ ⌊I.v⌋ + (i : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hres, Int.cast_neg, add_neg_cancel]
      rw [mem_integers, mem_divide I _ _ hpℝ, ← Int.cast_natCast (R := ℝ) p, ← Int.cast_mul,
        Int.ediv_mul_cancel hdiv, ← mem_integers]
      exact (Quant.residue_coordinate I _).2 ⟨i, hseg, rfl⟩
    · intro n hn
      have hmem : (p : ℤ) * n ∈ I.integers := by
        rw [mem_integers] at hn ⊢
        have h := (mem_divide I _ _ hpℝ).1 hn
        simpa [mul_comm] using h
      obtain ⟨i, hi, heq⟩ := (Quant.residue_coordinate I _).1 hmem
      have hcoord : ((p : ℤ) * n - ⌊I.v⌋).toNat = i := by rw [heq]; simp
      rw [hcoord]
      apply Finset.mem_filter.mpr
      refine ⟨hi, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ZMod p)) heq
      push_cast at h
      have hz : (p : ZMod p) = 0 := ZMod.natCast_self p
      rw [hz, zero_mul] at h
      rw [Int.cast_neg, eq_neg_iff_add_eq_zero, add_comm, ← h]
    · intro i hi
      have hres := (Finset.mem_filter.1 hi).2
      have hdiv : (p : ℤ) ∣ ⌊I.v⌋ + (i : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hres, Int.cast_neg, add_neg_cancel]
      rw [Int.mul_ediv_cancel' hdiv, add_sub_cancel_left]
      simp
    · intro n hn
      have hmem : (p : ℤ) * n ∈ I.integers := by
        rw [mem_integers] at hn ⊢
        simpa [mul_comm] using (mem_divide I _ _ hpℝ).1 hn
      obtain ⟨i, hi, heq⟩ := (Quant.residue_coordinate I _).1 hmem
      rw [heq, add_sub_cancel_left, Int.toNat_natCast, ← heq, Int.mul_ediv_cancel_left _ hpℤ.ne']
    · intro i hi
      congr 1
      have hres := (Finset.mem_filter.1 hi).2
      have hdiv : (p : ℤ) ∣ ⌊I.v⌋ + (i : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hres, Int.cast_neg, add_neg_cancel]
      exact (Int.mul_ediv_cancel' hdiv).symm
  simp only [ShortInterval.average, Complex.ofReal_one, one_mul,
    RestrictionVarianceSpec.restrictedMean, ← Finset.sum_filter]
  change (∑ n ∈ (I.divide (p : ℝ)).integers, C ((p : ℤ) * n)) /
    ((I.length / (p : ℝ) : ℝ) : ℂ) = ((p : ℂ) / (I.length : ℂ)) * (∑ i ∈ L, C (⌊I.v⌋ + (i : ℤ)))
  rw [hsum]
  push_cast
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm]

private theorem controlledDilation (d : ℕ) (t D : ℝ) (C : IntegerSequence)
    (p : ℤ) (hC : ControlledSpec.IsTestAt.{0,0} d t D C) :
    ControlledSpec.IsTestAt.{0,0} d t D (fun n => C (p * n)) := by
  obtain ⟨N, k, hk, M, r, basis, F, hr, hheight, hL, hLip, hF, a, rfl⟩ := hC
  obtain ⟨lie, hlie⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  let a' : M.AdaptedPolynomial :=
    ⟨fun i => (p : ℝ) ^ (i : ℕ) • a.coefficient i, fun i => by
      rw [← (hlie i).1]
      apply (lie.layer i).smul_mem
      change a.coefficient i ∈ (lie.layer i : Set N.Algebra)
      rw [(hlie i).1]
      exact a.mem_layer i⟩
  refine ⟨N, k, hk, M, r, basis, F, hr, hheight, hL, hLip, hF, a', ?_⟩
  funext n
  simp only [ControlledSpec.orbit, FilteredLieGroup.AdaptedPolynomial.eval, Int.cast_mul,
    mul_pow, a', mul_smul, mul_comm (p : ℝ)]

open ProbabilityTheory

private theorem uniformAverage {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ x, f x ∂uniformOn (Set.univ : Set α)) = (∑ x, f x) / Fintype.card α := by
  classical
  rw [integral_fintype Integrable.of_finite]
  have hc : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [measureReal_def, uniformOn_univ, ENNReal.toReal_div, smul_eq_mul, ← Finset.mul_sum,
    div_eq_inv_mul]

private theorem productResidueMean {I : Type*} [Fintype I] (d : I → ℕ)
    [∀ i, NeZero (d i)] [∀ i, MeasurableSpace (ZMod (d i))]
    [∀ i, MeasurableSingletonClass (ZMod (d i))] (f : (∀ i, ZMod (d i)) → ℝ) :
    (∫ x, f x ∂(Measure.pi fun i => uniformOn (Set.univ : Set (ZMod (d i))))) =
      residueMean d f := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, uniformOn_univ,
    Measure.count_singleton, ZMod.card, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    smul_eq_mul, residueMean]
  rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Finset.mul_sum, one_div, div_eq_inv_mul]

/-- A surjective homomorphism between finite additive groups has equally sized fibers. -/
private theorem uniformAverage_surjective {α β : Type*} [AddGroup α] [AddGroup β]
    [Fintype α] [Fintype β] (φ : α →+ β) (hφ : Function.Surjective φ) (f : β → ℝ) :
    (∑ x, f (φ x)) / Fintype.card α = (∑ y, f y) / Fintype.card β := by
  classical
  let S (y : β) := Finset.univ.filter fun x : α => φ x = y
  have hcard y : (S y).card = (S 0).card := by
    obtain ⟨a, ha⟩ := hφ y
    let e : α ≃ α :=
      ⟨fun x => x - a, fun x => x + a, fun x => sub_add_cancel x a,
        fun x => add_sub_cancel_right x a⟩
    apply Finset.card_equiv e
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change φ x = y ↔ φ (x - a) = 0
    rw [map_sub, ha, sub_eq_zero]
  have hsum (g : β → ℝ) : (∑ x, g (φ x)) = (S 0).card * ∑ y, g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := φ) (fun x _ => Finset.mem_univ (φ x)) (fun x => g (φ x)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change (∑ x ∈ S y, g (φ x)) = _
    calc
      _ = ∑ _x ∈ S y, g y := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by simp [hcard y, nsmul_eq_mul]
  have hc : (Fintype.card α : ℝ) = (S 0).card * Fintype.card β := by
    simpa [nsmul_eq_mul] using hsum (fun _ => 1)
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hsum, div_eq_div_iff hα hβ, hc]
  ring

private theorem residueMean_familyDeviation {I J : Type*} [Fintype I] [Fintype J]
    (d p : I → ℕ) [∀ i, NeZero (d i)] [∀ i, NeZero (p i)]
    (φ : ∀ i, ZMod (d i) →+ ZMod (p i))
    (hφ : ∀ i, Function.Surjective (φ i)) (ν : I → ℝ)
    (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ 2 / Fintype.card I) (hνsum : ∑ i, ν i = 1)
    (D : ∀ j : J, ∀ i, ZMod (p i) → ℝ) (hD : ∀ j i r, 0 ≤ D j i r ∧ D j i r ≤ 6)
    (η : ℝ) (hη : 0 < η)
    (hvar : ∀ j, ∑ i, ν i * finiteAverage Finset.univ (fun r => D j i r ^ 2) ≤ η ^ 2) :
    let U := fun (j : J) (x : ∀ i, ZMod (d i)) => ∑ i, ν i * D j i (φ i (x i))
    residueMean d (fun x => sSup (insert 0 (Set.range (fun j => U j x)))) ≤
      2 * η + 12 * (Fintype.card J : ℝ) *
        Real.exp (-(1 / 8 : ℝ) *
          min (η ^ 2 / (12 ^ 2 / Fintype.card I)) (η / (12 / Fintype.card I))) := by
  classical
  letI : ∀ i, MeasurableSpace (ZMod (d i)) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (ZMod (d i)) := fun _ => ⟨fun _ => trivial⟩
  let μ (i : I) : Measure (ZMod (d i)) := uniformOn Set.univ
  let m := Measure.pi μ
  let Ω := ∀ i, ZMod (d i)
  let Y (j : J) (i : I) (x : Ω) := ν i * D j i (φ i (x i))
  let U (j : J) (x : Ω) := ∑ i, Y j i x
  have hcard : 0 < Fintype.card I := by
    by_contra! h
    have he : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp h)
    letI := he
    simp at hνsum
  have hY j i x : 0 ≤ Y j i x ∧ Y j i x ≤ 12 / Fintype.card I := by
    refine ⟨mul_nonneg (hν i).1 (hD j i _).1, ?_⟩
    calc
      _ ≤ (2 / (Fintype.card I : ℝ)) * 6 :=
        mul_le_mul (hν i).2 (hD j i _).2 (hD j i _).1 (by positivity)
      _ = _ := by ring
  have hU j x : 0 ≤ U j x ∧ U j x ≤ 6 := by
    refine ⟨Finset.sum_nonneg fun i _ => (hY j i x).1, ?_⟩
    calc
      _ ≤ ∑ i, ν i * 6 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hD j i _).2 (hν i).1
      _ = 6 := by rw [← Finset.sum_mul, hνsum, one_mul]
  have hInd j : iIndepFun (Y j) m :=
    iIndepFun_pi fun i => (measurable_of_countable (fun r => ν i * D j i (φ i r))).aemeasurable
  have hmarg i (f : ZMod (p i) → ℝ) :
      (∫ x : Ω, f (φ i (x i)) ∂m) = finiteAverage Finset.univ f := by
    calc
      _ = ∫ r, f (φ i r) ∂μ i := by
        rw [← (measurePreserving_eval μ i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
          (measurable_of_countable (fun r => f (φ i r))).aestronglyMeasurable]
      _ = (∑ r, f (φ i r)) / Fintype.card (ZMod (d i)) := uniformAverage _
      _ = finiteAverage Finset.univ f := by
        rw [uniformAverage_surjective (φ i) (hφ i), finiteAverage, Finset.expect_eq_sum_div_card,
          Finset.card_univ]
  have hmean j : (∑ i, ∫ x : Ω, Y j i x ∂m) ≤ η := by
    have hle i : (∫ x : Ω, Y j i x ∂m) ≤
        ν i * (η / 2 + finiteAverage Finset.univ (fun r => D j i r ^ 2) / (2 * η)) := by
      have hpoint x : Y j i x ≤ ν i * (η / 2 + D j i (φ i (x i)) ^ 2 / (2 * η)) := by
        apply mul_le_mul_of_nonneg_left _ (hν i).1
        apply sub_le_iff_le_add'.mp
        apply (le_div_iff₀ (show 0 < 2 * η by positivity)).2
        nlinarith [sq_nonneg (D j i (φ i (x i)) - η)]
      refine (integral_mono Integrable.of_finite Integrable.of_finite hpoint).trans_eq ?_
      rw [integral_const_mul, integral_add (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul, integral_div, hmarg i (fun r => D j i r ^ 2)]
    calc
      _ ≤ ∑ i, ν i * (η / 2 + finiteAverage Finset.univ (fun r => D j i r ^ 2) / (2 * η)) :=
        Finset.sum_le_sum fun i _ => hle i
      _ = η / 2 + (∑ i, ν i * finiteAverage Finset.univ (fun r => D j i r ^ 2)) / (2 * η) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hνsum, one_mul]
        simp_rw [← mul_div_assoc, Finset.sum_div]
      _ ≤ η / 2 + η ^ 2 / (2 * η) :=
        add_le_add_right (div_le_div_of_nonneg_right (hvar j) (by positivity)) _
      _ = η := by field_simp; ring
  change residueMean d (fun x => sSup (insert 0 (Set.range (fun j => U j x)))) ≤ _
  rw [← productResidueMean]
  refine (finiteFamilyMeanBound m U 6 (2 * η) (by norm_num) (by positivity) hU).trans ?_
  apply add_le_add_right
  have hsum : (∑ j, m.real {x | 2 * η < U j x}) ≤
      (Fintype.card J : ℝ) * (2 * Real.exp (-(1 / 8 : ℝ) *
        min (η ^ 2 / (12 ^ 2 / Fintype.card I)) (η / (12 / Fintype.card I)))) := by
    calc
      _ ≤ ∑ _ : J, 2 * Real.exp (-(1 / 8 : ℝ) *
          min (η ^ 2 / (12 ^ 2 / Fintype.card I)) (η / (12 / Fintype.card I))) := by
        apply Finset.sum_le_sum
        intro j _
        have htail := independentDeviationTail m (Y j) 12 (by norm_num) η hη hcard (hY j) (hInd j)
        exact (measureReal_mono (fun x hx => lt_of_le_of_lt
          (show η + ∑ i, (∫ y : Ω, Y j i y ∂m) ≤ 2 * η by linarith [hmean j]) hx)).trans htail
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by ring)

open RestrictionVarianceSpec
open private window_card_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

private def residueDeviation (p N : ℕ) (C : ℕ → ℂ) (r : ZMod p) : ℝ :=
  ‖restrictedMean p N (N : ℝ) C r - intervalMean N (N : ℝ) C‖

private theorem residueDeviation_approx (p N : ℕ) [NeZero p] (hp : (p : ℝ) ≤ N)
    (hN : 1 ≤ (N : ℝ)) (C F : ℕ → ℂ) (r : ZMod p) (η : ℝ) (hη : 0 < η)
    (hCF : ∀ n ∈ initialSegment N, ‖C n - F n‖ ≤ η) :
    residueDeviation p N C r ≤ residueDeviation p N F r + 6 * η := by
  let E : ℕ → ℂ := fun n => (C n - F n) / (η : ℂ)
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hE (n : ℕ) (hn : n ∈ initialSegment N) : ‖E n‖ ≤ 1 := by
    rw [show ‖E n‖ = ‖C n - F n‖ / η by simp [E, norm_div, Real.norm_of_nonneg hη.le]]
    exact (div_le_iff₀ hη).2 (by simpa using hCF n hn)
  have he (n : ℕ) : C n = F n + (η : ℂ) * E n := by
    dsimp [E]
    field_simp
    ring
  have hid :
      restrictedMean p N (N : ℝ) C r - intervalMean N (N : ℝ) C =
        (restrictedMean p N (N : ℝ) F r - intervalMean N (N : ℝ) F) +
          (η : ℂ) * (restrictedMean p N (N : ℝ) E r - intervalMean N (N : ℝ) E) := by
    conv_lhs => rw [show C = (fun n => F n + (η : ℂ) * E n) from funext he]
    classical
    unfold restrictedMean intervalMean
    have hite (i : ℕ) :
        (if (i : ZMod p) = r then F i + (η : ℂ) * E i else 0) =
          (if (i : ZMod p) = r then F i else 0) +
            (η : ℂ) * (if (i : ZMod p) = r then E i else 0) := by split <;> simp_all
    simp_rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold residueDeviation
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, mul_comm 6 η]
  exact mul_le_mul_of_nonneg_left
    (RestrictionVariance.deviation_le_six p N (N : ℝ) E (by linarith) (by linarith) (by linarith) hE r) hη.le

private theorem coordinateDeviation (I : ShortInterval) (C : IntegerSequence)
    (p : ℕ) (hp : 0 < p) :
    ‖(I.divide (p : ℝ)).average (fun n => C ((p : ℤ) * n)) - I.average C‖ =
      (I.integers.card : ℝ) / I.length *
        residueDeviation p I.integers.card (fun n => C (⌊I.v⌋ + (n : ℤ)))
          ((-⌊I.v⌋ : ℤ) : ZMod p) ∨ I.length ≤ 0 ∨ I.integers.card = 0 := by
  by_cases hI : 0 < I.length
  · by_cases hN : I.integers.card = 0
    · exact Or.inr (Or.inr hN)
    · left
      rw [restrictedMean_coordinate I C p hp, intervalMean_coordinate I C]
      unfold residueDeviation restrictedMean intervalMean
      have hN' : (I.integers.card : ℂ) ≠ 0 := by exact_mod_cast hN
      have he :
          (↑p / (I.length : ℂ) *
              ∑ i ∈ initialSegment I.integers.card,
                (if (i : ZMod p) = ↑(-⌊I.v⌋) then C (⌊I.v⌋ + (i : ℤ)) else 0) -
            (∑ i ∈ initialSegment I.integers.card, C (⌊I.v⌋ + (i : ℤ))) / (I.length : ℂ)) =
          ((I.integers.card : ℂ) / (I.length : ℂ)) *
            (↑p / (I.integers.card : ℂ) *
              ∑ i ∈ initialSegment I.integers.card,
                (if (i : ZMod p) = ↑(-⌊I.v⌋) then C (⌊I.v⌋ + (i : ℤ)) else 0) -
              (∑ i ∈ initialSegment I.integers.card, C (⌊I.v⌋ + (i : ℤ))) / (I.integers.card : ℂ)) := by
        field_simp
      rw [he, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le]
      simp
  · exact Or.inr (Or.inl (le_of_not_gt hI))

private def primeSquareToPrime {P : ℝ} {s : Finset ℕ} {ν : ℕ → ℝ}
    (law : PrimeBandLaw P s ν) (p : s) :
    ZMod (squaredPrimeModulus s p) →+* ZMod p.val :=
  ZMod.castHom (by
    rw [squaredPrimeModulus, max_eq_right (law.2 p p.property).1.pos]
    exact dvd_pow_self _ (by decide)) _

private theorem primeSquareToPrime_surjective {P : ℝ} {s : Finset ℕ} {ν : ℕ → ℝ}
    (law : PrimeBandLaw P s ν) (p : s) : Function.Surjective (primeSquareToPrime law p) := by
  intro r
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
  exact ⟨k, map_intCast _ k⟩

private theorem finsetGridUpper (P : ℝ) (s : Finset ℕ) (ν : ℕ → ℝ)
    (law : PrimeBandLaw P s ν) (K q : ℕ) (lo η v : ℝ) (hη : 0 < η)
    (C : Fin q → IntegerSequence)
    (hC : ∀ k, OneBoundedOnIntegers (C k))
    (hP : 1 ≤ P) (hlo : 2 * P ≤ lo)
    (hvar : ∀ (N : ℕ), lo ≤ N → ∀ F : ℕ → ℂ, (∀ n ∈ initialSegment N, ‖F n‖ ≤ 1) →
      (∑ p ∈ s.attach, ν p.val * @restrictionVariance p.val
        ⟨(law.2 p p.property).1.ne_zero⟩ N N F) ≤ η ^ 2)
    (htail : 12 * ((K + 1 : ℕ) : ℝ) * q *
      Real.exp (-(1 / 8 : ℝ) *
        min (η ^ 2 / (12 ^ 2 / s.card)) (η / (12 / s.card))) ≤ v) :
    ∃ H : (∀ p : s, ZMod (squaredPrimeModulus s p)) → ℝ,
      (∀ r, 0 ≤ H r ∧ H r ≤ 6) ∧ residueMean _ H ≤ 2 * η + v ∧
      ∀ (N : ℕ), lo ≤ N → N ≤ K → ∀ (k : Fin q) r,
        (∑ p : s, ν p.val * residueDeviation p.val N
          (fun n => C k (n : ℤ)) (-primeSquareToPrime law p (r p))) ≤ H r := by
  classical
  let B := {a : Fin (K + 1) × Fin q // lo ≤ (a.1.val : ℝ)}
  let D (a : B) (p : s) (r : ZMod p.val) :=
    residueDeviation p.val a.val.1.val (fun n => C a.val.2 (n : ℤ)) r
  let U (a : B) (r : ∀ p : s, ZMod (squaredPrimeModulus s p)) :=
    ∑ p : s, ν p.val * D a p (-primeSquareToPrime law p (r p))
  let H (r : ∀ p : s, ZMod (squaredPrimeModulus s p)) :=
    sSup (insert 0 (Set.range (fun a : B => U a r)))
  letI (p : s) : NeZero p.val := ⟨(law.2 p p.property).1.ne_zero⟩
  have hD (a : B) (p : s) (r : ZMod p.val) : 0 ≤ D a p r ∧ D a p r ≤ 6 := by
    refine ⟨norm_nonneg _, RestrictionVariance.deviation_le_six _ _ _ _ ?_ ?_ ?_ ?_ r⟩
    · linarith [a.property]
    · linarith
    · exact (law.2 p p.property).2.2.1.trans (hlo.trans (by linarith [a.property]))
    · exact fun n _ => hC a.val.2 n
  have hb r : BddAbove (insert 0 (Set.range (fun a : B => U a r))) := by
    refine ⟨6, ?_⟩
    rintro x (rfl | ⟨a, rfl⟩)
    · norm_num
    · calc
        _ ≤ ∑ p : s, ν p.val * 6 := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hD a p _).2 (law.1.1 p p.property)
        _ = 6 := by rw [← Finset.sum_mul]; simp [Finset.sum_attach s ν, law.1.2]
  refine ⟨H, fun r => ⟨le_csSup (hb r) (Set.mem_insert _ _),
    csSup_le (Set.insert_nonempty _ _) ?_⟩, ?_, ?_⟩
  · rintro x (rfl | ⟨a, rfl⟩)
    · norm_num
    · calc
        _ ≤ ∑ p : s, ν p.val * 6 := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hD a p _).2 (law.1.1 p p.property)
        _ = 6 := by rw [← Finset.sum_mul]; simp [Finset.sum_attach s ν, law.1.2]
  · have h := residueMean_familyDeviation (squaredPrimeModulus s) (fun p : s => p.val)
      (fun p => -(primeSquareToPrime law p).toAddMonoidHom)
      (fun p r => by
        obtain ⟨x, hx⟩ := primeSquareToPrime_surjective law p (-r)
        exact ⟨x, by change -primeSquareToPrime law p x = r; rw [hx, neg_neg]⟩) (fun p => ν p.val)
      (fun p => ⟨law.1.1 p p.property, by simpa using (law.2 p p.property).2.2.2.2⟩)
      (by simpa [Finset.sum_attach s ν] using law.1.2)
      D hD η hη (fun a => hvar a.val.1.val a.property _ (fun n _ => hC a.val.2 n))
    refine h.trans (add_le_add_right ?_ _)
    have hc : (Fintype.card B : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * q := by
      have hh := Fintype.card_subtype_le (fun a : Fin (K + 1) × Fin q => lo ≤ (a.1.val : ℝ))
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hh
      exact_mod_cast hh
    refine le_trans ?_ htail
    simp only [Fintype.card_coe]
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 12))
      (Real.exp_nonneg _) using 1 <;> ring
  · intro N hlo' hNK k r
    let a : B := ⟨(⟨N, Nat.lt_succ_of_le hNK⟩, k), hlo'⟩
    exact le_csSup (hb r) (Set.mem_insert_of_mem _ ⟨a, rfl⟩)

private theorem gridTail_small (G a M k q : ℝ) (hG : 100 ≤ G) (ha : 0 ≤ a)
    (haG : Real.exp a ≤ G) (hM : G ^ 7 ≤ M) (hk : 0 < k) (hq : 0 ≤ q)
    (hlogk : Real.log k ≤ G) (hlogq : Real.log q ≤ G) :
    12 * k * q * Real.exp (-(1 / 8 : ℝ) *
      min ((Real.exp (-a)) ^ 2 / (12 ^ 2 / M)) (Real.exp (-a) / (12 / M))) ≤
      Real.exp (-a) := by
  by_cases hq0 : q = 0
  · simp [hq0, Real.exp_nonneg]
  have hMa : 0 < M := (pow_pos (by linarith : 0 < G) 7).trans_le hM
  have he : Real.exp (-a) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ha)
  have hepos := Real.exp_pos (-a)
  have heq :
      min ((Real.exp (-a)) ^ 2 / (12 ^ 2 / M)) (Real.exp (-a) / (12 / M)) =
        M * Real.exp (-a) ^ 2 / 144 := by
    rw [min_eq_left]
    · field_simp <;> norm_num
    · have hs := mul_le_of_le_one_right hepos.le he
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ Real.exp (-a) * (12 / M) := mul_le_mul_of_nonneg_right
          (by simpa [pow_two] using hs) (by positivity)
        _ ≤ _ := by gcongr <;> norm_num
  have hG0 : 0 < G := by linarith
  have hi : G⁻¹ ≤ Real.exp (-a) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) haG
  have hlarge : 4608 * G ≤ M * Real.exp (-a) ^ 2 := by
    calc
      _ ≤ G ^ 5 := by
        have hpow : (100 : ℝ) ^ 4 ≤ G ^ 4 := pow_le_pow_left₀ (by norm_num) hG 4
        rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (4608 : ℝ) ≤ 100 ^ 4).trans hpow) hG0.le
      _ = G ^ 7 * G⁻¹ ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul hM (pow_le_pow_left₀ (inv_nonneg.mpr hG0.le) hi 2)
        (by positivity) hMa.le
  have hal : a ≤ G := le_trans (by linarith [Real.add_one_le_exp a]) haG
  have hlog12 : Real.log 12 ≤ G := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
  rw [heq, ← Real.exp_log (by norm_num : (0 : ℝ) < 12), ← Real.exp_log hk,
    ← Real.exp_log (lt_of_le_of_ne hq (Ne.symm hq0)), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [hlarge, hal, hlog12, hlogk, hlogq]


open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
open private qBound_of_le qBound_const qBound_mul inverse_X_le_inverse_P from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

/-- A common majorant for all controlled tests and every qualifying integer length. -/
private theorem unweightedMajorant {ι : Type*} (l : Filter ι)
    (t h P X R Z : ι → ℝ) (s : ι → Finset ℕ) (ν : ι → ℕ → ℝ)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ)
    (hs : LocalScale l t h P X s ν) (hi : IntervalRegime l h P X Z a b J V)
    (hab : a < b) (d : ℕ) (D A : ℝ) (hD : 0 < D) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∃ g : ℝ → ℝ,
      (∀ z, 0 ≤ g z ∧ g z ≤ 24) ∧ Measurable g ∧
      (∀ E : Set ℝ, MeasurableSet E → E ⊆ locationRange (Z i) a b →
        (∫ z in E, g z ∂locationMeasure) ≤ K * Real.exp (-(t i ^ A))) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ z ∈ locationRange (Z i) a b,
      ∀ C : IntegerSequence, ControlledSpec.IsTestAt.{0,0} d (t i) D C →
        let I : ShortInterval := ⟨z, V i j z⟩
        (∑ p ∈ s i, ν i p * ‖(I.divide (p : ℝ)).average (fun n => C ((p : ℤ) * n)) -
          I.average C‖) ≤ g z := by
  classical
  obtain ⟨ha, _, _, c, e, B, hc, hce, hB, hreg⟩ := hi
  let η := fun i => Real.exp (-(t i ^ A))
  let N := fun i => ⌈P i ^ (J + 2)⌉₊ + 1
  let All := fun i => {C : IntegerSequence | ControlledSpec.IsTestAt.{0,0} d (t i) D C}
  have hNbig : ∀ᶠ i in l, ((N i + 1 : ℕ) : ℝ) ≤ P i ^ (J + 4) := by
    filter_upwards [(log_P_tendsto hs.1).eventually_ge_atTop 2, hs.1.2.1] with i hp hpos
    have hP2 : 2 ≤ P i := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hpos.2)]
    have hpow : 1 ≤ P i ^ (J + 2) := one_le_pow₀ hpos.2.le
    have hceil := Nat.ceil_lt_add_one (pow_nonneg (zero_lt_one.trans hpos.2).le (J + 2))
    have hpw : 4 ≤ P i ^ 2 := by nlinarith
    dsimp [N]
    push_cast
    conv_rhs => rw [show J + 4 = J + 2 + 2 by omega, pow_add]
    nlinarith only [hceil, hpow, mul_le_mul_of_nonneg_left hpw (show 0 ≤ P i ^ (J + 2) by positivity)]
  have hη : QBound l t (fun i => (η i)⁻¹) := by
    refine ⟨A, hA, Eventually.of_forall fun i => ?_⟩
    simp [η, ← Real.exp_neg, abs_of_pos (Real.exp_pos _)]
  obtain ⟨E₁, hE₁, hnet⟩ := Net.controlled_net l t h P η N (fun _ => 0) d All hs.1
    ⟨J + 4, hNbig.mono fun i hi => (by push_cast; linarith : (N i : ℝ) ≤ (N i + 1 : ℕ)).trans hi⟩
    (hs.1.1.eventually_ge_atTop 1 |>.mono fun i hi => by
      exact ⟨Real.exp_pos _, by simpa [η] using Real.exp_le_exp.mpr (neg_nonpos.mpr
        (Real.rpow_nonneg (zero_le_one.trans hi) A))⟩)
    hη ⟨D, hD, Eventually.of_forall fun _ _ hc => hc⟩
  have hQlog : QBound l t (fun i => Real.log ((N i + 1 : ℕ) : ℝ)) := by
    refine qBound_of_le (qBound_mul hs.1.1 (qBound_const hs.1.1 ((J + 4 : ℕ) : ℝ))
      (Quant.log_powers_qBound l t h P hs.1 1)) ?_
    filter_upwards [hNbig, hs.1.2.1] with i hNi hi
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N i + 1 : ℕ)) hNi
    rw [Real.log_pow] at hlog
    have hpos : (1 : ℝ) ≤ ((N i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (N i)
    have hlog' : 0 ≤ Real.log ((N i + 1 : ℕ) : ℝ) := Real.log_nonneg hpos
    simpa only [Real.rpow_one, abs_of_nonneg hlog', abs_of_nonneg (Real.log_pos hi.2).le,
      abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((J + 4 : ℕ) : ℝ)), abs_mul] using hlog
  obtain ⟨E₂, hE₂, hQlog⟩ := hQlog
  obtain ⟨C₀, hC₀, hdata⟩ := hs.2
  obtain ⟨K₀, hK₀, hvar⟩ := RestrictionVariance.averageVariance
  let F := max 1 (max A (max C₀ (max E₁ E₂)))
  let G := fun i => Real.exp (t i ^ F)
  have hF : 1 ≤ F := le_max_left _ _
  have hAF : A ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hCF : C₀ ≤ F := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE₁F : E₁ ≤ F := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hE₂F : E₂ ≤ F := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hG : ∀ᶠ i in l, max 100 (max (8 / c) (K₀ * (1 + (c / 2)⁻¹))) ≤ G i := by
    filter_upwards [(Real.tendsto_exp_atTop.comp hs.1.1).eventually_ge_atTop
      (max 100 (max (8 / c) (K₀ * (1 + (c / 2)⁻¹)))), hs.1.1.eventually_ge_atTop 1] with i hi ht
    refine hi.trans (Real.exp_le_exp.mpr ?_)
    simpa using Real.rpow_le_rpow_of_exponent_le ht hF
  have hhG : ∀ᶠ i in l, G i ^ 8 ≤ h i := by
    filter_upwards [log_h_ge_rpow hs.1 (F + 1), hs.1.1.eventually_ge_atTop 8, hs.1.2.1]
      with i hh ht hp
    dsimp [G]
    rw [← Real.exp_nat_mul, ← Real.exp_log (zero_lt_one.trans hp.1), Real.exp_le_exp]
    rw [Real.rpow_add (by linarith : 0 < t i), Real.rpow_one] at hh
    exact (by nlinarith only [mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (by linarith : 0 ≤ t i) F)] :
      (8 : ℝ) * t i ^ F ≤ t i ^ F * t i).trans hh
  have hPh : ∀ᶠ i in l, h i ≤ P i := by
    have hh := Quant.short_length_subpower l t h P hs.1
    filter_upwards [hh.1, (tendsto_order.mp hh.2).2 1 one_pos] with i hp hm
    exact (Real.log_le_log_iff hp.1 (zero_lt_one.trans hp.2)).1
      (by simpa using ((div_lt_iff₀ (Real.log_pos hp.2)).mp hm).le)
  have hPbig : ∀ᶠ i in l, max 2 e ≤ P i := by
    filter_upwards [(log_P_tendsto hs.1).eventually_ge_atTop (max 2 e), hs.1.2.1] with i h hpos
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hpos.2)]
  have hcrt := locationCRTUpper l t h P X R Z s ν a b B (1 / 2) ha hab (by norm_num) hs
    (hreg.mono fun _ h => h.2.2.1)
  have hXe := inverse_X_le_inverse_P hs
  refine ⟨12 * ((b - a) / a) + 12 * ((b - a) / a), by positivity, ?_⟩
  filter_upwards [hnet, hQlog, hdata, hreg, hs.1.2.1, hs.1.1.eventually_ge_atTop 1,
    hG, hhG, hPh, hPbig, hcrt, hXe]
    with i hnet hlog hd hr hp ht hG hhG hPh hPb hcrt hXe
  obtain ⟨q, C, hC, hq⟩ := hnet
  let GG := G i
  let Q := Real.exp (t i ^ C₀)
  let lo := c / 2 * h i * P i
  let M : ℝ := (s i).card
  have hGG : 100 ≤ GG := (le_max_left _ _).trans hG
  have hGG0 : 0 < GG := by linarith
  have hP : 0 < P i := zero_lt_one.trans hp.2
  have hh : 0 < h i := zero_lt_one.trans hp.1
  have hQ : Q ≤ GG := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht hCF)
  have hA' : Real.exp (t i ^ A) ≤ GG := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht hAF)
  have hηi : GG⁻¹ ≤ η i := by
    dsimp [η]
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hA'
  have hM0 : 0 < M := (mul_pos hP (Real.exp_pos _)).trans_le hd.2.2.2
  have hQM : P i / M ≤ Q := by
    apply (div_le_iff₀ hM0).2
    have hx := mul_le_mul_of_nonneg_left hd.2.2.2 (Real.exp_nonneg (t i ^ C₀))
    simpa [Q, M, Real.exp_neg, mul_left_comm, mul_comm, mul_assoc,
      inv_mul_cancel₀ (Real.exp_pos (t i ^ C₀)).ne'] using hx
  have hM : GG ^ 7 ≤ M := by
    refine (le_of_mul_le_mul_right (a := GG) ?_ hGG0).trans (le_refl M)
    rw [← pow_succ]
    exact hhG.trans (hPh.trans ((div_le_iff₀ hM0).1 hQM |>.trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hQ hM0.le)))
  have hGpow : GG ≤ GG ^ (8 : ℕ) := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ GG by linarith) (show (1 : ℕ) ≤ 8 by decide))
  have hGh : GG ≤ h i := hGpow.trans hhG
  have hch : 4 ≤ c / 2 * h i := by
    have hd := (div_le_iff₀ hc).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hG) :
      8 / c ≤ GG)
    nlinarith only [hd, mul_le_mul_of_nonneg_left hGh hc.le]
  have hlo : 2 * P i ≤ lo := by
    exact mul_le_mul_of_nonneg_right (show 2 ≤ c / 2 * h i by linarith) hP.le
  have hratio : Q / h i ≤ GG⁻¹ ^ 7 := by
    calc
      _ ≤ GG / GG ^ 8 := div_le_div₀ (Real.exp_nonneg _) hQ (pow_pos hGG0 _) hhG
      _ = _ := by field_simp
  have hvariance (n : ℕ) (hn : lo ≤ n) (f : ℕ → ℂ)
      (hf : ∀ m ∈ initialSegment n, ‖f m‖ ≤ 1) :
      (∑ p ∈ (s i).attach, ν i p.val * @restrictionVariance p.val
        ⟨(hd.2.2.1.2 p p.property).1.ne_zero⟩ n n f) ≤ η i ^ 2 := by
    refine (hvar (P i) (s i) (ν i) hp.2.le hd.2.2.1 n n f (by linarith [hlo]) (by linarith) hf).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left
      (RestrictionVariance.variance_scale_comparison hP hM0 hh (div_pos hc (by norm_num)) hn hQM) hK₀.le).trans ?_
    have hGGi : 0 ≤ GG⁻¹ := inv_nonneg.mpr hGG0.le
    calc
      _ ≤ K₀ * (GG⁻¹ ^ 7 + (c / 2)⁻¹ * GG⁻¹ ^ 7) := by
        apply mul_le_mul_of_nonneg_left _ hK₀.le
        refine add_le_add ((div_le_div_of_nonneg_left (Real.exp_nonneg _) hh hPh).trans hratio) ?_
        rw [show Q / (c / 2 * h i) = (c / 2)⁻¹ * (Q / h i) by ring]
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (K₀ * (1 + (c / 2)⁻¹)) * GG⁻¹ ^ 7 := by ring
      _ ≤ GG * GG⁻¹ ^ 7 :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((le_max_right _ _).trans hG)) (by positivity)
      _ = GG⁻¹ ^ 6 := by field_simp
      _ ≤ GG⁻¹ ^ 2 := pow_le_pow_of_le_one hGGi (inv_le_one_of_one_le₀ (by linarith)) (by decide)
      _ ≤ _ := pow_le_pow_left₀ hGGi hηi 2
  have htail := gridTail_small GG (t i ^ A) M ((N i + 1 : ℕ) : ℝ) q hGG
    (Real.rpow_nonneg (zero_le_one.trans ht) _) hA' hM (by positivity) (Nat.cast_nonneg _)
    ((le_abs_self _).trans hlog |>.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le ht hE₂F)))
    (hq.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht hE₁F)))
  obtain ⟨H, hH, hHmean, hHsample⟩ := finsetGridUpper (P i) (s i) (ν i) hd.2.2.1
    (N i) q lo (η i) (η i) (Real.exp_pos _) C
    (fun k => controlled_isOneBounded (hC.1 k)) hp.2.le hlo hvariance htail
  generalize hS : s i ∪ (∅ : Finset ℕ) = S at hcrt
  have hS' : S = s i := hS.symm.trans (Finset.union_empty _)
  rw [hS'] at hcrt
  have hXe' : X i ^ (-1 + 1 / 2 : ℝ) ≤ η i := by
    have hx : X i ^ (-1 + 1 / 2 : ℝ) ≤ P i ^ (-1 : ℝ) := by convert hXe using 1 <;> norm_num
    refine hx.trans ?_
    rw [Real.rpow_neg_one]
    exact (inv_anti₀ hGG0 (hGh.trans hPh)).trans hηi
  let g := fun z : ℝ => 2 * H (residueAt _ ⌊z⌋) + 12 * η i
  have hg : Measurable (fun z : ℝ => H (residueAt _ ⌊z⌋)) :=
    (measurable_of_countable (fun n : ℤ => H (residueAt _ n))).comp Int.measurable_floor
  have hηone : η i ≤ 1 := by
    simpa [η] using Real.exp_le_exp.mpr (neg_nonpos.mpr (Real.rpow_nonneg (zero_le_one.trans ht) A))
  refine ⟨g, fun z => ⟨by dsimp [g]; linarith [(hH (residueAt _ ⌊z⌋)).1, Real.exp_nonneg (-(t i ^ A))],
    by dsimp [g]; linarith [(hH (residueAt _ ⌊z⌋)).2]⟩,
    (measurable_const.mul hg).add_const _, ?_, ?_⟩
  · intro E hE hsub
    have hm := location_measure_le a b (Z i) ha hr.2.1 E hE hsub hab
    letI : IsFiniteMeasure (locationMeasure.restrict E) :=
      ⟨by simpa [hE] using hm.trans_lt ENNReal.ofReal_lt_top⟩
    have hInt : IntegrableOn (fun z : ℝ => H (residueAt _ ⌊z⌋)) E locationMeasure := by
      apply Integrable.of_bound hg.aestronglyMeasurable 6
      exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH _).1]
        exact (hH _).2
    have hreal : locationMeasure.real E ≤ (b - a) / a := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hh := hcrt hr.2.1 H hH E hE hsub
    change (∫ z in E, 2 * H (residueAt _ ⌊z⌋) + 12 * η i ∂locationMeasure) ≤ _
    rw [integral_add (hInt.const_mul _) (integrable_const _), integral_const_mul, setIntegral_const, smul_eq_mul]
    have hmain := mul_le_mul_of_nonneg_left (add_le_add hHmean hXe') (show 0 ≤ (b-a)/a by positivity)
    have hratio : 0 ≤ (b - a) / a := by positivity
    change _ ≤ (12 * ((b - a) / a) + 12 * ((b - a) / a)) * η i
    nlinarith only [hh.trans hmain,
      mul_le_mul_of_nonneg_right hreal (show 0 ≤ 12 * η i by dsimp [η]; positivity),
      mul_nonneg hratio (show 0 ≤ η i by dsimp [η]; positivity)]
  · intro j hj hj' z hz f hf
    let I : ShortInterval := ⟨z, V i j z⟩
    let n := I.integers.card
    have hlen := (hr.2.2.2.2 j hj hj').1 z hz
    have hlow : 2 * lo ≤ I.length := by
      have hpj : P i ≤ P i ^ j := by simpa using pow_le_pow_right₀ hp.2.le hj
      change 2 * lo ≤ V i j z
      exact (by dsimp [lo]; nlinarith only [mul_le_mul_of_nonneg_left hpj (mul_nonneg hc.le hh.le)] :
        2 * lo ≤ c * (h i * P i ^ j)).trans hlen.1
    have hlenpos : 0 < I.length := by linarith
    have hcard := window_card_bounds I hlenpos.le
    have hnlo : lo ≤ n := by linarith [hcard.1]
    have hnN : n ≤ N i := by
      have hdP : e ≤ P i := (le_max_right _ _).trans hPb
      have hhigh : I.length ≤ P i ^ (J + 2) := by
        refine hlen.2.trans ?_
        have hu := mul_le_mul hdP
          (mul_le_mul hPh (pow_le_pow_right₀ hp.2.le hj') (pow_nonneg hP.le _) hP.le)
          (by positivity) hP.le
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hu
      have hnN' : (n : ℝ) ≤ (N i : ℝ) := by
        dsimp [N]
        push_cast
        exact hcard.2.trans (add_le_add_left (hhigh.trans (Nat.le_ceil _)) 1)
      exact_mod_cast hnN'
    have hrt : (n : ℝ) / I.length ≤ 2 := (div_le_iff₀ hlenpos).2 (by linarith [hcard.2])
    let f' : IntegerSequence := ControlledSpec.translate ⌊z⌋ f
    obtain ⟨k, hk⟩ := hC.2 f' (Net.test_translate d _ _ _ f ⌊z⌋ hf)
    have hap (m : ℕ) (hm : m ∈ initialSegment n) :
        ‖f' (m : ℤ) - C k (m : ℤ)‖ ≤ η i := by
      rw [initialSegment, Finset.mem_Icc] at hm
      let u : Fin (N i) := ⟨m - 1, by omega⟩
      have he : ((u : ℕ) : ℤ) + 1 = (m : ℤ) := by
        dsimp [u]
        omega
      simpa [he] using hk u
    have hpoint (p : s i) :
        ‖(I.divide (p.val : ℝ)).average (fun n => f ((p.val : ℤ) * n)) - I.average f‖ ≤
        2 * (residueDeviation p.val n (fun m => C k (m : ℤ))
          (-primeSquareToPrime hd.2.2.1 p (residueAt _ ⌊z⌋ p)) + 6 * η i) := by
      letI : NeZero p.val := ⟨(hd.2.2.1.2 p p.property).1.ne_zero⟩
      have hppos := (hd.2.2.1.2 p p.property).1.pos
      have hnorm := (coordinateDeviation I f p.val hppos).resolve_right (by
        have hnpos : 0 < (n : ℝ) := by linarith
        exact not_or.mpr ⟨not_le.mpr hlenpos, by exact_mod_cast hnpos.ne'⟩)
      have hres :
          primeSquareToPrime hd.2.2.1 p (residueAt _ ⌊z⌋ p) = (⌊z⌋ : ZMod p.val) :=
        map_intCast _ _
      -- The translated residue is the negative of the integer location.
      have hdev := residueDeviation_approx p.val n
        ((hd.2.2.1.2 p p.property).2.2.1.trans (hlo.trans hnlo)) (by linarith)
        (fun m => f' (m : ℤ)) (fun m => C k (m : ℤ))
        ((-⌊z⌋ : ℤ) : ZMod p.val) (η i) (Real.exp_pos _) hap
      rw [hnorm, hres, ← Int.cast_neg]
      apply mul_le_mul hrt _ (norm_nonneg _) (by norm_num)
      simpa [I, n, f', ControlledSpec.translate, residueDeviation, add_comm] using hdev
    have hsum := Finset.sum_le_sum (s := (s i).attach) fun p _ =>
      mul_le_mul_of_nonneg_left (hpoint p) (hd.2.2.1.1.1 p p.property)
    have heq :
        (∑ p ∈ (s i).attach, ν i p.val *
          (2 * (residueDeviation p.val n (fun m => C k (m : ℤ))
            (-primeSquareToPrime hd.2.2.1 p (residueAt _ ⌊z⌋ p)) + 6 * η i))) =
          2 * (∑ p : s i, ν i p.val * residueDeviation p.val n (fun m => C k (m : ℤ))
            (-primeSquareToPrime hd.2.2.1 p (residueAt _ ⌊z⌋ p))) + 12 * η i := by
      rw [show (∑ p ∈ (s i).attach, ν i p.val *
          (2 * (residueDeviation p.val n (fun m => C k (m : ℤ))
            (-primeSquareToPrime hd.2.2.1 p (residueAt _ ⌊z⌋ p)) + 6 * η i))) =
          ∑ p ∈ (s i).attach, ((2 * (ν i p.val * residueDeviation p.val n (fun m => C k (m : ℤ))
            (-primeSquareToPrime hd.2.2.1 p (residueAt _ ⌊z⌋ p)))) + ν i p.val * (12 * η i)) by
        apply Finset.sum_congr rfl
        intro p _
        ring, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_attach (s i) (ν i), hd.2.2.1.1.2, one_mul]
      rfl
    rw [heq] at hsum
    change (∑ p ∈ s i, ν i p * ‖(I.divide (p : ℝ)).average (fun n => f ((p : ℤ) * n)) -
      I.average f‖) ≤ g z
    rw [← Finset.sum_attach (s i) (fun p => ν i p *
      ‖(I.divide (p : ℝ)).average (fun n => f ((p : ℤ) * n)) - I.average f‖)]
    exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (hHsample n hnlo hnN k (residueAt _ ⌊z⌋)) (by norm_num)) _)

private theorem one_test_le_testSup (T : Set IntegerSequence) (I : ShortInterval)
    (f C : IntegerSequence) (hT : ∀ B ∈ T, OneBoundedOnIntegers B)
    (hI : 0 < I.length) (hC : C ∈ T) :
    ‖I.average (fun n => f n * C n)‖ ≤ testSup T I f := by
  rw [testSup_eq T f I hT hI]
  simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hI.le]
  exact div_le_div_of_nonneg_right
    (le_csSup (numerator_bdd T f I.integers hT) (Set.mem_insert_of_mem _ ⟨C, hC, rfl⟩)) hI.le

private theorem testSup_nonnegative (T : Set IntegerSequence) (I : ShortInterval)
    (f : IntegerSequence) (hT : ∀ B ∈ T, OneBoundedOnIntegers B) (hI : 0 < I.length) :
    0 ≤ testSup T I f := by
  rw [testSup_eq T f I hT hI]
  exact div_nonneg (le_csSup (numerator_bdd T f I.integers hT) (Set.mem_insert _ _)) hI.le

private theorem average_weight_sub (I : ShortInterval) (W : ℤ → ℝ) (f : IntegerSequence) :
    I.average (fun n => (W n : ℂ) * f n) - I.average f =
      I.average (fun n => ((W n : ℂ) - 1) * f n) := by
  simp only [ShortInterval.average, Complex.ofReal_one, one_mul, sub_mul, Finset.sum_sub_distrib, sub_div]

private def restrictionValues (T : Set IntegerSequence) (S : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (I : ShortInterval) : Set ℝ :=
  insert 0 ((fun C : IntegerSequence =>
    ∑ p ∈ S, ν p *
      ‖(I.divide (p : ℝ)).average (fun n => (W n : ℂ) * C ((p : ℤ) * n)) -
        I.average (fun n => (W n : ℂ) * C n)‖) '' T)

/-- After factoring out the real length, the integrand depends on countably many finite samples. -/
private theorem aemeasurable_restrictionError (T : Set IntegerSequence) (S : Finset ℕ)
    (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ)))
    (V : ℝ → ℝ) (hV : Measurable V) (E : Set ℝ) (hE : MeasurableSet E)
    (hpos : ∀ z ∈ E, 0 < V z)
    (hb : ∀ z ∈ E, BddAbove (restrictionValues T S ν (fun n => previousWeight o n.toNat) ⟨z, V z⟩)) :
    AEMeasurable (fun z => restrictionError T ⟨z, V z⟩ S ν o) (locationMeasure.restrict E) := by
  classical
  let L := Finset ℤ × (S → Finset ℤ)
  let Lz : ℝ → L := fun z => ((ShortInterval.mk z (V z)).integers, fun p =>
    (ShortInterval.mk z (V z) |>.divide (p.val : ℝ)).integers)
  let W0 : ℤ → ℝ := fun n => previousWeight o n.toNat
  have hm (v U : ℝ → ℝ) (hv : Measurable v) (hU : Measurable U) :
      Measurable (fun z => (ShortInterval.mk (v z) (U z)).integers) :=
    (measurable_of_countable (fun p : ℤ × ℤ => Finset.Ioc p.1 p.2)).comp
      (hv.floor.prodMk (hv.add hU).floor)
  let f (L : Finset ℤ × (S → Finset ℤ)) (C : IntegerSequence) : ℝ :=
    ∑ p : S, ν p.val *
      ‖(p.val : ℂ) * (∑ n ∈ L.2 p, (W0 n : ℂ) * C ((p.val : ℤ) * n)) -
        ∑ n ∈ L.1, (W0 n : ℂ) * C n‖
  let F (L : Finset ℤ × (S → Finset ℤ)) := sSup (insert 0 (f L '' T))
  have hLm : Measurable Lz :=
    (hm id V measurable_id hV).prodMk (measurable_pi_iff.mpr fun p : S =>
      hm (fun z => z / (p.val : ℝ)) (fun z => V z / (p.val : ℝ))
        (measurable_id.div_const _) (hV.div_const _))
  have hmF : Measurable (fun z => F (Lz z) / V z) :=
    ((measurable_of_countable F).comp hLm).div hV
  apply hmF.aemeasurable.congr
  refine ae_restrict_of_forall_mem hE fun z hz => ?_
  have hz' := hpos z hz
  let e : ℝ ≃o ℝ := OrderIso.mulRight₀ (V z) hz'
  have hpoint (C : IntegerSequence) :
      f (Lz z) C = V z *
        (∑ p ∈ S, ν p *
          ‖((ShortInterval.mk z (V z)).divide (p : ℝ)).average (fun n => (W0 n : ℂ) * C ((p : ℤ) * n)) -
            (ShortInterval.mk z (V z)).average (fun n => (W0 n : ℂ) * C n)‖) := by
    rw [Finset.mul_sum, ← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro p _
    let x : ℂ := ∑ n ∈ (Lz z).2 p, (W0 n : ℂ) * C ((p.val : ℤ) * n)
    let y : ℂ := ∑ n ∈ (Lz z).1, (W0 n : ℂ) * C n
    simp only [f, ShortInterval.average, Complex.ofReal_one, one_mul]
    change ν p.val * ‖(p.val : ℂ) * x - y‖ =
      V z * (ν p.val * ‖x / ((V z / (p.val : ℝ) : ℝ) : ℂ) - y / (V z : ℂ)‖)
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_div_eq_mul_div, mul_comm x, ← sub_div,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hz'.le]
    field_simp
  have hset : e '' restrictionValues T S ν W0 ⟨z, V z⟩ = insert 0 (f (Lz z) '' T) := by
    rw [restrictionValues, Set.image_insert_eq, Set.image_image]
    have he (x : ℝ) : e x = V z * x := by simp [e, mul_comm]
    simp only [he, mul_zero]
    congr 1
    apply Set.image_congr
    intro C _
    exact (hpoint C).symm
  change F (Lz z) / V z = sSup (restrictionValues T S ν W0 ⟨z, V z⟩)
  rw [show F (Lz z) = sSup (e '' restrictionValues T S ν W0 ⟨z, V z⟩) by rw [hset]]
  have hn : (restrictionValues T S ν W0 ⟨z, V z⟩).Nonempty := Set.insert_nonempty _ _
  have hbd : BddAbove (restrictionValues T S ν W0 ⟨z, V z⟩) := hb z hz
  rw [← e.map_csSup' hn hbd]
  simp [e, hz'.ne']

theorem restrictionInMean : restrictionInMeanStatement := by
  classical
  intro ι l t h P X R Z primes old ν μ useOld a b J V T hs ho hi ht A hA
  by_cases hab : a < b
  · obtain ⟨d, D, hD, htests⟩ := ht
    obtain ⟨K₀, hK₀, hmain⟩ :=
      unweightedMajorant l t h P X R Z primes ν a b J V hs hi hab d D A hD hA
    let Td : ι × ℝ → Set IntegerSequence := fun x =>
      (fun C : IntegerSequence => fun n => C (⌊x.2⌋ * n)) '' T x.1
    obtain ⟨K₁, hK₁, hprev⟩ := rescaledWeightEstimates l t h P X R Z primes old ν μ useOld a b J V
      (fun x => T x.1) hs ho hi hab d D hD
      (htests.mono fun i hi δ hδ => hi) .previous A hA
    have hTd : ∀ᶠ i in l, ∀ δ ∈ Set.Icc 1 (2 * P i), ∀ C ∈ Td (i, δ),
        ControlledSpec.IsTestAt.{0,0} d (t i) D C := by
      filter_upwards [htests] with i ht δ hδ C hC
      obtain ⟨f, hf, rfl⟩ := hC
      exact controlledDilation d (t i) D f ⌊δ⌋ (ht f hf)
    obtain ⟨K₂, hK₂, hdil⟩ := rescaledWeightEstimates l t h P X R Z primes old ν μ useOld a b J V
      Td hs ho hi hab d D hD hTd .previous A hA
    obtain ⟨ha, _, _, c, e, B, hc, _, _, hreg⟩ := hi
    obtain ⟨_, _, hdata⟩ := hs.2
    refine ⟨K₀ + K₂ + K₁, by positivity, ?_⟩
    filter_upwards [hmain, hprev, hdil, hdata, hreg, htests, hTd, hs.1.2.1]
      with i hmain hprev hdil hdata hreg ht hTd hpos j hj hj' E hE hsub
    obtain ⟨g, hg, hmg, hgmean, hgunif⟩ := hmain
    let o := oldLaw useOld old μ i
    let W : ℤ → ℝ := fun n => previousWeight o n.toNat
    let f := centered .previous (primes i) (ν i) o
    let I : ℝ → ShortInterval := fun z => ⟨z, V i j z⟩
    let err : ℝ → ℝ := fun z => restrictionError (T i) (I z) (primes i) (ν i) o
    let F₁ : ℝ → ℝ := fun z => testSup (T i) (I z) f
    let F₂ (p : ℕ) : ℝ → ℝ := fun z => testSup (Td (i, (p : ℝ))) ((I z).divide (p : ℝ)) f
    let U : ℝ → ℝ := fun z => g z + (∑ p ∈ primes i, ν i p * F₂ p z) + F₁ z
    have hprob := hdata.2.2.1
    have hp (p : ℕ) (hp : p ∈ primes i) : (p : ℝ) ∈ Set.Icc (1 : ℝ) (2 * P i) :=
      ⟨hpos.2.le.trans (hprob.2 p hp).2.1, (hprob.2 p hp).2.2.1⟩
    have hone : (1 : ℝ) ∈ Set.Icc 1 (2 * P i) := ⟨le_rfl, by linarith [hpos.2]⟩
    have hppos p hp' := zero_lt_one.trans_le (hp p hp').1
    obtain ⟨hlength, v, hv, hshape⟩ := hreg.2.2.2.2 j hj hj'
    have hwin : WindowLength (Z i) a b (c * (h i * P i ^ j))
        (e * (h i * P i ^ j)) (V i j) :=
      ⟨hlength, hshape.imp (fun h => ⟨v, hv.le, h⟩) (fun h => ⟨v, hv.le, h⟩)⟩
    have hL : 0 < c * (h i * P i ^ j) :=
      mul_pos hc (mul_pos (zero_lt_one.trans hpos.1) (pow_pos (zero_lt_one.trans hpos.2) _))
    have hfin := (location_measure_le a b (Z i) ha hreg.2.1 E hE hsub hab).trans_lt
      ENNReal.ofReal_lt_top
    have ht' : ∀ C ∈ T i, OneBoundedOnIntegers C := fun C hC => controlled_isOneBounded (ht C hC)
    have hTd' (p : ℕ) (hp' : p ∈ primes i) : ∀ C ∈ Td (i, (p : ℝ)), OneBoundedOnIntegers C :=
      fun C hC => controlled_isOneBounded (hTd p (hp p hp') C hC)
    have hInt₁ : IntegrableOn F₁ E locationMeasure := by
      simpa [F₁, I, ShortInterval.divide] using
        integrable_divided_testSup locationMeasure (T i) f ht' _ _ _ 1 _ _ ha hab
          hreg.2.1 one_pos hL _ hwin E hE hsub hfin
    have hInt₂ (p : ℕ) (hp' : p ∈ primes i) : IntegrableOn (F₂ p) E locationMeasure :=
      integrable_divided_testSup locationMeasure (Td (i, p)) f (hTd' p hp') _ _ _ _ _ _
        ha hab hreg.2.1 (hppos p hp') hL _ hwin E hE hsub hfin
    have hIntg : IntegrableOn g E locationMeasure := by
      letI : IsFiniteMeasure (locationMeasure.restrict E) := ⟨by simpa [hE] using hfin⟩
      apply Integrable.of_bound hmg.aestronglyMeasurable 24
      exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg z).1] using (hg z).2
    have hIntSum : IntegrableOn (fun z => ∑ p ∈ primes i, ν i p * F₂ p z) E locationMeasure :=
      integrable_finsetSum _ (fun p hp' => (hInt₂ p hp').const_mul _)
    have hIntU : IntegrableOn U E locationMeasure := (hIntg.add hIntSum).add hInt₁
    have hbound z (hz : z ∈ E) :
        0 ≤ err z ∧ err z ≤ U z ∧ BddAbove (restrictionValues (T i) (primes i) (ν i) W (I z)) := by
      have hI : 0 < (I z).length := hL.trans_le (hlength z (hsub hz)).1
      have hF₁ : 0 ≤ F₁ z := testSup_nonnegative _ _ _ ht' hI
      have hF₂ (p : ℕ) (hp' : p ∈ primes i) : 0 ≤ F₂ p z :=
        testSup_nonnegative _ _ _ (hTd' p hp') (div_pos hI (hppos p hp'))
      have hU : 0 ≤ U z := add_nonneg (add_nonneg (hg z).1
        (Finset.sum_nonneg fun p hp' => mul_nonneg (hprob.1.1 p hp') (hF₂ p hp'))) hF₁
      have hfpoint C (hC : C ∈ T i) :
          (∑ p ∈ primes i, ν i p *
            ‖((I z).divide (p : ℝ)).average (fun n => (W n : ℂ) * C ((p : ℤ) * n)) -
              (I z).average (fun n => (W n : ℂ) * C n)‖) ≤ U z := by
        have htri (p : ℕ) (hp' : p ∈ primes i) :
            ‖((I z).divide (p : ℝ)).average (fun n => (W n : ℂ) * C ((p : ℤ) * n)) -
              (I z).average (fun n => (W n : ℂ) * C n)‖ ≤
            ‖((I z).divide (p : ℝ)).average (fun n => C ((p : ℤ) * n)) - (I z).average C‖ +
              F₂ p z + F₁ z := by
          let Ip := (I z).divide (p : ℝ)
          let Cp : IntegerSequence := fun n => C ((p : ℤ) * n)
          have hCp : Cp ∈ Td (i, (p : ℝ)) := by
            refine ⟨C, hC, ?_⟩
            simp [Cp]
          have h₂ := one_test_le_testSup _ Ip f Cp (hTd' p hp') (div_pos hI (hppos p hp')) hCp
          have h₁ := one_test_le_testSup _ (I z) f C ht' hI hC
          change ‖Ip.average (fun n => (W n : ℂ) * Cp n) -
            (I z).average (fun n => (W n : ℂ) * C n)‖ ≤ _
          let x := Ip.average (fun n => (W n : ℂ) * Cp n)
          let y := (I z).average (fun n => (W n : ℂ) * C n)
          let u := Ip.average Cp
          let v := (I z).average C
          change ‖x - y‖ ≤ ‖u - v‖ + F₂ p z + F₁ z
          rw [show x - y = ((u - v) + (x - u)) + -(y - v) by ring]
          have h₂' : ‖x - u‖ ≤ F₂ p z := by
            dsimp [x, u]
            rw [average_weight_sub]
            exact h₂
          have h₁' : ‖y - v‖ ≤ F₁ z := by
            dsimp [y, v]
            rw [average_weight_sub]
            exact h₁
          exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add_right h₂' _)) (by rw [norm_neg]; exact h₁'))
        calc
          _ ≤ ∑ p ∈ primes i, ν i p *
              (‖((I z).divide (p : ℝ)).average (fun n => C ((p : ℤ) * n)) - (I z).average C‖ +
                F₂ p z + F₁ z) := Finset.sum_le_sum fun p hp' =>
                  mul_le_mul_of_nonneg_left (htri p hp') (hprob.1.1 p hp')
          _ ≤ _ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul (f := ν i), hprob.1.2, one_mul]
            exact add_le_add_left (add_le_add_left (hgunif j hj hj' z (hsub hz) C (ht C hC)) _) _
      have hb : ∀ x ∈ insert 0 ((fun C : IntegerSequence =>
            ∑ p ∈ primes i, ν i p *
              ‖((I z).divide (p : ℝ)).average (fun n => (W n : ℂ) * C ((p : ℤ) * n)) -
                (I z).average (fun n => (W n : ℂ) * C n)‖) '' T i), x ≤ U z := by
        rintro x (rfl | ⟨C, hC, rfl⟩)
        · exact hU
        · exact hfpoint C hC
      exact ⟨le_csSup ⟨U z, hb⟩ (Set.mem_insert _ _), csSup_le (Set.insert_nonempty _ _) hb, ⟨U z, hb⟩⟩
    obtain ⟨V', hV', heq⟩ := measurable_length_extension hwin.2
    have hmeas := aemeasurable_restrictionError (T i) (primes i) (ν i) o V' hV' E hE
      (fun z hz => by rw [← heq z (hsub hz)]; exact hL.trans_le (hlength z (hsub hz)).1)
      (fun z hz => by rw [← heq z (hsub hz)]; exact (hbound z hz).2.2)
    have hmeas' : AEMeasurable err (locationMeasure.restrict E) :=
      hmeas.congr (ae_restrict_of_forall_mem hE fun z hz => by
        simp only [err, I, heq z (hsub hz)])
    have hIntErr : IntegrableOn err E locationMeasure :=
      hIntU.mono' hmeas'.aestronglyMeasurable (ae_restrict_of_forall_mem hE fun z hz => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hbound z hz).1] using (hbound z hz).2.1)
    change (∫ z in E, err z ∂locationMeasure) ≤ _
    refine (setIntegral_mono_on hIntErr hIntU hE (fun z hz => (hbound z hz).2.1)).trans ?_
    change (∫ z in E, (g + (fun y => ∑ p ∈ primes i, ν i p * F₂ p y)) z + F₁ z ∂locationMeasure) ≤ _
    rw [integral_add (hIntg.add hIntSum) hInt₁]
    change (∫ z in E, g z + ∑ p ∈ primes i, ν i p * F₂ p z ∂locationMeasure) +
      (∫ z in E, F₁ z ∂locationMeasure) ≤ _
    rw [integral_add hIntg hIntSum,
      integral_finsetSum _ (fun p hp' => (hInt₂ p hp').const_mul _)]
    have hsum : (∑ p ∈ primes i, ∫ z in E, ν i p * F₂ p z ∂locationMeasure) ≤
        K₂ * Real.exp (-(t i ^ A)) := by
      rw [← mul_one (K₂ * Real.exp (-(t i ^ A))), ← hprob.1.2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp'
      rw [integral_const_mul, mul_comm (K₂ * Real.exp (-(t i ^ A)))]
      exact mul_le_mul_of_nonneg_left (hdil p (hp p hp') j hj hj' E hE hsub) (hprob.1.1 p hp')
    have h₁ := hprev 1 hone j hj hj' E hE hsub
    have h₁' : (∫ z in E, F₁ z ∂locationMeasure) ≤ K₁ * Real.exp (-(t i ^ A)) := by
      simpa [F₁, I, ShortInterval.divide] using h₁
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add (hgmean E hE hsub) hsum) h₁'
  · have heq : b = a := le_antisymm (le_of_not_gt hab) hi.2.1
    subst b
    refine ⟨1, one_pos, Eventually.of_forall fun i j hj hj' E hE hsub => ?_⟩
    rw [Measure.restrict_eq_zero.mpr (nullLocation hE hsub), integral_zero_measure]
    positivity

end
end LocalUniformity.MeanRestriction
