import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CrossDetectionWeightRemoval
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Responses
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.CrossDetectionWeightRemoval

noncomputable section

open CrossDetectionWeightRemovalSpec QuantSpec WeightMomSpec PairingSpec LocalWeightsSpec
open ResponsesSpec
open private h_tendsto P_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

/-- Dilation of a controlled test preserves all three bounds on its model.
Only the adapted trajectory coefficients change. -/
private theorem test_dilate {k : ℕ} {t C : ℝ} {G : IntegerSequence}
    (hG : ControlledSpec.IsTestAt.{0,0} k t C G) (p : ℤ) :
    ControlledSpec.IsTestAt.{0,0} k t C (fun m => G (p * m)) := by
  obtain ⟨N, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, g, rfl⟩ := hG
  let g' : X.AdaptedPolynomial :=
    ⟨fun i => (p : ℝ) ^ (i : ℕ) • g.coefficient i, fun i => by
      obtain ⟨tail, _, htail⟩ := B.adapted_tail i
      change (p : ℝ) ^ (i : ℕ) • g.coefficient i ∈ X.lieLayer i
      rw [htail]
      have hm : g.coefficient i ∈ X.lieLayer i := g.mem_layer i
      rw [htail] at hm
      exact Submodule.smul_mem _ _ hm⟩
  refine ⟨N, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, g', ?_⟩
  funext n
  unfold ControlledSpec.orbit
  congr 2
  change N.exp (∑ i : Fin (j + 1), (n : ℝ) ^ (i : ℕ) • g'.coefficient i) =
    N.exp (∑ i : Fin (j + 1), ((p * n : ℤ) : ℝ) ^ (i : ℕ) • g.coefficient i)
  congr 1
  simp [g', smul_smul, mul_pow, mul_comm]

private theorem average_weight_sub (I : ShortInterval) (F : IntegerSequence)
    (W U : ℤ → ℝ) :
    I.average F W - I.average F U = I.average F (fun n => W n - U n) := by
  simp only [ShortInterval.average, ← sub_div, ← Finset.sum_sub_distrib, ← sub_mul,
    Complex.ofReal_sub]

theorem oneGrid_weight_sub
    (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (a : PairingSpec.GridArray) (G : IntegerSequence) (W U : ℤ → ℝ) :
    PairingSpec.oneGrid I primes ν W a G - PairingSpec.oneGrid I primes ν U a G =
      PairingSpec.oneGrid I primes ν (fun n => W n - U n) a G := by
  simp only [PairingSpec.oneGrid, weightedAverage, ← Finset.sum_sub_distrib, ← smul_sub,
    average_weight_sub]

private theorem controlled_family_collapse (product : NetSpec.productStatement)
    {k m : ℕ} {t C : ℝ} {tests : Set IntegerSequence}
    (hC : 0 ≤ C) (ht : (max 1 m : ℕ) ≤ t)
    (h : ControlledFamilyAt k m t C tests) :
    ∀ B ∈ tests, ControlledSpec.IsTestAt.{0,0} k t (C + 1) B := by
  have ht₁ : 1 ≤ t := (show (1 : ℝ) ≤ (max 1 m : ℕ) by exact_mod_cast (le_max_left 1 m)).trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  intro B hB
  rcases h B hB with hB | ⟨f, hf, heq⟩
  · exact Controlled.test_exponent_increase _ _ _ _ _ ht₁ (le_add_of_nonneg_right zero_le_one) hB
  · have he : 1 ≤ Real.exp (t ^ C) := Real.one_le_exp (Real.rpow_nonneg ht₀.le _)
    obtain ⟨N, j, hj, X, d, V, F, hd, hM, hL, hF⟩ :=
      product k m (t ^ C) (Real.exp (t ^ C)) (Real.exp (t ^ C)) f
        (Real.rpow_nonneg ht₀.le _) he he hf
    have hd' : (d : ℝ) ≤ t ^ (C + 1) := by
      rw [Real.rpow_add ht₀, Real.rpow_one, mul_comm]
      exact hd.trans (mul_le_mul_of_nonneg_right
        ((show (m : ℝ) ≤ (max 1 m : ℕ) by exact_mod_cast le_max_right 1 m).trans ht)
        (Real.rpow_nonneg ht₀.le _))
    have hM' : Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht₁ (le_add_of_nonneg_right zero_le_one))
    have hL' : ((max 1 m : ℕ) : ℝ) * Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) := by
      have hpos : (0 : ℝ) < (max 1 m : ℕ) := by positivity
      have hlog : Real.log ((max 1 m : ℕ) : ℝ) ≤ t - 1 :=
        (Real.log_le_sub_one_of_pos hpos).trans (sub_le_sub_right ht _)
      rw [← Real.exp_log hpos, ← Real.exp_add, Real.rpow_add ht₀, Real.rpow_one, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow ht₁ hC)) (sub_nonneg.mpr ht₁)]
    rw [funext heq]
    exact ⟨N, j, hj, X, d, V, F, hd', (fun x y z => by
      obtain ⟨q, hq, h⟩ := hM x y z
      exact ⟨q, hq, h.trans hM'⟩), hL.trans hL', hF⟩

open private testSup_eq numeratorSup numerator_bdd measurable_integerWindow
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

/-- Applying the location average under a filter on scaled copies of the
windows makes the upper bound uniform in the divisor. -/
private theorem rescaled_test_means.{w}
    {TestAt : ℕ → ℝ → ℝ → IntegerSequence → Prop}
    (controlled : LocalWeightsSpec.testFamilyStatement.{w} TestAt)
    {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (hs : LocalScale l t h P X primes ν)
    (ho : useOld = true → PreviousPrimeBand l t h R old μ)
    (a b c B U V₀ : ℝ) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hB : 0 ≤ B) (hV₀ : 0 ≤ V₀)
    (hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧
      Z i ≤ X i * Real.log (X i) ^ B)
    (k : ℕ) (D E : ℝ) (hD : 0 < D) (hE : 0 < E) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ δ : ℝ, 1 ≤ δ → δ ≤ P i ^ V₀ →
      ∀ (Eset : Set ℝ) (V : ℝ → ℝ) (T : Set IntegerSequence),
      MeasurableSet Eset → Eset ⊆ locationRange (Z i / δ) a b →
      WindowLength (Z i / δ) a b (c * h i) (P i ^ U) V →
      (∀ F ∈ T, TestAt k (t i) D F) →
      (∫ z in Eset, testSup T ⟨z, V z⟩
        (centered .previous (primes i) (ν i) (oldLaw useOld old μ i)) ∂locationMeasure) ≤
        K * Real.exp (-(t i ^ E)) := by
  let Y := ι × ℝ
  let π : Y → ι := Prod.fst
  let A : Set Y := {x | 1 ≤ x.2 ∧ x.2 ≤ P x.1 ^ V₀}
  let l' : Filter Y := Filter.comap π l ⊓ 𝓟 A
  have hp : Tendsto π l' l := Filter.map_le_iff_le_comap.mpr inf_le_left
  have hA : ∀ᶠ x in l', x ∈ A := (show l' ≤ 𝓟 A from inf_le_right) (by simp)
  have hZ' : ∀ᶠ x in l', X x.1 * Real.log (X x.1) ^ (-(B + V₀)) ≤ Z x.1 / x.2 ∧
      Z x.1 / x.2 ≤ X x.1 * Real.log (X x.1) ^ (B + V₀) := by
    filter_upwards [hp.eventually
      (WeightMom.rescaledLocationScale l t h P X Z primes ν B V₀ hB hV₀ hs hZ), hA] with x hx hAx
    exact hx _ hAx.1 hAx.2
  have hs' : LocalScale l' (t ∘ π) (h ∘ π) (P ∘ π) (X ∘ π) (primes ∘ π) (ν ∘ π) := by
    obtain ⟨⟨ht, hhp, hh, C, hC, hP⟩, C₀, hC₀, hb⟩ := hs
    exact ⟨⟨ht.comp hp, hp.eventually hhp, hh.comp hp, C, hC, hp.eventually hP⟩,
      C₀, hC₀, hp.eventually hb⟩
  have ho' (hu : useOld = true) :
      PreviousPrimeBand l' (t ∘ π) (h ∘ π) (R ∘ π) (old ∘ π) (μ ∘ π) := by
    obtain ⟨h₁, h₂, C, hC, h₃⟩ := ho hu
    exact ⟨hp.eventually h₁, h₂.comp hp, C, hC, hp.eventually h₃⟩
  obtain ⟨K, hK, hmean⟩ :=
    controlled l' (t ∘ π) (h ∘ π) (P ∘ π) (X ∘ π) (R ∘ π) (fun x => Z x.1 / x.2)
      (primes ∘ π) (old ∘ π) (ν ∘ π) (μ ∘ π) useOld hs' ho'
      .previous k D hD a b c (B + V₀) U ha hab hc (add_nonneg hB hV₀) hZ' E hE
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_comap.mp (eventually_inf_principal.mp hmean)] with i hi
  intro δ hδ hδ' Eset V T hme hsub hwin hT
  exact hi (i, δ) rfl ⟨hδ, hδ'⟩ Eset V T hme hsub hwin hT

/-- A measurable representative of the correlation supremum for a moving
window on which the length is positive. -/
private def measurableTestSup (T : Set IntegerSequence) (f : IntegerSequence)
    (V : ℝ → ℝ) (z : ℝ) : ℝ :=
  numeratorSup T f (ShortInterval.mk z (V z)).integers / V z

private theorem measurable_measurableTestSup (T : Set IntegerSequence) (f : IntegerSequence)
    (V : ℝ → ℝ) (hV : Measurable V) :
    Measurable (measurableTestSup T f V) :=
  ((measurable_of_countable (numeratorSup T f)).comp (measurable_integerWindow V hV)).div hV

private theorem measurableTestSup_eq (T : Set IntegerSequence) (f : IntegerSequence)
    (V : ℝ → ℝ) (ht : ∀ B ∈ T, OneBoundedOnIntegers B) (z : ℝ) (hV : 0 < V z) :
    measurableTestSup T f V z = testSup T ⟨z, V z⟩ f :=
  (testSup_eq T f _ ht hV).symm

open private window_card_bounds testSup_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

private theorem measurableTestSup_bound (T : Set IntegerSequence) (f : IntegerSequence)
    (V : ℝ → ℝ) (ht : ∀ B ∈ T, OneBoundedOnIntegers B) (z : ℝ) (hV : 1 ≤ V z)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M) :
    0 ≤ measurableTestSup T f V z ∧ measurableTestSup T f V z ≤ 2 * M := by
  have hpos := zero_lt_one.trans_le hV
  rw [measurableTestSup_eq T f V ht z hpos]
  apply testSup_le T f ⟨z, V z⟩ ht hpos (2 * M) (by positivity)
  intro B hB
  unfold ShortInterval.average
  simp only [Complex.ofReal_one, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpos.le]
  rw [div_le_iff₀ hpos]
  calc
    _ ≤ ∑ n ∈ (ShortInterval.mk z (V z)).integers, ‖f n * B n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ (ShortInterval.mk z (V z)).integers, M := by
      apply Finset.sum_le_sum
      intro n _
      exact ((norm_mul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _) (ht B hB n))).trans (hf n)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard := (window_card_bounds ⟨z, V z⟩ hpos.le).2
      change ((ShortInterval.mk z (V z)).integers.card : ℝ) ≤ V z + 1 at hcard
      calc
        _ ≤ (2 * V z) * M := mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) hM
        _ = _ := by ring

private theorem location_scale_change (a b Z δ : ℝ) (ha : 0 < a) (hZ : 0 < Z) (hδ : 0 < δ)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hgn : ∀ z ∈ locationRange Z a b, 0 ≤ g z)
    (hi : IntegrableOn g (locationRange Z a b)) :
    (∫ z in locationRange (Z / δ) a b, g (δ * z) ∂locationMeasure) =
      ∫ z in locationRange Z a b, g z ∂locationMeasure := by
  have he : (fun z : ℝ => z / δ) '' locationRange Z a b = locationRange (Z / δ) a b := by
    ext z
    have hm := (WeightMom.rescaledLocationWindow Z a b δ (fun _ => 1) hδ).1 z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hm.mpr (by convert hy using 1; field_simp)
    · intro hz
      exact ⟨δ * z, hm.mp hz, by field_simp⟩
  exact he ▸ (WeightMom.logarithmicUpperBound (locationRange Z a b) g a Z δ ha hZ hδ
    (fun _ hz => hz.1) measurableSet_Icc hg hgn hi).2

open private location_measure_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

private theorem weight_removal_set
    (s : Finset ℕ) (ν : ℕ → ℝ) (a b Z : ℝ) (ha : 0 < a) (hab : a < b) (hZ : 0 < Z)
    (V : ℝ → ℝ) (hV : Measurable V) (hν : IsProbabilityWeight s ν)
    (hp : ∀ p ∈ s, 0 < p) (hVmin : ∀ p ∈ s, ∀ z ∈ locationRange Z a b, 1 ≤ V z / p)
    (f : IntegerSequence) (T : Set IntegerSequence)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M) (hT : ∀ B ∈ T, OneBoundedOnIntegers B)
    (η m : ℝ) (hη : 0 < η) (_hm : 0 ≤ m)
    (hmean : ∀ p ∈ s, (∫ z in locationRange (Z / p) a b,
        testSup T ⟨z, V (p * z) / p⟩ f ∂locationMeasure) ≤ m) :
    ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange Z a b ∧
      locationMeasure bad ≤ ENNReal.ofReal (m / η) ∧
      ∀ z ∈ locationRange Z a b, z ∉ bad →
        (∑ p ∈ s, ν p * testSup T ((ShortInterval.mk z (V z)).divide p) f) ≤ η := by
  classical
  let E := locationRange Z a b
  have he : MeasurableSet E := measurableSet_Icc
  let L (p : ℕ) (z : ℝ) := V ((p : ℝ) * z) / p
  let g' (p : ℕ) (z : ℝ) := measurableTestSup T f (L p) (z / p)
  have hg' (p : ℕ) : Measurable (g' p) :=
    (measurable_measurableTestSup T f (L p)
      ((hV.comp (measurable_const.mul measurable_id)).div_const _)).comp
      (measurable_id.div_const _)
  have hL (p : ℕ) (hp' : p ∈ s) (z : ℝ) :
      L p (z / p) = V z / p := by
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp p hp'
    simp only [L, mul_div_cancel₀ _ hp₀.ne']
  have heq (p : ℕ) (hp' : p ∈ s) (z : ℝ) (hz : z ∈ E) :
      g' p z = testSup T ((ShortInterval.mk z (V z)).divide p) f := by
    have hpos : 0 < L p (z / p) := by
      rw [hL p hp' z]
      exact zero_lt_one.trans_le (hVmin p hp' z hz)
    calc
      _ = testSup T ⟨z / p, L p (z / p)⟩ f := measurableTestSup_eq T f (L p) hT _ hpos
      _ = _ := by rw [hL p hp' z]; rfl
  have hb (p : ℕ) (hp' : p ∈ s) (z : ℝ) (hz : z ∈ E) :
      0 ≤ g' p z ∧ g' p z ≤ 2 * M := by
    apply measurableTestSup_bound T f (L p) hT (z / p) _ M hM hf
    rw [hL p hp' z]
    exact hVmin p hp' z hz
  have hefinite : locationMeasure E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (location_measure_le a b Z ha hZ E he Set.Subset.rfl hab)
  have hevol : volume E ≠ ⊤ := by simp [E, locationRange]
  have hgi (p : ℕ) (hp' : p ∈ s) (μ : Measure ℝ) (hμ : μ E ≠ ⊤) :
      IntegrableOn (g' p) E μ := by
    apply IntegrableOn.of_bound hμ.lt_top (hg' p).aestronglyMeasurable (2 * M)
    exact ae_restrict_of_forall_mem he fun z hz =>
      (Real.norm_of_nonneg (hb p hp' z hz).1).trans_le (hb p hp' z hz).2
  have hgp (p : ℕ) (hp' : p ∈ s) : ∫ z in E, g' p z ∂locationMeasure ≤ m := by
    have hδ : (0 : ℝ) < p := by exact_mod_cast hp p hp'
    rw [← location_scale_change a b Z p ha hZ hδ (g' p) (hg' p)
      (fun z hz => (hb p hp' z hz).1) (hgi p hp' volume hevol)]
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun z hz => ?_)) (hmean p hp')
    obtain ⟨hend, hwin, _⟩ := WeightMom.rescaledLocationWindow Z a b p V hδ
    rw [heq p hp' _ ((hend z).mp hz), ← hwin]
  let F' (z : ℝ) := ∑ p ∈ s, ν p * g' p z
  have hF' : Measurable F' := Finset.measurable_sum _ (fun p _ => measurable_const.mul (hg' p))
  have hF'i : IntegrableOn F' E locationMeasure := integrable_finsetSum _ fun p hp' =>
    (hgi p hp' locationMeasure hefinite).const_mul _
  have hF'mean : ∫ z in E, F' z ∂locationMeasure ≤ m := by
    rw [show F' = fun z => ∑ p ∈ s, ν p * g' p z from rfl, integral_finsetSum]
    · simp_rw [integral_const_mul]
      calc
        _ ≤ ∑ p ∈ s, ν p * m := Finset.sum_le_sum fun p hp' =>
          mul_le_mul_of_nonneg_left (hgp p hp') (hν.1 p hp')
        _ = _ := by rw [← Finset.sum_mul, hν.2, one_mul]
    · exact fun p hp' => (hgi p hp' locationMeasure hefinite).const_mul _
  let bad := E ∩ {z | η ≤ F' z}
  have hb' : MeasurableSet bad := he.inter (measurableSet_le measurable_const hF')
  have hF'nonneg : 0 ≤ᵐ[locationMeasure.restrict E] F' :=
    ae_restrict_of_forall_mem he fun z hz =>
      Finset.sum_nonneg fun p hp' => mul_nonneg (hν.1 p hp') (hb p hp' z hz).1
  have hMarkov := mul_meas_ge_le_integral_of_nonneg hF'nonneg hF'i η
  have hrestrict : (locationMeasure.restrict E).real {z | η ≤ F' z} = locationMeasure.real bad := by
    rw [measureReal_restrict_apply (measurableSet_le measurable_const hF'), Set.inter_comm]
  rw [hrestrict] at hMarkov
  have hbadfin : locationMeasure bad ≠ ⊤ :=
    ne_top_of_le_ne_top hefinite (measure_mono Set.inter_subset_left)
  have hbadmean : locationMeasure.real bad ≤ m / η :=
    (le_div_iff₀ hη).mpr (by rw [mul_comm]; exact hMarkov.trans hF'mean)
  refine ⟨bad, hb', Set.inter_subset_left,
    (ofReal_measureReal hbadfin).symm.le.trans (ENNReal.ofReal_le_ofReal hbadmean), ?_⟩
  intro z hz hbad
  have hn : ¬η ≤ F' z := fun hl => hbad ⟨hz, hl⟩
  have hEq : F' z = ∑ p ∈ s, ν p *
      testSup T ((ShortInterval.mk z (V z)).divide p) f :=
    Finset.sum_congr rfl fun p hp' => congrArg (fun x => ν p * x) (heq p hp' z hz)
  rw [← hEq]
  exact (lt_of_not_ge hn).le



private theorem test_degree_mono {d e : ℕ} {t C : ℝ} {G : IntegerSequence}
    (h : d ≤ e) (hG : ControlledSpec.IsTestAt.{0,0} d t C G) :
    ControlledSpec.IsTestAt.{0,0} e t C G := by
  obtain ⟨N, k, hk, X, j, B, F, h₁, h₂, h₃, h₄⟩ := hG
  exact ⟨N, k, hk.trans h, X, j, B, F, h₁, h₂, h₃, h₄⟩

private theorem product_dilated_test {d e : ℕ} {t C D : ℝ} {f G : IntegerSequence}
    (ht : 1 ≤ t) (hC : C ≤ D) (hf : ControlledSpec.IsTestAt.{0,0} d t C f)
    (hG : ControlledSpec.IsTestAt.{0,0} e t D G) (p : ℤ) :
    LocalWeightsSpec.IsProductTestAt.{0,0} 2 (max d e) t D
      (fun n => f n * conjugate (G (p * n))) := by
  let factors : Fin 2 → IntegerSequence := ![f, fun n => conjugate (G (p * n))]
  refine ⟨1, factors, by simp, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact test_degree_mono (le_max_left _ _)
        (Controlled.test_exponent_increase _ _ _ _ _ ht hC hf)
    · exact test_degree_mono (le_max_right _ _)
        (Controlled.test_conjugate _ _ _ _ _ (test_dilate hG p))
  · intro n
    simp [factors, Fin.prod_univ_two]

private theorem product_oneBounded {d : ℕ} {t D : ℝ} {B : IntegerSequence}
    (h : IsProductTestAt.{0,0} 2 d t D B) : OneBoundedOnIntegers B := by
  obtain ⟨c, f, hc, hf, he⟩ := h
  intro n
  rw [he, norm_mul, Fin.prod_univ_two, norm_mul]
  have hf' (j : Fin 2) : ‖f j n‖ ≤ 1 :=
    Controlled.test_oneBounded _ _ _ _ _ (hf j) n
  exact (mul_le_of_le_one_left (by positivity) hc).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hf' 1)).trans (hf' 0))

private theorem centered_bounded (s : Finset ℕ) (ν : ℕ → ℝ)
    (prev : Option (Finset ℕ × (ℕ → ℝ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖centered .previous s ν prev n‖ ≤ M := by
  cases prev with
  | none =>
    refine ⟨0, le_rfl, fun n => ?_⟩
    simp [centered, localWeight, previousWeight]
  | some data =>
    obtain ⟨r, μ⟩ := data
    let M := ∑ p ∈ r, ∑ q ∈ r, |μ p * μ q| * ((p * q : ℕ) : ℝ)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    refine ⟨M + 1, by positivity, fun n => ?_⟩
    change ‖(previousWeight (some (r, μ)) n.toNat : ℂ) - 1‖ ≤ M + 1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, add_le_add_iff_right, Complex.norm_real, Real.norm_eq_abs,
      Quant.previous_weight_formula.2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    split_ifs
    · simp [abs_mul]
    · simp only [mul_zero, abs_zero]
      positivity

private theorem oneGrid_centered_bound
    (I : ShortInterval) (hI : 0 < I.length) (hIv : 0 ≤ I.v)
    (primes : Finset ℕ) (ν : ℕ → ℝ) (a : GridArray) (G : IntegerSequence)
    (prev : Option (Finset ℕ × (ℕ → ℝ))) (T : Set IntegerSequence)
    (hν : ∀ p ∈ primes, 0 ≤ ν p) (hp : ∀ p ∈ primes, 0 < p)
    (hT : ∀ B ∈ T, OneBoundedOnIntegers B)
    (hprod : ∀ p ∈ primes, ∃ B ∈ T, ∀ n ∈ (I.divide p).integers,
      a p n * conjugate (G ((p : ℤ) * n)) = B n) :
    ‖oneGrid I primes ν (previousGridWeight prev) a G -
      oneGrid I primes ν (fun _ => 1) a G‖ ≤
      ∑ p ∈ primes, ν p * testSup T (I.divide p) (centered .previous primes ν prev) := by
  rw [oneGrid_weight_sub, oneGrid, weightedAverage]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hps => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hν p hps)]
  apply mul_le_mul_of_nonneg_left _ (hν p hps)
  obtain ⟨B, hB, he⟩ := hprod p hps
  let J := I.divide p
  let w := centered .previous primes ν prev
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp p hps
  have hJ : 0 < J.length := div_pos hI hp'
  have hAgree : J.average (fun n => a p n * conjugate (G ((p : ℤ) * n)))
        (fun n => previousGridWeight prev n - 1) =
      J.average (fun n => w n * B n) := by
    unfold ShortInterval.average
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hnv := ((LocalUniformity.mem_integers J n).mp hn).1
    have hnR : (0 : ℝ) ≤ n := (div_nonneg hIv hp'.le).trans hnv.le
    have hn' : 0 ≤ n := by exact_mod_cast hnR
    have habs : n.natAbs = n.toNat := by
      exact_mod_cast (Int.natAbs_of_nonneg hn').trans (Int.toNat_of_nonneg hn').symm
    simp only []
    rw [he n hn]
    simp [w, centered, localWeight, previousGridWeight, habs]
  change ‖J.average _ _‖ ≤ testSup T J w
  rw [hAgree, testSup_eq T w J hT hJ]
  unfold ShortInterval.average
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hJ.le]
  simp only [Complex.ofReal_one, one_mul]
  apply div_le_div_of_nonneg_right _ hJ.le
  exact le_csSup (numerator_bdd T w J.integers hT) (Or.inr ⟨B, hB, rfl⟩)

private theorem divided_window {h P Z a b c d : ℝ} {J j p : ℕ} (V : ℝ → ℝ)
    (hc : 0 < c) (hh : 0 < h) (hhP : h ≤ P) (hP : 2 ≤ P) (hd : d ≤ P)
    (hj : 1 ≤ j) (hjJ : j ≤ J) (hp : 0 < p) (hpP : (p : ℝ) ≤ 2 * P)
    (hV : WindowLength Z a b (c * (h * P ^ j)) (d * (h * P ^ j)) V) :
    WindowLength (Z / p) a b (c / 2 * h) (P ^ ((J + 2 : ℕ) : ℝ))
      (fun z => V (p * z) / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hP' : 1 ≤ P := by linarith
  have hlow : (p : ℝ) * (c / 2 * h) ≤ c * (h * P ^ j) := by
    have hpow : P ≤ P ^ j := by simpa only [pow_one] using pow_le_pow_right₀ hP' hj
    have hpj : (p : ℝ) ≤ 2 * P ^ j := hpP.trans (by gcongr)
    calc
      _ ≤ (2 * P ^ j) * (c / 2 * h) := mul_le_mul_of_nonneg_right hpj (by positivity)
      _ = _ := by ring
  have hupp : d * (h * P ^ j) ≤ (p : ℝ) * P ^ ((J + 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ P * (P * P ^ J) :=
        mul_le_mul hd (mul_le_mul hhP (pow_le_pow_right₀ hP' hjJ) (by positivity)
          (by linarith)) (by positivity) (by linarith)
      _ = P ^ (J + 2) := by rw [pow_add]; ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp)
  exact LocalWeights.windowLength_divide _ _ _ _ _ _ _ hp'
    ⟨fun z hz => ⟨hlow.trans (hV.1 z hz).1, (hV.1 z hz).2.trans hupp⟩, hV.2⟩

/-- The same good locations work for every controlled row and detecting test. -/
theorem weight_removal.{w} : weightRemovalStatement.{w} := by
  classical
  intro ι l t h P X R Z primes old ν μ useOld hs ho a b J V hreg d e factors C D B E
    hC hD hB hE
  obtain ⟨ha, hab, _, c, c', L, hc, hcc', hL, hreg⟩ := hreg
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨1, one_pos, Eventually.of_forall fun i j _ _ => ?_⟩
    have heq : locationRange (Z i) a a = {a * Z i} := Set.Icc_self _
    have hnull : locationMeasure {a * Z i} = 0 := by
      rw [locationMeasure, withDensity_apply _ (measurableSet_singleton _)]
      simp
    refine ⟨locationRange (Z i) a a, measurableSet_Icc, Set.Subset.rfl, ?_, ?_⟩
    · rw [heq, hnull]; exact zero_le
    · exact fun z hz hbad => (hbad hz).elim
  let F := max B E + 1
  let C' := max (C + 1) D
  have hF : 0 < F := by dsimp [F]; linarith [le_max_left B E]
  have hC' : 0 < C' := hD.trans_le (le_max_right _ _)
  obtain ⟨K, hK, hmean⟩ := rescaled_test_means (LocalWeights.controlledProducts.{0,0,w} 2)
    l t h P X R Z primes old ν μ useOld hs ho a b (c / 2) L ((J + 2 : ℕ) : ℝ) 2
    ha hab (by positivity) hL (by norm_num) (hreg.mono fun _ hi => ⟨hi.2.2.1, hi.2.2.2.1⟩)
    (max d e) C' F hC' hF
  have hh := (h_tendsto hs.1).eventually_ge_atTop (2 / c)
  have hP := (P_tendsto hs.1).eventually_ge_atTop (max 2 c')
  have hhP := (Quant.comparison_length l t h P hs.1).eventually_le_const
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨_, _, hband⟩ := hs.2
  refine ⟨K, hK, ?_⟩
  filter_upwards [hmean, hreg, hband, hh, hP, hhP, hs.1.1.eventually_ge_atTop 2,
    hs.1.1.eventually_ge_atTop ((max 1 factors : ℕ) : ℝ)] with
    i hmean hreg hband hh hP hhP ht htf j hj hjJ
  obtain ⟨_, hZi, _, _, hlength⟩ := hreg
  obtain ⟨_, _, hband, _⟩ := hband
  obtain ⟨hlen, v, hv, hshape⟩ := hlength j hj hjJ
  have hP₂ : 2 ≤ P i := (le_max_left _ _).trans hP
  have hP₀ : 0 < P i := by linarith
  have hh₀ : 0 < h i := (div_pos (by norm_num) hc).trans_le hh
  have hhP' : h i ≤ P i := by rwa [div_le_iff₀ hP₀, one_mul] at hhP
  obtain ⟨U, hU, heq, hshape'⟩ :
      ∃ U : ℝ → ℝ, Measurable U ∧ (∀ z ∈ locationRange (Z i) a b, U z = V i j z) ∧
        ((∃ u : ℝ, 0 ≤ u ∧ ∀ z ∈ locationRange (Z i) a b, U z = u) ∨
         (∃ u : ℝ, 0 ≤ u ∧ ∀ z ∈ locationRange (Z i) a b, U z = u * z)) := by
    rcases hshape with hv' | hv'
    · exact ⟨fun _ => v, measurable_const, fun z hz => (hv' z hz).symm,
        Or.inl ⟨v, hv.le, fun _ _ => rfl⟩⟩
    · exact ⟨fun z => v * z, measurable_const.mul measurable_id, fun z hz => (hv' z hz).symm,
        Or.inr ⟨v, hv.le, fun _ _ => rfl⟩⟩
  have hwin : WindowLength (Z i) a b (c * (h i * P i ^ j)) (c' * (h i * P i ^ j)) U :=
    ⟨fun z hz => by rw [heq z hz]; exact hlen z hz, hshape'⟩
  have hp (p : ℕ) (hp : p ∈ primes i) : 0 < p := (hband.2 p hp).1.pos
  have hdiv (p : ℕ) (hp' : p ∈ primes i) :=
    divided_window U hc hh₀ hhP' hP₂ ((le_max_right _ _).trans hP)
      hj hjJ (hp p hp') (hband.2 p hp').2.2.1 hwin
  have hmin (p : ℕ) (hp' : p ∈ primes i) (z : ℝ) (hz : z ∈ locationRange (Z i) a b) :
      1 ≤ U z / p := by
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp p hp'
    have hz' := ((WeightMom.rescaledLocationWindow (Z i) a b p U hp₀).1 (z / p)).2
      (by rwa [mul_div_cancel₀ _ hp₀.ne'])
    have hbound := ((hdiv p hp').1 _ hz').1
    simp only [] at hbound
    rw [mul_div_cancel₀ _ hp₀.ne'] at hbound
    have hc₁ := (div_le_iff₀ hc).mp hh
    linarith
  let prev := oldLaw useOld old μ i
  let f := centered .previous (primes i) (ν i) prev
  let T := {Q | IsProductTestAt.{0,0} 2 (max d e) (t i) C' Q}
  have hT : ∀ Q ∈ T, OneBoundedOnIntegers Q := fun _ hQ => product_oneBounded hQ
  have hmeans (p : ℕ) (hp' : p ∈ primes i) :
      (∫ z in locationRange (Z i / p) a b, testSup T ⟨z, U (p * z) / p⟩ f
        ∂locationMeasure) ≤ K * Real.exp (-(t i ^ F)) := by
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp p hp'
    have hp₂ : (p : ℝ) ≤ P i ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact (hband.2 p hp').2.2.1.trans (by nlinarith)
    exact hmean p hp₁ hp₂ _ _ T measurableSet_Icc Set.Subset.rfl (hdiv p hp') (fun _ hQ => hQ)
  obtain ⟨M, hM, hf⟩ := centered_bounded (primes i) (ν i) prev
  obtain ⟨bad, hbad, hsub, hmeasure, hgood⟩ :=
    weight_removal_set (primes i) (ν i) a b (Z i) ha hab hZi U hU hband.1 hp hmin
      f T M hM hf hT (Real.exp (-(t i ^ B))) (K * Real.exp (-(t i ^ F)))
      (Real.exp_pos _) (by positivity) hmeans
  refine ⟨bad, hbad, hsub, hmeasure.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have ht₁ : 1 ≤ t i := by linarith
    have ht₀ : 0 < t i := by linarith
    have hb := Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_left B E)
    have he := Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_right B E)
    have hpow : t i ^ B + t i ^ E ≤ t i ^ F := by
      rw [show F = max B E + 1 from rfl, Real.rpow_add ht₀, Real.rpow_one]
      have hh := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg ht₀.le (max B E))
      linarith
    rw [mul_div_assoc, ← Real.exp_sub]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
  · intro z hz hzbad
    dsimp only
    intro x G hx hG
    rw [← heq z hz] at hx ⊢
    have hz₀ : 0 ≤ z := (mul_pos ha hZi).le.trans hz.1
    have hU₀ : 0 < U z := (mul_pos hc (mul_pos hh₀ (pow_pos hP₀ _))).trans_le (hwin.1 z hz).1
    refine (oneGrid_centered_bound ⟨z, U z⟩ hU₀ hz₀ _ _ x G prev T hband.1.1 hp hT ?_).trans
      (hgood z hz hzbad)
    intro p hp'
    obtain ⟨A, hA, hAx⟩ := hx p hp'
    have hA' : ControlledSpec.IsTestAt.{0,0} d (t i) (C + 1) A := by
      apply controlled_family_collapse Net.test_product hC.le htf (tests := {A}) _ A (by simp)
      intro Q hQ
      have hQA : Q = A := hQ
      subst Q
      exact hA
    have ht₁ : 1 ≤ t i := by linarith
    have hG' := Controlled.test_exponent_increase _ _ _ _ _ ht₁ (le_max_right (C + 1) D) hG
    exact ⟨_, product_dilated_test ht₁ (le_max_left (C + 1) D) hA' hG' p,
      fun n hn => by rw [hAx n hn]⟩

end

end LocalUniformity.CrossDetectionWeightRemoval
