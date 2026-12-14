import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OperatorIdentities
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Down
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Controlled
import Mathlib.Analysis.MeanInequalitiesPow
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ops
open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace LocalUniformity.OperatorIdentities

open DownSpec OpsSpec QuantSpec WeightMomSpec PairingSpec AtomExchangeSpec
open OperatorIdentitiesSpec

noncomputable section

private abbrev positiveLocations := locationMeasure.restrict (Set.Ioi 0)

private theorem sample_average_compact (θ : ℝ) (W : ℤ → ℝ) (a : Representative)
    (ha : measurableRepresentative a) (hθ : 0 < θ) (L H M : ℝ) (hL : 0 < L)
    (hs : supportedOn θ a (Set.Icc L H))
    (hb : ∀ y > 0, ∀ n ∈ (window θ y).integers, ‖a y n‖ ≤ M) :
    Integrable (fun y => (window θ y).average (a y) W) positiveLocations := by
  let E := Set.Icc L H
  let S := Finset.Icc (0 : ℤ) ⌊H + θ * H⌋
  have hE : MeasurableSet E := measurableSet_Icc
  have hEpos : E ⊆ Set.Ioi 0 := fun _ hy => hL.trans_le hy.1
  have hm : locationMeasure E < ∞ := by
    rw [locationMeasure, withDensity_apply _ hE]
    calc
      _ ≤ ∫⁻ _ in E, ENNReal.ofReal L⁻¹ ∂volume :=
        setLIntegral_mono' hE (fun y hy => ENNReal.ofReal_le_ofReal (inv_anti₀ hL hy.1))
      _ < ∞ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
  let f (n : ℤ) (y : ℝ) : ℂ :=
    if n ∈ (window θ y).integers then (W n : ℂ) * a y n / (θ * y : ℝ) else 0
  have hfi (n : ℤ) : IntegrableOn (f n) E locationMeasure := by
    let : IsFiniteMeasure (locationMeasure.restrict E) := ⟨by simpa using hm⟩
    have hmeas : MeasurableSet {y | n ∈ (window θ y).integers} := by
      have heq : {y | n ∈ (window θ y).integers} =
          {y | y < (n : ℝ)} ∩ {y | (n : ℝ) ≤ y + θ * y} := by
        ext y
        exact mem_integers _ _
      rw [heq]
      exact (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (by fun_prop))
    have hf : Measurable (f n) := by
      exact Measurable.ite hmeas (((measurable_const.mul (ha n)).div
        (by fun_prop)) : Measurable (fun y => (W n : ℂ) * a y n / (θ * y : ℝ))) measurable_const
    apply Integrable.of_bound hf.aestronglyMeasurable (|W n| * max 0 M / (θ * L))
    filter_upwards [ae_restrict_mem hE] with y hy
    by_cases hn : n ∈ (window θ y).integers
    · simp only [f, ite_eq_left hn, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hθ, abs_of_pos (show 0 < y from hEpos hy)]
      exact div_le_div₀ (mul_nonneg (abs_nonneg _) (le_max_left _ _))
        (mul_le_mul_of_nonneg_left ((hb y (hEpos hy) n hn).trans (le_max_right _ _)) (abs_nonneg _))
        (mul_pos hθ hL) (mul_le_mul_of_nonneg_left hy.1 hθ.le)
    · simp [f, hn]
      positivity
  have hfS : IntegrableOn (fun y => ∑ n ∈ S, f n y) E locationMeasure :=
    integrable_finsetSum _ (fun n _ => hfi n)
  apply ((integrable_indicator_iff hE).2 hfS).mono_measure (Measure.restrict_le_self)
    |>.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases hyE : y ∈ E
  · have hsub : (window θ y).integers ⊆ S := by
      intro n hn
      have hn' := (mem_integers _ _).1 hn
      apply Finset.mem_Icc.mpr
      exact ⟨by exact_mod_cast (hy.trans hn'.1).le,
        Int.le_floor.mpr (hn'.2.trans (add_le_add hyE.2 (mul_le_mul_of_nonneg_left hyE.2 hθ.le)))⟩
    rw [Set.indicator_of_mem hyE, ← Finset.sum_subset hsub
      (fun n _ hn => by simp [f, hn])]
    simp only [ShortInterval.average, window, Finset.sum_div]
    exact Finset.sum_congr rfl (fun n hn => ite_eq_left hn)
  · rw [Set.indicator_of_notMem hyE]
    unfold ShortInterval.average
    rw [Finset.sum_eq_zero (fun n hn => by rw [hs y hyE n hn, mul_zero]), zero_div]

private structure BoundedSamples (θ : ℝ) (a : Representative) : Prop where
  measurable : measurableRepresentative a
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ y > 0, ∀ n ∈ (window θ y).integers, ‖a y n‖ ≤ C
  compactSupport : ∃ L H : ℝ, 0 < L ∧ supportedOn θ a (Set.Icc L H)

private theorem BoundedSamples.pair_integrable {θ : ℝ} {W : ℤ → ℝ} {a b : Representative}
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b) (hθ : 0 < θ) :
    Integrable (pairingIntegrand θ W a b) positiveLocations := by
  obtain ⟨L, H, hL, hs⟩ := ha.compactSupport
  obtain ⟨A, hA, hba⟩ := ha.bounded
  obtain ⟨B, _, hbb⟩ := hb.bounded
  refine sample_average_compact θ W (fun y n => a y n * conjugate (b y n)) ?_ hθ L H (A * B) hL ?_ ?_
  · intro n
    exact (ha.measurable n).mul (Complex.continuous_conj.measurable.comp (hb.measurable n))
  · intro y hy n hn
    simp [hs y hy n hn]
  · intro y hy n hn
    rw [norm_mul]
    exact mul_le_mul (hba y hy n hn) (by simpa [conjugate] using hbb y hy n hn)
      (norm_nonneg _) hA

private theorem unit_boundedSamples {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {basis : AdaptedIntegralBasis M d} (hF : AtomSpec.IsFixedObservable basis F)
    {θ Y P A B : ℝ} {j : ℕ} {a : Representative} (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A)
    (ha : isUnitTest F θ Y P j A B a) : BoundedSamples θ a := by
  refine ⟨ha.1, ⟨1, zero_le_one, ?_⟩, A * levelScale Y P j, B * levelScale Y P j, ?_, ha.2.1⟩
  · intro y hy n hn
    exact Atoms.closedAtomHullUnitBound basis F (window θ y) hF _ (ha.2.2 y hy) ⟨n, hn⟩
  · apply mul_pos hA
    cases j <;> simp [levelScale, hY, hP, pow_pos]

private theorem BoundedSamples.zero (θ : ℝ) : BoundedSamples θ 0 :=
  ⟨fun _ => measurable_const, ⟨0, le_rfl, fun _ _ _ _ => norm_zero.le⟩,
    1, 1, zero_lt_one, fun _ _ _ _ => rfl⟩

private theorem BoundedSamples.smul {θ : ℝ} {a : Representative}
    (ha : BoundedSamples θ a) (c : ℂ) : BoundedSamples θ (c • a) := by
  obtain ⟨C, hC, hb⟩ := ha.bounded
  obtain ⟨L, H, hL, hs⟩ := ha.compactSupport
  exact ⟨fun n => measurable_const.mul (ha.measurable n),
    ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC,
      fun y hy n hn => (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hb y hy n hn) (norm_nonneg _))⟩,
    L, H, hL, fun y hy n hn => by change c * a y n = 0; simp [hs y hy n hn]⟩

private theorem BoundedSamples.add {θ : ℝ} {a b : Representative}
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b) : BoundedSamples θ (a + b) := by
  obtain ⟨A, hA, hba⟩ := ha.bounded
  obtain ⟨B, hB, hbb⟩ := hb.bounded
  obtain ⟨L, H, hL, hsa⟩ := ha.compactSupport
  obtain ⟨L', H', hL', hsb⟩ := hb.compactSupport
  refine ⟨fun n => (ha.measurable n).add (hb.measurable n),
    ⟨A + B, add_nonneg hA hB, fun y hy n hn =>
      (norm_add_le _ _).trans (add_le_add (hba y hy n hn) (hbb y hy n hn))⟩,
    min L L', max H H', lt_min hL hL', ?_⟩
  intro y hy n hn
  have hx (I J : ℝ) (hI : min L L' ≤ I) (hJ : J ≤ max H H') : y ∉ Set.Icc I J :=
    fun h => hy ⟨hI.trans h.1, h.2.trans hJ⟩
  change a y n + b y n = 0
  rw [hsa y (hx L H (min_le_left _ _) (le_max_left _ _)) n hn,
    hsb y (hx L' H' (min_le_right _ _) (le_max_right _ _)) n hn, add_zero]

private theorem BoundedSamples.sum {ι : Type*} {θ : ℝ} (s : Finset ι)
    (a : ι → Representative) (ha : ∀ p ∈ s, BoundedSamples θ (a p)) :
    BoundedSamples θ (∑ p ∈ s, a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BoundedSamples.zero θ
  | insert p s hp ih =>
    rw [Finset.sum_insert hp]
    exact (ha p (Finset.mem_insert_self _ _)).add
      (ih fun q hq => ha q (Finset.mem_insert_of_mem hq))

private def dilate (p : ℕ) (a : Representative) : Representative :=
  fun y n => a ((p : ℝ) * y) ((p : ℤ) * n)

private theorem BoundedSamples.dilate {θ : ℝ} {a : Representative}
    (ha : BoundedSamples θ a) (p : ℕ) (hp : 0 < p) : BoundedSamples θ (dilate p a) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  obtain ⟨C, hC, hb⟩ := ha.bounded
  obtain ⟨L, H, hL, hs⟩ := ha.compactSupport
  refine ⟨fun n => (ha.measurable _).comp (by fun_prop),
    ⟨C, hC, fun y hy n hn =>
      hb _ (mul_pos hp' hy) _ ((Down.scaledMem θ y p n hp).1 hn)⟩,
    L / p, H / p, div_pos hL hp', ?_⟩
  intro y hy n hn
  apply hs _ _ _ ((Down.scaledMem θ y p n hp).1 hn)
  intro hy'
  apply hy
  exact ⟨(div_le_iff₀ hp').2 (by simpa [mul_comm] using hy'.1),
    (le_div_iff₀ hp').2 (by simpa [mul_comm] using hy'.2)⟩

private theorem down_eq_sum (s : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (a : Representative) :
    down s ν α a = ∑ p ∈ s, ((ν p : ℂ) * conjugate (α p)) • dilate p a := by
  ext y n
  change weightedAverage s ν _ = _
  simp [weightedAverage, dilate, Finset.sum_apply, Complex.real_smul, mul_assoc]

private theorem BoundedSamples.down {θ : ℝ} {a : Representative} (ha : BoundedSamples θ a)
    (s : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (hs : ∀ p ∈ s, 0 < p) :
    BoundedSamples θ (down s ν α a) := by
  rw [down_eq_sum]
  exact BoundedSamples.sum s _ (fun p hp => (ha.dilate p (hs p hp)).smul _)

private theorem pair_zero_left (θ : ℝ) (W : ℤ → ℝ) (b : Representative) :
    pairing θ W 0 b = 0 := by simp [pairing, pairingIntegrand, ShortInterval.average]

private theorem pair_zero_right (θ : ℝ) (W : ℤ → ℝ) (a : Representative) :
    pairing θ W a 0 = 0 := by simp [pairing, pairingIntegrand, ShortInterval.average, conjugate]

private theorem pair_add_left {θ : ℝ} (W : ℤ → ℝ) {a b c : Representative}
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b) (hc : BoundedSamples θ c)
    (hθ : 0 < θ) :
    pairing θ W (a + b) c = pairing θ W a c + pairing θ W b c := by
  unfold pairing
  rw [← integral_add (ha.pair_integrable hc hθ) (hb.pair_integrable hc hθ)]
  congr 1
  funext y
  simp [pairingIntegrand, ShortInterval.average, add_mul, mul_add, Finset.sum_add_distrib, add_div]

private theorem pair_add_right {θ : ℝ} (W : ℤ → ℝ) {a b c : Representative}
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b) (hc : BoundedSamples θ c)
    (hθ : 0 < θ) :
    pairing θ W a (b + c) = pairing θ W a b + pairing θ W a c := by
  unfold pairing
  rw [← integral_add (ha.pair_integrable hb hθ) (ha.pair_integrable hc hθ)]
  congr 1
  funext y
  simp [pairingIntegrand, ShortInterval.average, conjugate, mul_add, Finset.sum_add_distrib, add_div]

private theorem pair_smul_left (θ : ℝ) (W : ℤ → ℝ) (c : ℂ) (a b : Representative) :
    pairing θ W (c • a) b = c * pairing θ W a b := by
  unfold pairing
  rw [← integral_const_mul]
  congr 1
  funext y
  simp only [pairingIntegrand, ShortInterval.average, Pi.smul_apply, smul_eq_mul,
    ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem pair_smul_right (θ : ℝ) (W : ℤ → ℝ) (c : ℂ) (a b : Representative) :
    pairing θ W a (c • b) = conjugate c * pairing θ W a b := by
  unfold pairing
  rw [← integral_const_mul]
  congr 1
  funext y
  simp only [pairingIntegrand, ShortInterval.average, Pi.smul_apply, smul_eq_mul, conjugate,
    star_mul', ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp
  ring

private theorem pair_sum_left {ι : Type*} {θ : ℝ} (W : ℤ → ℝ) (s : Finset ι)
    (f : ι → Representative) {b : Representative}
    (hf : ∀ p ∈ s, BoundedSamples θ (f p)) (hb : BoundedSamples θ b) (hθ : 0 < θ) :
    pairing θ W (∑ p ∈ s, f p) b = ∑ p ∈ s, pairing θ W (f p) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero_left]
  | insert p s hp ih =>
    simp only [Finset.sum_insert hp]
    have hf' q hq := hf q (Finset.mem_insert_of_mem hq)
    rw [pair_add_left W (hf p (Finset.mem_insert_self _ _)) (BoundedSamples.sum s f hf') hb hθ,
      ih hf']

private theorem pair_sum_right {ι : Type*} {θ : ℝ} (W : ℤ → ℝ) (s : Finset ι)
    (f : ι → Representative) {a : Representative}
    (hf : ∀ p ∈ s, BoundedSamples θ (f p)) (ha : BoundedSamples θ a) (hθ : 0 < θ) :
    pairing θ W a (∑ p ∈ s, f p) = ∑ p ∈ s, pairing θ W a (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero_right]
  | insert p s hp ih =>
    simp only [Finset.sum_insert hp]
    have hf' q hq := hf q (Finset.mem_insert_of_mem hq)
    rw [pair_add_right W ha (hf p (Finset.mem_insert_self _ _)) (BoundedSamples.sum s f hf') hθ,
      ih hf']

private theorem pair_conjugate (θ : ℝ) (W : ℤ → ℝ) (a b : Representative) :
    conjugate (pairing θ W a b) = pairing θ W b a := by
  unfold pairing
  change (starRingEnd ℂ) (∫ y, pairingIntegrand θ W a b y ∂positiveLocations) = _
  rw [← integral_conj]
  congr 1
  funext y
  simp only [pairingIntegrand, ShortInterval.average, conjugate, ← starRingEnd_apply,
    map_div₀, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem positiveLocations_dilate (d : ℝ) (hd : 0 < d) :
    Measure.map (fun y : ℝ => d * y) positiveLocations = positiveLocations := by
  have hm : Measurable (fun y : ℝ => d * y) := by fun_prop
  have hpre : (fun y : ℝ => d * y) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp [Set.mem_Ioi, mul_pos_iff_of_pos_left hd]
  change Measure.map (fun y : ℝ => d * y) (locationMeasure.restrict (Set.Ioi 0)) = _
  rw [← hpre, ← Measure.restrict_map_of_aemeasurable hm.aemeasurable measurableSet_Ioi,
    Down.locationScale d hd]

private theorem change_locations {d : ℝ} (hd : 0 < d) (f : ℝ → ℂ) :
    (∫ y, f (d * y) ∂positiveLocations) = ∫ z, f z ∂positiveLocations := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ d hd.ne').toMeasurableEquiv
  have he := (integral_map_equiv (μ := positiveLocations) e f).symm
  change (∫ y, f (d * y) ∂positiveLocations) =
    ∫ z, f z ∂Measure.map (fun y : ℝ => d * y) positiveLocations at he
  simpa only [positiveLocations_dilate d hd] using he

private theorem integrable_change_locations {d : ℝ} (hd : 0 < d) (f : ℝ → ℂ)
    (h : Integrable (fun y => f (d * y)) positiveLocations) :
    Integrable f positiveLocations := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ d hd.ne').toMeasurableEquiv
  rw [← positiveLocations_dilate d hd]
  exact (e.measurableEmbedding.integrable_map_iff).2 h

private theorem window_avg_change (θ d y : ℝ) (hd : 0 < d) :
    (window θ (d * y)).divide d = window θ y := by
  rw [← Down.windowDivide, mul_comm d y, mul_div_cancel_right₀ _ hd.ne']

private theorem pairing_down_right {θ : ℝ} (s : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ)
    (W : ℤ → ℝ) (a c : Representative) (hθ : 0 < θ)
    (ha : BoundedSamples θ a) (hc : BoundedSamples θ c)
    (hs : ∀ p ∈ s, 0 < p) :
    Integrable (fun z => oneGrid (window θ z) s ν W (upRows α a z) (c z)) positiveLocations ∧
    pairing θ W a (down s ν α c) =
      ∫ z, oneGrid (window θ z) s ν W (upRows α a z) (c z) ∂positiveLocations := by
  let f (p : ℕ) (z : ℝ) : ℂ :=
    (ν p : ℂ) * (window θ z |>.divide p).average
      (fun n => upRows α a z p n * conjugate (c z ((p : ℤ) * n))) W
  have hf (p : ℕ) (hp : p ∈ s) :
      (fun y => f p ((p : ℝ) * y)) =
        fun y => ((ν p : ℂ) * α p) * pairingIntegrand θ W a (dilate p c) y := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hs p hp
    funext y
    dsimp only [f]
    rw [window_avg_change θ (p : ℝ) y hp']
    have hback : (p : ℝ) * y / p = y := by rw [mul_comm, mul_div_cancel_right₀ _ hp'.ne']
    simp only [upRows, hback, pairingIntegrand, dilate, ShortInterval.average,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hi p hp : Integrable (f p) positiveLocations :=
    integrable_change_locations (d := (p : ℝ)) (by exact_mod_cast hs p hp) _ <| by
      rw [hf p hp]
      exact (ha.pair_integrable (hc.dilate p (hs p hp)) hθ).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [down_eq_sum, pair_sum_right W _ _ (fun p hp => (hc.dilate p (hs p hp)).smul _) ha hθ]
  change _ = ∫ z, ∑ p ∈ s, f p z ∂positiveLocations
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← change_locations (d := (p : ℝ)) (by exact_mod_cast hs p hp) (f p), hf p hp, integral_const_mul,
    pair_smul_right]
  simp [conjugate, ← starRingEnd_apply, map_mul, Complex.conj_ofReal, pairing]

private theorem pairing_down_down {θ : ℝ} (s : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ)
    (W : ℤ → ℝ) (a b : Representative) (hθ : 0 < θ)
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b)
    (hs : ∀ p ∈ s, 0 < p) :
    Integrable (fun z => twoGrid (window θ z) s ν W (upRows α a z) (upRows α b z))
        positiveLocations ∧
    pairing θ W (down s ν α a) (down s ν α b) =
      ∫ z, twoGrid (window θ z) s ν W (upRows α a z) (upRows α b z) ∂positiveLocations := by
  let f (p q : ℕ) (z : ℝ) : ℂ :=
    (ν p : ℂ) * ((ν q : ℂ) *
      twoGridTerm (window θ z) W (upRows α a z) (upRows α b z) p q)
  let c (p q : ℕ) : ℂ := ((ν q : ℂ) * conjugate (α q)) * ((ν p : ℂ) * α p)
  have hf (p q : ℕ) (hp : p ∈ s) (hq : q ∈ s) :
      (fun y => f p q (((p : ℝ) * q) * y)) =
        fun y => c p q * pairingIntegrand θ W (dilate q a) (dilate p b) y := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hs p hp
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hs q hq
    funext y
    dsimp only [f, twoGridTerm]
    rw [window_avg_change _ _ _ (mul_pos hp' hq')]
    have h₁ : ((p : ℝ) * q) * y / p = (q : ℝ) * y := by
      rw [mul_assoc, mul_comm (p : ℝ), mul_div_cancel_right₀ _ hp'.ne']
    have h₂ : ((p : ℝ) * q) * y / q = (p : ℝ) * y := by
      rw [mul_comm (p : ℝ) (q : ℝ), mul_assoc, mul_comm (q : ℝ), mul_div_cancel_right₀ _ hq'.ne']
    simp only [upRows, h₁, h₂, pairingIntegrand, dilate, ShortInterval.average, c,
      ← mul_div_assoc, Finset.mul_sum, conjugate, star_mul']
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hi p hp q hq : Integrable (f p q) positiveLocations :=
    integrable_change_locations (d := (p : ℝ) * q)
      (mul_pos (by exact_mod_cast hs p hp) (by exact_mod_cast hs q hq)) _ <| by
        rw [hf p q hp hq]
        exact ((ha.dilate q (hs q hq)).pair_integrable (hb.dilate p (hs p hp)) hθ).const_mul _
  have hii p hp : Integrable (fun z => ∑ q ∈ s, f p q z) positiveLocations :=
    integrable_finsetSum _ (hi p hp)
  have ha' p hp := (ha.dilate p (hs p hp)).smul ((ν p : ℂ) * conjugate (α p))
  have hb' p hp := (hb.dilate p (hs p hp)).smul ((ν p : ℂ) * conjugate (α p))
  have hsum : (fun z => twoGrid (window θ z) s ν W (upRows α a z) (upRows α b z)) =
      fun z => ∑ p ∈ s, ∑ q ∈ s, f p q z := by
    funext z
    simp only [twoGrid, weightedAverage, Complex.real_smul, Finset.mul_sum, f]
  rw [hsum]
  refine ⟨integrable_finsetSum _ hii, ?_⟩
  rw [down_eq_sum, down_eq_sum, pair_sum_left W _ _ ha' (BoundedSamples.sum s _ hb') hθ]
  rw [Finset.sum_congr rfl (fun q hq =>
    pair_sum_right W s _ hb' (ha' q hq) hθ)]
  rw [integral_finsetSum _ hii, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_finsetSum _ (hi p hp)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← change_locations (d := (p : ℝ) * q)
    (mul_pos (by exact_mod_cast hs p hp) (by exact_mod_cast hs q hq)) (f p q),
    hf p q hp hq, integral_const_mul, pair_smul_left, pair_smul_right]
  simp only [c, conjugate, star_mul', star_star, pairing]
  rw [show star ((ν p : ℝ) : ℂ) = (ν p : ℂ) from Complex.conj_ofReal _]
  ring

private theorem restrict_positive_integral (f : ℝ → ℂ) (E : Set ℝ)
    (hE : MeasurableSet E) (hp : E ⊆ Set.Ioi 0) (hzero : ∀ z > 0, z ∉ E → f z = 0) :
    (∫ z, f z ∂positiveLocations) = ∫ z in E, f z ∂locationMeasure := by
  rw [positiveLocations, ← integral_indicator measurableSet_Ioi, ← integral_indicator hE]
  congr 1
  funext z
  by_cases hz : z ∈ E
  · simp [hz, hp hz]
  · by_cases hz' : 0 < z
    · simp [hz, hz', hzero z hz' hz]
    · simp [hz, hz']

private theorem integral_error {f g : ℝ → ℂ} {E : Set ℝ} {e : ℝ → ℝ}
    (hE : MeasurableSet E) (hf : IntegrableOn f E locationMeasure)
    (hg : IntegrableOn g E locationMeasure) (he : IntegrableOn e E locationMeasure)
    (hbound : ∀ z ∈ E, ‖f z - g z‖ ≤ e z) :
    ‖(∫ z in E, f z ∂locationMeasure) - ∫ z in E, g z ∂locationMeasure‖ ≤
      ∫ z in E, e z ∂locationMeasure := by
  rw [← integral_sub hf hg]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hf.sub hg).norm he hE hbound)

private theorem oneGrid_zero {I : ShortInterval} {s : Finset ℕ} {ν W x C}
    (h : IsZeroArray I s x) : oneGrid I s ν W x C = 0 := by
  unfold oneGrid weightedAverage
  apply Finset.sum_eq_zero
  intro p hp
  dsimp only
  have hz : ∀ n ∈ (I.divide p).integers, x p n = 0 := fun n hn =>
    congrFun (h p hp) ⟨n, hn⟩
  rw [show (I.divide p).average (fun m => x p m * conjugate (C ((p : ℤ) * m))) W = 0 by
    unfold ShortInterval.average
    rw [Finset.sum_eq_zero (fun n hn => by simp [hz n hn]), zero_div], smul_zero]

private theorem twoGrid_zero {I : ShortInterval} {s : Finset ℕ} {ν W x y}
    (hs : ∀ p ∈ s, 0 < p) (h : IsZeroArray I s x) : twoGrid I s ν W x y = 0 := by
  unfold twoGrid weightedAverage
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hs p hp
  dsimp only
  rw [Finset.sum_eq_zero (fun q hq => ?_), smul_zero]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hs q hq
  have hI : I.divide ((p : ℝ) * q) = (I.divide p).divide q := by
    cases I
    simp [ShortInterval.divide, div_mul_eq_div_div]
  rw [show twoGridTerm I W x y p q = 0 by
    unfold twoGridTerm ShortInterval.average
    rw [hI, Finset.sum_eq_zero (fun m hm => ?_), zero_div]
    have hmq : (q : ℤ) * m ∈ (I.divide p).integers := by
      rw [mem_integers, mem_divide _ _ _ hq'] at hm
      rw [mem_integers]
      simpa [Int.cast_mul, mul_comm] using hm
    have hz : x p ((q : ℤ) * m) = 0 := congrFun (h p hp) ⟨_, hmq⟩
    simp [hz], smul_zero]

private theorem exchange_pair_bounds {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ} {θ : ℝ} {E : Set ℝ}
    {s : Finset ℕ} {ν : ℕ → ℝ} {α : ℕ → ℂ} {W : ℤ → ℝ} {e : ℝ → ℝ}
    {U : ℝ → GridArray → IntegerSequence} {a b c : Representative}
    (hθ : 0 < θ) (hs : ∀ p ∈ s, 0 < p) (hE : MeasurableSet E)
    (hEp : E ⊆ Set.Ioi 0)
    (hU : IsExchangeSelection F E (window θ) s ν W e U)
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b) (hc : BoundedSamples θ c)
    (hua : BoundedSamples θ (up E U α a)) (hub : BoundedSamples θ (up E U α b))
    (har : ∀ z ∈ E, IsAtomArray F (window θ z) s (upRows α a z))
    (hbr : ∀ z ∈ E, IsAtomArray F (window θ z) s (upRows α b z))
    (hcr : ∀ z ∈ E, sampleOn (window θ z) (c z) ∈ AtomSpec.closedAtomHull F (window θ z))
    (haz : ∀ z > 0, z ∉ E → IsZeroArray (window θ z) s (upRows α a z)) :
    ‖pairing θ W a (down s ν α c) - pairing θ W (up E U α a) c‖ ≤
      (∫ z in E, e z ∂locationMeasure) ∧
    ‖pairing θ W (down s ν α a) (down s ν α b) -
        pairing θ W (up E U α a) (up E U α b)‖ ≤
      2 * (∫ z in E, e z ∂locationMeasure) := by
  obtain ⟨hint, heq⟩ := pairing_down_right s ν α W a c hθ ha hc hs
  obtain ⟨hin2, heq2⟩ := pairing_down_down s ν α W a b hθ ha hb hs
  have hsub : locationMeasure.restrict E ≤ positiveLocations := Measure.restrict_mono hEp le_rfl
  have hupz (b : Representative) (z : ℝ) (hz : z ∉ E) :
      pairingIntegrand θ W (up E U α a) b z = 0 := by
    simp [pairingIntegrand, up, hz, ShortInterval.average]
  constructor
  · rw [heq, restrict_positive_integral _ E hE hEp (fun z hz hze => oneGrid_zero (haz z hz hze))]
    rw [pairing, restrict_positive_integral _ E hE hEp (fun z _ => hupz c z)]
    apply integral_error hE (hint.mono_measure hsub) ((hua.pair_integrable hc hθ).mono_measure hsub)
      hU.2.2.1
    intro z hz
    simpa only [pairingIntegrand, up, ite_eq_left hz, windowPairing] using
      (hU.2.2.2.1 z hz _ (har z hz)).2.2.1 (c z) (hcr z hz)
  · rw [heq2, restrict_positive_integral _ E hE hEp (fun z hz hze => twoGrid_zero hs (haz z hz hze))]
    rw [pairing, restrict_positive_integral _ E hE hEp (fun z _ => hupz (up E U α b) z)]
    rw [← integral_const_mul]
    apply integral_error hE (hin2.mono_measure hsub) ((hua.pair_integrable hub hθ).mono_measure hsub)
      (hU.2.2.1.const_mul (2 : ℝ))
    intro z hz
    simpa only [pairingIntegrand, up, ite_eq_left hz, windowPairing] using
      ((hU.2.2.2.1 z hz _ (har z hz)).2.2.2 _ (hbr z hz)).2

private theorem hull_contract {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ} {I : ShortInterval}
    {x : IntervalSample I} (hx : x ∈ AtomSpec.closedAtomHull F I)
    {c : ℂ} (hc : ‖c‖ ≤ 1) : c • x ∈ AtomSpec.closedAtomHull F I := by
  let L : IntervalSample I →ₗ[ℝ] IntervalSample I :=
    { toFun := fun a => c • a
      map_add' := smul_add c
      map_smul' := fun r a => smul_comm c r a }
  have hcont : Continuous L := continuous_const_smul c
  have hsub : AtomSpec.atomSet F I ⊆ L ⁻¹' AtomSpec.closedAtomHull F I := by
    intro a ha
    apply subset_closure
    apply subset_convexHull ℝ
    rcases ha with ha | ⟨b, g, hb, rfl⟩
    · have : a = 0 := ha
      subst a
      exact Or.inl (by simp [L])
    · right
      exact ⟨c * b, g, by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hb,
        by ext n; simp [L, sampleOn, mul_assoc]⟩
  exact closure_minimal
    (convexHull_min hsub ((convex_convexHull ℝ _).closure.linear_preimage L))
    (isClosed_closure.preimage hcont) hx

private theorem level_positive {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (j : ℕ) :
    0 < levelScale Y P j := by
  cases j <;> simp [levelScale, hY, hP, pow_pos]

private theorem unit_exchange_bounds {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {basis : AdaptedIntegralBasis M d} (hF : AtomSpec.IsFixedObservable basis F)
    (unitUp : unitUpStatement)
    {t θ Y P A B A₀ B₀ : ℝ} {j : ℕ}
    {s : Finset ℕ} {ν : ℕ → ℝ} {α : ℕ → ℂ} {W : ℤ → ℝ}
    {e : ℝ → ℝ} {U : ℝ → GridArray → IntegerSequence}
    {a b c : Representative}
    (hθ : 0 < θ) (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hj : 1 ≤ j)
    (hs : bandLaw t P s ν) (hα : ∀ p ∈ s, ‖α p‖ ≤ 1)
    (hlo : A₀ ≤ A) (hhi : B * (1 + bandWidth t) ≤ B₀)
    (hU : IsExchangeSelection F (locationRange (levelScale Y P (j + 1)) A₀ B₀)
      (window θ) s ν W e U)
    (ha : isUnitTest F θ Y P j A B a) (hb : isUnitTest F θ Y P j A B b)
    (hc : isUnitTest F θ Y P (j + 1) A B c) :
    let E := locationRange (levelScale Y P (j + 1)) A₀ B₀
    (0 < A₀) →
    ‖pairing θ W a (down s ν α c) - pairing θ W (up E U α a) c‖ ≤
      (∫ z in E, e z ∂locationMeasure) ∧
    ‖pairing θ W (down s ν α a) (down s ν α b) -
        pairing θ W (up E U α a) (up E U α b)‖ ≤
      2 * (∫ z in E, e z ∂locationMeasure) := by
  intro E hA₀
  have hE : MeasurableSet E := measurableSet_Icc
  have hpos : E ⊆ Set.Ioi 0 := fun z hz =>
    (mul_pos hA₀ (level_positive hY hP _)).trans_le hz.1
  have hprime : ∀ p ∈ s, 0 < p := fun p hp => (hs.1.2 p hp).1.pos
  have hu (x : Representative) (hx : isUnitTest F θ Y P j A B x) :
      BoundedSamples θ (up E U α x) :=
    unit_boundedSamples hF hY hP hA (unitUp F t θ Y P A B j E s ν α W e U x
      hY hP hA hj hs hα hE hpos hU hx)
  have hr (x : Representative) (hx : isUnitTest F θ Y P j A B x) (z : ℝ)
      (hz : z ∈ E) : IsAtomArray F (window θ z) s (upRows α x z) := by
    intro p hp
    rw [← Down.windowDivide]
    exact hull_contract (hx.2.2 _ (div_pos (hpos hz) (by exact_mod_cast hprime p hp))) (hα p hp)
  refine exchange_pair_bounds hθ hprime hE hpos hU
    (unit_boundedSamples hF hY hP hA ha) (unit_boundedSamples hF hY hP hA hb)
    (unit_boundedSamples hF hY hP hA hc) (hu a ha) (hu b hb)
    (hr a ha) (hr b hb) (fun z hz => hc.2.2 _ (hpos hz)) ?_
  intro z hz hze p hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hprime p hp
  have hscale : levelScale Y P (j + 1) = levelScale Y P j * P :=
    (Down.scaleLevel Y P j hP.ne').trans (mul_comm _ _)
  have hza : z / p ∉ locationRange (levelScale Y P j) A B := by
    intro hh
    apply hze
    obtain ⟨hl, hh⟩ := hh
    refine ⟨?_, ?_⟩
    · rw [hscale, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlo (level_positive hY hP j).le) hP.le).trans
        ((mul_le_mul_of_nonneg_left (hs.1.2 p hp).2.1
          (mul_nonneg hA.le (level_positive hY hP j).le)).trans ((le_div_iff₀ hp').mp hl))
    · have hB : 0 ≤ B := by
        have hh' : 0 < B * levelScale Y P j := (div_pos hz hp').trans_le hh
        exact nonneg_of_mul_nonneg_left hh'.le (level_positive hY hP j)
      calc
        z ≤ (B * levelScale Y P j) * (p : ℝ) := (div_le_iff₀ hp').mp hh
        _ ≤ (B * levelScale Y P j) * ((1 + bandWidth t) * P) :=
          mul_le_mul_of_nonneg_left (hs.2 p hp) (mul_nonneg hB (level_positive hY hP j).le)
        _ = (B * (1 + bandWidth t)) * levelScale Y P (j + 1) := by rw [hscale]; ring
        _ ≤ B₀ * levelScale Y P (j + 1) :=
          mul_le_mul_of_nonneg_right hhi (level_positive hY hP _).le
  rw [← Down.windowDivide]
  ext n
  simp [sampleOn, upRows, ha.2.1 _ hza _ n.property]


private theorem unit_zero {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} (F : M.Quotient → ℂ) (θ Y P : ℝ) (j : ℕ) (A B : ℝ) :
    isUnitTest F θ Y P j A B 0 := by
  refine ⟨fun _ => measurable_const, fun _ _ _ _ => rfl, fun y _ => ?_⟩
  apply subset_closure
  apply subset_convexHull ℝ
  exact Or.inl rfl

private theorem bounded_evaluate {θ : ℝ} (a : Expression)
    (ha : ∀ term ∈ a, BoundedSamples θ term.2) : BoundedSamples θ (evaluate a) := by
  induction a with
  | nil => exact BoundedSamples.zero _
  | cons x a ih =>
    exact ((ha x (by simp)).smul x.1).add (ih fun y hy => ha y (by simp [hy]))

private theorem evaluate_down (s : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (a : Expression) :
    evaluate (downExpression s ν α a) = down s ν α (evaluate a) := by
  induction a with
  | nil => exact (map_zero (down s ν α)).symm
  | cons x a ih =>
    change x.1 • down s ν α x.2 + evaluate (downExpression s ν α a) = _
    rw [ih]
    change _ = down s ν α (x.1 • x.2 + evaluate a)
    rw [map_add, map_smul]

private theorem evaluate_apply_cons (T : Representative → Representative)
    (x : ℂ × Representative) (a : Expression) :
    evaluate (applyTermwise T (x :: a)) = x.1 • T x.2 + evaluate (applyTermwise T a) := rfl

private theorem bounded_evaluate_apply {θ : ℝ} (T : Representative → Representative)
    (a : Expression) (ha : ∀ x ∈ a, BoundedSamples θ (T x.2)) :
    BoundedSamples θ (evaluate (applyTermwise T a)) :=
  bounded_evaluate _ (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ha q hq)

private theorem pairing_press_left {θ : ℝ} (W : ℤ → ℝ) (hθ : 0 < θ)
    (S S' : Representative → Representative) (a : Expression) (b b' : Representative)
    (hb : BoundedSamples θ b) (hb' : BoundedSamples θ b')
    (ha : ∀ x ∈ a, BoundedSamples θ (S x.2) ∧ BoundedSamples θ (S' x.2))
    (e : ℝ) (he : ∀ x ∈ a, ‖pairing θ W (S x.2) b - pairing θ W (S' x.2) b'‖ ≤ e) :
    ‖pairing θ W (evaluate (applyTermwise S a)) b -
      pairing θ W (evaluate (applyTermwise S' a)) b'‖ ≤ cost a * e := by
  induction a with
  | nil => simp [applyTermwise, evaluate, cost, pair_zero_left]
  | cons x a ih =>
    have h₁ := ha x (by simp)
    have h₂ y (hy : y ∈ a) := ha y (by simp [hy])
    have h₃ y (hy : y ∈ a) := he y (by simp [hy])
    rw [evaluate_apply_cons, evaluate_apply_cons,
      pair_add_left W (h₁.1.smul _) (bounded_evaluate_apply S a (fun y hy => (h₂ y hy).1)) hb hθ,
      pair_add_left W (h₁.2.smul _) (bounded_evaluate_apply S' a (fun y hy => (h₂ y hy).2)) hb' hθ,
      pair_smul_left, pair_smul_left]
    rw [add_sub_add_comm, ← mul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ ‖x.1‖ * e + cost a * e := add_le_add
        (mul_le_mul_of_nonneg_left (he x (by simp)) (norm_nonneg _)) (ih h₂ h₃)
      _ = cost (x :: a) * e := by simp [cost, add_mul]

private theorem pairing_expression_error {θ : ℝ} (W : ℤ → ℝ) (hθ : 0 < θ)
    (S S' T T' : Representative → Representative) (a b : Expression)
    (ha : ∀ x ∈ a, BoundedSamples θ (S x.2) ∧ BoundedSamples θ (S' x.2))
    (hb : ∀ y ∈ b, BoundedSamples θ (T y.2) ∧ BoundedSamples θ (T' y.2))
    (e : ℝ) (he : ∀ x ∈ a, ∀ y ∈ b,
      ‖pairing θ W (S x.2) (T y.2) - pairing θ W (S' x.2) (T' y.2)‖ ≤ e) :
    ‖pairing θ W (evaluate (applyTermwise S a)) (evaluate (applyTermwise T b)) -
      pairing θ W (evaluate (applyTermwise S' a)) (evaluate (applyTermwise T' b))‖ ≤
      cost a * cost b * e := by
  have hconj (x y x' y' : Representative) :
      ‖pairing θ W x y - pairing θ W x' y'‖ =
      ‖pairing θ W y x - pairing θ W y' x'‖ := by
    rw [← pair_conjugate θ W y x, ← pair_conjugate θ W y' x']
    change ‖(starRingEnd ℂ) _ - (starRingEnd ℂ) _‖ = _
    rw [← map_sub, Complex.norm_conj]
  apply (pairing_press_left W hθ S S' a _ _
    (bounded_evaluate_apply T b (fun y hy => (hb y hy).1))
    (bounded_evaluate_apply T' b (fun y hy => (hb y hy).2)) ha (cost b * e) ?_).trans
  · rw [mul_assoc]
  intro x hx
  rw [hconj]
  exact pairing_press_left W hθ T T' b _ _ (ha x hx).1 (ha x hx).2 hb e
    (fun y hy => by
      rw [← hconj (S x.2) (T y.2) (S' x.2) (T' y.2)]
      exact he x hx y hy)

private theorem diagonal_nonneg {θ : ℝ} {W : ℤ → ℝ} (hθ : 0 < θ)
    (hW : ∀ n > 0, 0 ≤ W n) (a : Representative) : 0 ≤ (pairing θ W a a).re := by
  have hz (y : ℝ) (hy : 0 < y) : 0 ≤ (pairingIntegrand θ W a a y).re := by
    simp only [pairingIntegrand, ShortInterval.average, window, Complex.div_ofReal_re, Complex.re_sum]
    apply div_nonneg _ (mul_nonneg hθ.le hy.le)
    apply Finset.sum_nonneg
    intro n hn
    have hn' : 0 < n := by
      exact_mod_cast hy.trans ((mem_integers _ _).1 hn).1
    rw [← mul_assoc]
    change (((W n : ℂ) * a y n) * (starRingEnd ℂ) (a y n)).re ≥ 0
    rw [mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul]
    exact mul_nonneg (hW n hn') (Complex.normSq_nonneg _)
  by_cases hi : Integrable (pairingIntegrand θ W a a) positiveLocations
  · change 0 ≤ RCLike.re (∫ y, pairingIntegrand θ W a a y ∂positiveLocations)
    rw [← integral_re hi]
    exact integral_nonneg_of_ae (ae_restrict_mem measurableSet_Ioi |>.mono hz)
  · simp [pairing, integral_undef hi]

private theorem square_norm {θ : ℝ} {W : ℤ → ℝ} (hθ : 0 < θ)
    (hW : ∀ n > 0, 0 ≤ W n) (a : Representative) :
    sampleNorm θ W a ^ 2 = (pairing θ W a a).re :=
  Real.sq_sqrt (diagonal_nonneg hθ hW a)

private theorem jensen_down (s : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (W : ℤ → ℝ)
    (a : Representative) {θ : ℝ} (hθ : 0 < θ) (ha : BoundedSamples θ a)
    (hprob : IsProbabilityWeight s ν) (hα : ∀ p ∈ s, ‖α p‖ ≤ 1)
    (hprime : ∀ p ∈ s, p.Prime) (hW : ∀ n > 0, 0 ≤ W n)
    (hinv : ∀ p ∈ s, ∀ m : ℤ, W ((p : ℤ) * m) = W m) :
    (pairing θ W (down s ν α a) (down s ν α a)).re ≤
      (pairing θ (fun n => W n * currentWeight s ν n.toNat) a a).re := by
  let f (p : ℕ) := pairingIntegrand θ W (dilate p a) (dilate p a)
  have hp₀ p hp := (hprime p hp).pos
  have hi (p : ℕ) (hp : p ∈ s) : Integrable (fun y => (ν p : ℂ) * f p y) positiveLocations :=
    ((ha.dilate p (hp₀ p hp)).pair_integrable (ha.dilate p (hp₀ p hp)) hθ).const_mul _
  let D := down s ν α a
  have hD : BoundedSamples θ D := ha.down s ν α hp₀
  have hJ (y : ℝ) (hy : 0 < y) :
      (pairingIntegrand θ W D D y).re ≤ (∑ p ∈ s, (ν p : ℂ) * f p y).re := by
    let I := window θ y
    have hv : 0 ≤ I.length := mul_nonneg hθ.le hy.le
    change (I.average (fun n => D y n * conjugate (D y n)) W).re ≤ _
    simp only [f, pairingIntegrand, ShortInterval.average, Complex.re_sum, Complex.div_ofReal_re,
      Complex.re_ofReal_mul]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn => ?_) hv
    have hn' : 0 < n := by exact_mod_cast hy.trans ((mem_integers I n).1 hn).1
    simp only [conjugate, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_re]
    simp_rw [mul_left_comm (ν _) (W n)]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hW n hn')
    let r (p : ℕ) := ‖dilate p a y n‖
    have h₁ : ‖D y n‖ ≤ ∑ p ∈ s, ν p * r p := by
      change ‖weightedAverage s ν _‖ ≤ _
      unfold weightedAverage
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hprob.1 p hp), norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (by simpa [conjugate] using hα p hp))
        (hprob.1 p hp)
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
      (Real.pow_arith_mean_le_arith_mean_pow s ν r hprob.1 hprob.2 (fun _ _ => norm_nonneg _) 2)
  let g (p : ℕ) (z : ℝ) :=
    (ν p : ℂ) * (window θ z |>.divide p).average
      (fun n => a z ((p : ℤ) * n) * conjugate (a z ((p : ℤ) * n))) W
  have hfg (p : ℕ) (hp : p ∈ s) : (fun y => g p ((p : ℝ) * y)) = (fun y => (ν p : ℂ) * f p y) := by
    funext y
    simp only [g, f, window_avg_change θ (p : ℝ) y (by exact_mod_cast hp₀ p hp),
      pairingIntegrand, dilate]
  have hig (p : ℕ) (hp : p ∈ s) : Integrable (g p) positiveLocations :=
    integrable_change_locations (d := (p : ℝ)) (by exact_mod_cast hp₀ p hp) _ (hfg p hp ▸ hi p hp)
  have hsum (z : ℝ) (hz : 0 < z) : ∑ p ∈ s, g p z =
      pairingIntegrand θ (fun n => W n * currentWeight s ν n.toNat) a a z := by
    let I := window θ z
    let x : GridArray := fun p n => a z ((p : ℤ) * n) * conjugate (a z ((p : ℤ) * n))
    have he : ∑ p ∈ s, g p z = oneGrid I s ν W x 1 := by
      simp [g, oneGrid, weightedAverage, I, x, Complex.real_smul, conjugate]
    rw [he, Pairing.one_grid_transport I s ν W x 1 hprime hinv]
    unfold pairingIntegrand ShortInterval.average
    apply congrArg (fun v : ℂ => v / (window θ z).length)
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : 0 < n := by exact_mod_cast hz.trans ((mem_integers I n).1 hn).1
    have hdiv (p : ℕ) : ((p : ℤ) ∣ n) ↔ p ∣ n.toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hn'.le]
    have hcur : currentWeight s ν n.toNat = ∑ p ∈ s, ν p * (if p ∣ n.toNat then (p : ℝ) else 0) :=
      Quant.current_weight_formula s ν n.toNat
    have hgrid (p : ℕ) :
        gridComponent p (x p) n =
          ((if p ∣ n.toNat then (p : ℝ) else 0) : ℂ) * (a z n * conjugate (a z n)) := by
      by_cases hd : (p : ℤ) ∣ n
      · simp [gridComponent, hd, hdiv p |>.mp hd, x, Int.mul_ediv_cancel' hd]
      · have hd' : ¬ p ∣ n.toNat := fun h => hd ((hdiv p).mpr h)
        simp [gridComponent, hd, hd']
    simp only [transport, weightedAverage, Complex.real_smul, hgrid, ← mul_assoc,
      ← Finset.sum_mul, hcur, Complex.ofReal_mul, Complex.ofReal_sum, mul_one, Pi.one_apply,
      conjugate, star_one]
    congr 2
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hh : p ∣ n.toNat <;> simp [hh]
  have heq : (∫ y, ∑ p ∈ s, (ν p : ℂ) * f p y ∂positiveLocations) =
      ∫ z, ∑ p ∈ s, g p z ∂positiveLocations := by
    rw [integral_finsetSum _ hi, integral_finsetSum _ hig]
    exact Finset.sum_congr rfl (fun p hp => by
      rw [← hfg p hp, change_locations (d := (p : ℝ)) (by exact_mod_cast hp₀ p hp)])
  have hle := integral_mono_ae (hD.pair_integrable hD hθ).re (integrable_finsetSum _ hi).re
    (ae_restrict_mem measurableSet_Ioi |>.mono hJ)
  change (∫ y, RCLike.re (pairingIntegrand θ W D D y) ∂positiveLocations) ≤
    ∫ y, RCLike.re (∑ p ∈ s, (ν p : ℂ) * f p y) ∂positiveLocations at hle
  rw [integral_re (hD.pair_integrable hD hθ), integral_re (integrable_finsetSum _ hi), heq] at hle
  exact hle.trans_eq (congrArg Complex.re
    (integral_congr_ae (ae_restrict_mem measurableSet_Ioi |>.mono hsum)))


private theorem pair_swap_error {θ : ℝ} {W : ℤ → ℝ} {x y x' y' : Representative} :
    ‖pairing θ W y x - pairing θ W y' x'‖ =
      ‖pairing θ W x y - pairing θ W x' y'‖ := by
  rw [← pair_conjugate θ W x y, ← pair_conjugate θ W x' y']
  change ‖(starRingEnd ℂ) _ - (starRingEnd ℂ) _‖ = _
  rw [← map_sub, Complex.norm_conj]

private theorem pair_sub_left {θ : ℝ} (W : ℤ → ℝ) {a b c : Representative}
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b) (hc : BoundedSamples θ c)
    (hθ : 0 < θ) : pairing θ W (a - b) c = pairing θ W a c - pairing θ W b c := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b, pair_add_left W ha (hb.smul _) hc hθ, pair_smul_left]
  simp [sub_eq_add_neg]

private theorem pair_sub_right {θ : ℝ} (W : ℤ → ℝ) {a b c : Representative}
    (ha : BoundedSamples θ a) (hb : BoundedSamples θ b) (hc : BoundedSamples θ c)
    (hθ : 0 < θ) : pairing θ W a (b - c) = pairing θ W a b - pairing θ W a c := by
  rw [← pair_conjugate, pair_sub_left W hb hc ha hθ, conjugate, ← starRingEnd_apply, map_sub]
  rw [starRingEnd_apply, starRingEnd_apply]
  exact congrArg₂ Sub.sub (pair_conjugate θ W b a) (pair_conjugate θ W c a)

private theorem commutator_of_pairings {θ : ℝ} {W : ℤ → ℝ} {x y : Representative} {ε : ℝ}
    (hθ : 0 < θ)
    (hx : BoundedSamples θ x) (hy : BoundedSamples θ y)
    (h₁ : ‖pairing θ W x x - pairing θ W y x‖ ≤ ε)
    (h₂ : ‖pairing θ W x y - pairing θ W y y‖ ≤ ε) :
    sampleNorm θ W (x - y) ≤ Real.sqrt (2 * ε) := by
  unfold sampleNorm
  apply Real.sqrt_le_sqrt
  have hxy : BoundedSamples θ (x - y) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ y]
    exact hx.add (hy.smul _)
  rw [pair_sub_right W hxy hx hy hθ, pair_sub_left W hx hy hx hθ, pair_sub_left W hx hy hy hθ]
  simp only [Complex.sub_re]
  have h₃ := Complex.re_le_norm (-(pairing θ W x y - pairing θ W y y))
  simp only [Complex.neg_re, norm_neg, Complex.sub_re] at h₃
  have h₄ := Complex.re_le_norm (pairing θ W x x - pairing θ W y x)
  simp only [Complex.sub_re] at h₄
  linarith


private theorem unit_enlarge {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ} {θ Y P A B A' B' : ℝ}
    {j : ℕ} {a : Representative} (hY : 0 < Y) (hP : 0 < P)
    (hA : A' ≤ A) (hB : B ≤ B') (ha : isUnitTest F θ Y P j A B a) :
    isUnitTest F θ Y P j A' B' a := by
  refine ⟨ha.1, fun y hy => ha.2.1 y (fun h => hy ?_), ha.2.2⟩
  have hZ := (level_positive hY hP j).le
  exact ⟨(mul_le_mul_of_nonneg_right hA hZ).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hB hZ)⟩

private theorem expression_exchange_bounds {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {basis : AdaptedIntegralBasis M d} (hF : AtomSpec.IsFixedObservable basis F)
    (unitUp : unitUpStatement)
    {t θ Y P A B A₀ B₀ : ℝ} {j : ℕ}
    {s : Finset ℕ} {ν : ℕ → ℝ} {α : ℕ → ℂ} {W : ℤ → ℝ}
    {e : ℝ → ℝ} {U : ℝ → GridArray → IntegerSequence}
    (hθ : 0 < θ) (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hj : 1 ≤ j)
    (hs : bandLaw t P s ν) (hα : ∀ p ∈ s, ‖α p‖ ≤ 1)
    (hA₀ : 0 < A₀) (hlo : A₀ ≤ A) (hhi : B * (1 + bandWidth t) ≤ B₀)
    (hU : IsExchangeSelection F (locationRange (levelScale Y P (j + 1)) A₀ B₀)
      (window θ) s ν W e U) :
    let E := locationRange (levelScale Y P (j + 1)) A₀ B₀
    let m := ∫ z in E, e z ∂locationMeasure
    let V := applyTermwise (up E U α)
    let D := downExpression s ν α
    let test := fun j (a : Expression) => ∀ x ∈ a, isUnitTest F θ Y P j A B x.2
    (∀ a c, test j a → test (j + 1) c →
      ‖expressionPairing θ W a (D c) - expressionPairing θ W (V a) c‖ ≤ cost a * cost c * m) ∧
    (∀ a b, test j a → test j b →
      ‖expressionPairing θ W (D a) (D b) - expressionPairing θ W (V a) (V b)‖ ≤
        cost a * cost b * (2 * m)) := by
  intro E m V D test
  have hE : MeasurableSet E := measurableSet_Icc
  have hEp : E ⊆ Set.Ioi 0 := fun _ hz => (mul_pos hA₀ (level_positive hY hP _)).trans_le hz.1
  have hp p hp := (hs.1.2 p hp).1.pos
  have hu (x : Representative) (hx : isUnitTest F θ Y P j A B x) :
      BoundedSamples θ (up E U α x) :=
    unit_boundedSamples hF hY hP hA (unitUp F t θ Y P A B j E s ν α W e U x
      hY hP hA hj hs hα hE hEp hU hx)
  have hU₀ j x (hx : isUnitTest F θ Y P j A B x) := unit_boundedSamples hF hY hP hA hx
  have hid (a : Expression) : evaluate (applyTermwise id a) = evaluate a := by
    congr 1
    induction a with
    | nil => rfl
    | cons x a ih => simp [applyTermwise] at ih ⊢
  constructor
  · intro a c ha hc
    simpa only [hid, expressionPairing, D, V] using pairing_expression_error W hθ id (up E U α)
      (down s ν α) id a c
      (fun x hx => ⟨hU₀ _ _ (ha x hx), hu _ (ha x hx)⟩)
      (fun y hy => ⟨(hU₀ _ _ (hc y hy)).down s ν α hp, hU₀ _ _ (hc y hy)⟩) m
      (fun x hx y hy =>
        (unit_exchange_bounds hF unitUp hθ hY hP hA hj hs hα hlo hhi hU
          (ha x hx) (ha x hx) (hc y hy) hA₀).1)
  · intro a b ha hb
    exact pairing_expression_error W hθ (down s ν α) (up E U α)
      (down s ν α) (up E U α) a b
      (fun x hx => ⟨(hU₀ _ _ (ha x hx)).down s ν α hp, hu _ (ha x hx)⟩)
      (fun y hy => ⟨(hU₀ _ _ (hb y hy)).down s ν α hp, hu _ (hb y hy)⟩) (2 * m)
      (fun x hx y hy =>
        (unit_exchange_bounds hF unitUp hθ hY hP hA hj hs hα hlo hhi hU
          (ha x hx) (hb y hy) (unit_zero F θ Y P (j + 1) A B) hA₀).2)


private theorem cost_nonneg (a : Expression) : 0 ≤ cost a := by
  induction a with
  | nil => exact le_rfl
  | cons x a ih => exact add_nonneg (norm_nonneg x.1) ih

private theorem pointwise_identities {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {basis : AdaptedIntegralBasis M d} (hF : AtomSpec.IsFixedObservable basis F)
    (unitUp : unitUpStatement) (costTermwise : costTermwiseStatement)
    {t θ Y P A B K ε ρ : ℝ} {s : ℕ}
    {band : Finset ℕ} {ν : ℕ → ℝ} {α : ℕ → ℂ} {W : ℤ → ℝ}
    {e : ℕ → ℝ → ℝ} {U : ℕ → ℝ → GridArray → IntegerSequence}
    (hθ : 0 < θ) (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hAB : A ≤ B)
    (hwidth : 1 + bandWidth t ≤ 2)
    (hb : bandLaw t P band ν) (hα : ∀ p ∈ band, ‖α p‖ ≤ 1)
    (hW : ∀ n > 0, 0 ≤ W n)
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hU : ∀ j, 1 ≤ j → j ≤ s + 1 →
      IsExchangeSelection F (locationRange (levelScale Y P (j + 1)) (A / 4) (B * 4))
        (window θ) band ν W (e j) (U j))
    (he : ∀ j, 1 ≤ j → j ≤ s + 1 →
      (∫ z in locationRange (levelScale Y P (j + 1)) (A / 4) (B * 4),
        e j z ∂locationMeasure) ≤ ε)
    (hcon : ∀ j, 1 ≤ j → j ≤ s + 1 → ∀ a, cost a ≤ K →
      (∀ term ∈ a, isUnitTest F θ Y P j A B term.2) →
      expressionNorm θ W (downExpression band ν α a) ^ 2 ≤ expressionNorm θ W a ^ 2 + ρ) :
    let D := downExpression band ν α
    let V := upExpression Y P A B U α
    let ip := expressionPairing θ W
    let norm := expressionNorm θ W
    let test := fun j (a : Expression) =>
      cost a ≤ K ∧ ∀ term ∈ a, isUnitTest F θ Y P j A B term.2
    let δ := 2 * K ^ 2 * ε + ρ + Real.sqrt (8 * K ^ 2 * ε)
    ∀ j, 1 ≤ j → j ≤ s + 1 → ∀ a, test j a →
      (∀ c, test (j + 1) c → ‖ip a (D c) - ip (V j a) c‖ ≤ δ) ∧
      (∀ b, test j b → ‖ip (D a) (D b) - ip (V j a) (V j b)‖ ≤ δ) ∧
      norm (D a) ^ 2 ≤ norm a ^ 2 + δ ∧
      norm (V j a) ^ 2 ≤ norm a ^ 2 + δ ∧
      (2 ≤ j → sampleNorm θ W (evaluate (V (j - 1) (D a)) - evaluate (D (V j a))) ≤ δ) := by
  intro D V ip norm test δ
  let wide := fun j (a : Expression) =>
    cost a ≤ K ∧ ∀ x ∈ a, isUnitTest F θ Y P j (A / 2) (B * 2) x.2
  have hB : 0 < B := hA.trans_le hAB
  have hr : 0 < 1 + bandWidth t := by unfold bandWidth; positivity
  have hnarrow j a (ha : test j a) : wide j a :=
    ⟨ha.1, fun x hx => unit_enlarge hY hP (by linarith) (by linarith) (ha.2 x hx)⟩
  let E := fun j => locationRange (levelScale Y P (j + 1)) (A / 4) (B * 4)
  have hEs (j : ℕ) : MeasurableSet (E j) := measurableSet_Icc
  have hEp (j : ℕ) : E j ⊆ Set.Ioi 0 := fun _ hy =>
    (mul_pos (by positivity : 0 < A / 4) (level_positive hY hP _)).trans_le hy.1
  have hup j (hj : 1 ≤ j) (hs : j ≤ s + 1) a (ha : test j a) :
      cost (V j a) ≤ K ∧ ∀ x ∈ V j a,
        isUnitTest F θ Y P (j + 1) A (B * (1 + bandWidth t)) x.2 := by
    refine ⟨(costTermwise _ _).trans_le ha.1, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact unitUp F t θ Y P A B j (E j) band ν α W (e j) (U j) y.2
      hY hP hA hj hb hα (hEs j) (hEp j) (hU j hj hs) (ha.2 y hy)
  have hadj j (hj : 1 ≤ j) (hs : j ≤ s + 1) a c (ha : wide j a) (hc : wide (j + 1) c) :
      ‖ip a (D c) - ip (V j a) c‖ ≤ K ^ 2 * ε := by
    have hmul := mul_le_mul ha.1 hc.1 (cost_nonneg c) ((cost_nonneg a).trans ha.1)
    have hmean := he j hj hs
    have h := (expression_exchange_bounds hF unitUp hθ hY hP
      (A := A / 2) (B := B * 2) (by positivity) hj hb hα (by positivity)
      (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hwidth hB.le])
      (hU j hj hs)).1 a c ha.2 hc.2
    apply h.trans
    rw [pow_two]
    exact mul_le_mul hmul hmean
      (integral_nonneg fun z => (hU j hj hs).1 z) (mul_nonneg
        ((cost_nonneg a).trans ha.1) ((cost_nonneg a).trans ha.1))
  have hnorm j (hj : 1 ≤ j) (hs : j ≤ s + 1) a b (ha : wide j a) (hb' : wide j b) :
      ‖ip (D a) (D b) - ip (V j a) (V j b)‖ ≤ 2 * K ^ 2 * ε := by
    have hmul := mul_le_mul ha.1 hb'.1 (cost_nonneg b) ((cost_nonneg a).trans ha.1)
    have hmean := he j hj hs
    have h := (expression_exchange_bounds hF unitUp hθ hY hP
      (A := A / 2) (B := B * 2) (by positivity) hj hb hα (by positivity)
      (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hwidth hB.le])
      (hU j hj hs)).2 a b ha.2 hb'.2
    apply h.trans
    calc
      _ ≤ (K * K) * (2 * ε) := mul_le_mul hmul (by linarith)
        (mul_nonneg zero_le_two (integral_nonneg fun z => (hU j hj hs).1 z))
        (mul_nonneg ((cost_nonneg a).trans ha.1) ((cost_nonneg a).trans ha.1))
      _ = _ := by ring
  have hwideDown (j : ℕ) (hj : 1 ≤ j) (a : Expression)
      (ha : cost a ≤ K ∧ ∀ x ∈ a, isUnitTest F θ Y P (j + 1) A (B * (1 + bandWidth t)) x.2) :
      wide j (D a) := by
    refine ⟨(costTermwise _ _).trans_le ha.1, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    apply unit_enlarge hY hP (A := A / (1 + bandWidth t)) (B := B * (1 + bandWidth t))
    · exact div_le_div_of_nonneg_left hA.le hr hwidth
    · exact mul_le_mul_of_nonneg_left hwidth hB.le
    · exact Down.unitDown F t θ Y P A _ j band ν α y.2 hY hP hA hj hb hα (ha.2 y hy)
  intro j hj hs a ha
  have hsq : 0 ≤ K ^ 2 * ε := mul_nonneg (sq_nonneg _) hε
  have hδ : 2 * K ^ 2 * ε + ρ ≤ δ :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hscalar : 2 * K ^ 2 * ε ≤ δ := (le_add_of_nonneg_right hρ).trans hδ
  refine ⟨fun c hc => (hadj j hj hs a c (hnarrow j a ha) (hnarrow _ c hc)).trans
    ((by linarith : K ^ 2 * ε ≤ 2 * K ^ 2 * ε).trans hscalar),
    fun b hb' => (hnorm j hj hs a b (hnarrow _ _ ha) (hnarrow _ _ hb')).trans hscalar,
    (hcon j hj hs a ha.1 ha.2).trans (by linarith), ?_, ?_⟩
  · have h₁ := hnorm j hj hs a a (hnarrow _ _ ha) (hnarrow _ _ ha)
    have h₂ := Complex.re_le_norm (-(ip (D a) (D a) - ip (V j a) (V j a)))
    simp only [Complex.neg_re, Complex.sub_re, norm_neg] at h₂
    have h₃ := hcon j hj hs a ha.1 ha.2
    change ‖pairing θ W (evaluate (D a)) (evaluate (D a)) -
      pairing θ W (evaluate (V j a)) (evaluate (V j a))‖ ≤ _ at h₁
    change expressionNorm θ W (D a) ^ 2 ≤ _ at h₃
    dsimp [ip, norm, expressionNorm, expressionPairing] at h₂ h₃ ⊢
    simp only [square_norm hθ hW] at h₃ ⊢
    linarith
  · intro hj₂
    let j' := j - 1
    have hj' : 1 ≤ j' := by dsimp [j']; omega
    have hs' : j' ≤ s + 1 := by dsimp [j']; omega
    have hj'eq : j' + 1 = j := by dsimp [j']; omega
    have hDsharp x (hx : x ∈ D a) : isUnitTest F θ Y P j' (A / 2) B x.2 := by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      apply unit_enlarge hY hP (div_le_div_of_nonneg_left hA.le hr hwidth) le_rfl
      apply Down.unitDown F t θ Y P A B j' band ν α y.2 hY hP hA hj' hb hα
      rw [hj'eq]
      exact ha.2 y hy
    have hDwide : wide j' (D a) :=
      ⟨(costTermwise _ _).trans_le ha.1, fun x hx => unit_enlarge hY hP le_rfl
        (by linarith) (hDsharp x hx)⟩
    have hVwide : wide (j + 1) (V j a) :=
      ⟨(hup j hj hs a ha).1, fun x hx => unit_enlarge hY hP (by linarith)
        (mul_le_mul_of_nonneg_left hwidth hB.le) ((hup j hj hs a ha).2 x hx)⟩
    have hDUwide : wide j (D (V j a)) := hwideDown j hj _ (hup j hj hs a ha)
    have hUDwide : wide j (V j' (D a)) := by
      refine ⟨(costTermwise _ _).trans_le hDwide.1, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [← hj'eq]
      exact unit_enlarge hY hP le_rfl (mul_le_mul_of_nonneg_left hwidth hB.le)
        (unitUp F t θ Y P _ _ j' (E j') band ν α W (e j') (U j') y.2
          hY hP (by positivity) hj' hb hα (hEs j') (hEp j') (hU j' hj' hs') (hDsharp y hy))
    have htest b (hb' : wide j b) :
        ‖ip (V j' (D a)) b - ip (D (V j a)) b‖ ≤ 4 * K ^ 2 * ε := by
      have h₁ := hadj j' hj' hs' (D a) b hDwide (by rw [hj'eq]; exact hb')
      have h₂ := hnorm j hj hs a b (hnarrow _ _ ha) hb'
      have h₃ := hadj j hj hs b (V j a) hb' hVwide
      rw [norm_sub_rev] at h₁
      change ‖pairing θ W _ _ - pairing θ W _ _‖ ≤ _ at h₃
      rw [pair_swap_error, norm_sub_rev] at h₃
      have htriangle (u v w z : ℂ) : ‖u - z‖ ≤ ‖u - v‖ + ‖v - w‖ + ‖w - z‖ := by
        calc
          _ = ‖(u - v + (v - w)) + (w - z)‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      exact (htriangle _ (ip (D a) (D b)) (ip (V j a) (V j b)) _).trans
        (by change ‖_‖ + ‖_‖ + ‖ip (V j a) (V j b) - ip (D (V j a)) b‖ ≤ _
            change ‖ip (V j a) (V j b) - ip (D (V j a)) b‖ ≤ _ at h₃
            linarith)
    have hbounded b (hb' : wide j b) : BoundedSamples θ (evaluate b) :=
      bounded_evaluate b fun x hx => unit_boundedSamples hF hY hP (by positivity) (hb'.2 x hx)
    have hfin := commutator_of_pairings hθ
      (hbounded _ hUDwide) (hbounded _ hDUwide) (htest _ hUDwide) (htest _ hDUwide)
    refine hfin.trans ?_
    rw [show 2 * (4 * K ^ 2 * ε) = 8 * K ^ 2 * ε by ring]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K)) hε) hρ)


open private numeratorSup numerator_bdd testSup_eq aemeasurable_testSup
  location_measure_le localWeight_nonneg exp_mul_neg_exp_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights

private def samplePair (I : ShortInterval) (W : ℤ → ℝ) (a b : IntervalSample I) : ℂ :=
  (∑ n : {n // n ∈ I.integers}, (W n : ℂ) * (a n * conjugate (b n))) / (I.length : ℂ)

private theorem samplePair_eq (I : ShortInterval) (W : ℤ → ℝ) (a b : IntegerSequence) :
    samplePair I W (sampleOn I a) (sampleOn I b) = I.average (fun n => a n * conjugate (b n)) W := by
  unfold samplePair ShortInterval.average
  congr 1
  change (∑ n ∈ I.integers.attach, (W n : ℂ) * (a n * conjugate (b n))) = _
  exact Finset.sum_attach I.integers (fun n : ℤ => (W n : ℂ) * (a n * conjugate (b n)))

private theorem hull_pair_bound {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ} {I : ShortInterval}
    (W : ℤ → ℝ) (L : ℝ) {a b : IntervalSample I}
    (ha : a ∈ AtomSpec.closedAtomHull F I) (hb : b ∈ AtomSpec.closedAtomHull F I)
    (hatom : ∀ x ∈ AtomSpec.atomSet F I, ∀ y ∈ AtomSpec.atomSet F I,
      ‖samplePair I W x y‖ ≤ L) :
    ‖samplePair I W a b‖ ≤ L := by
  have hsym (x y : IntervalSample I) : ‖samplePair I W x y‖ = ‖samplePair I W y x‖ := by
    suffices h : (starRingEnd ℂ) (samplePair I W x y) = samplePair I W y x by
      rw [← h, Complex.norm_conj]
    simp only [samplePair, map_div₀, map_sum, map_mul, conjugate, ← starRingEnd_apply,
      Complex.conj_ofReal, Complex.conj_conj]
    congr 1
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hl (y : IntervalSample I) (hy : ∀ x ∈ AtomSpec.atomSet F I, ‖samplePair I W x y‖ ≤ L) :
      ∀ x ∈ AtomSpec.closedAtomHull F I, ‖samplePair I W x y‖ ≤ L := by
    let T : IntervalSample I →ₗ[ℝ] ℂ :=
      { toFun := fun x => samplePair I W x y
        map_add' := fun x z => by
          simp [samplePair, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, add_div]
        map_smul' := fun r x => by
          simp [samplePair, Pi.smul_apply, Complex.real_smul, mul_left_comm, mul_assoc]
          rw [← mul_div_assoc, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun n _ => by ring }
    have hT : Continuous T := by
      change Continuous (fun x : IntervalSample I => samplePair I W x y)
      unfold samplePair
      fun_prop
    have h : AtomSpec.atomSet F I ⊆ T ⁻¹' Metric.closedBall 0 L := by
      intro x hx
      exact mem_closedBall_zero_iff.mpr (hy x hx)
    exact fun x hx => mem_closedBall_zero_iff.mp
      (closure_minimal (convexHull_min h ((convex_closedBall (0 : ℂ) L).linear_preimage T))
        (Metric.isClosed_closedBall.preimage hT) hx)
  apply hl b _ a ha
  intro x hx
  rw [hsym]
  exact hl x (fun y hy => (hsym y x).le.trans (hatom x hx y hy)) b hb

private abbrev ProductTests (k : ℕ) (t : ℝ) : Set IntegerSequence :=
  {B | LocalWeightsSpec.IsProductTestAt.{0,0} 2 k t 1 B}

private theorem product_tests_bounded {k : ℕ} {t : ℝ} :
    ∀ B ∈ ProductTests k t, OneBoundedOnIntegers B := by
  intro B hB
  obtain ⟨c, f, hc, hf, h⟩ := hB
  intro n
  rw [h, norm_mul, norm_prod]
  exact (mul_le_of_le_one_left (by positivity) hc).trans
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      Controlled.test_oneBounded k _ _ _ _ (hf i) n))

private theorem atom_weight_test {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {basis : AdaptedIntegralBasis M d} (hF : AtomSpec.IsFixedObservable basis F)
    {t : ℝ} (hd : (d : ℝ) ≤ t) (hH : basis.structureConstantsHeightAtMost (Real.exp t))
    (hL : basis.lipschitzNorm F ≤ Real.exp t) (I : ShortInterval) (hI : 0 < I.length)
    (W : ℤ → ℝ) (a b : IntegerSequence)
    (ha : sampleOn I a ∈ AtomSpec.closedAtomHull F I)
    (hb : sampleOn I b ∈ AtomSpec.closedAtomHull F I) :
    ‖I.average (fun n => a n * conjugate (b n)) W‖ ≤
      LocalWeightsSpec.testSup (ProductTests k t) I (fun n => (W n : ℂ)) := by
  let T := ProductTests k t
  let f : IntegerSequence := fun n => (W n : ℂ)
  have hs := numerator_bdd T f I.integers product_tests_bounded
  have hpos : 0 ≤ LocalWeightsSpec.testSup T I f := by
    rw [testSup_eq _ _ _ product_tests_bounded hI]
    exact div_nonneg (le_csSup hs (Set.mem_insert _ _)) hI.le
  rw [← samplePair_eq]
  apply hull_pair_bound W _ ha hb
  intro x hx y hy
  rcases hx with hx | ⟨c, g, hc, rfl⟩
  · have : x = 0 := hx
    subst x
    simpa [samplePair, conjugate] using hpos
  rcases hy with hy | ⟨c', g', hc', rfl⟩
  · have : y = 0 := hy
    subst y
    simpa [samplePair, conjugate] using hpos
  have hB (g : M.AdaptedPolynomial) :
      ControlledSpec.IsTestAt.{0,0} k t 1 (AtomSpec.nilsequence F g) := by
    refine ⟨G, k, le_rfl, M, d, basis, F, ?_, ?_, ?_, hF.2.1, hF.2.2, g, rfl⟩
    · simpa using hd
    · simpa using hH
    · simpa using hL
  let f₁ := AtomSpec.nilsequence F g
  let f₂ : IntegerSequence := fun n => conjugate (AtomSpec.nilsequence F g' n)
  let p : IntegerSequence := fun n => (c * conjugate c') * (f₁ n * f₂ n)
  have hp : p ∈ T := by
    have hB' : ControlledSpec.IsTestAt.{0,0} k t 1 f₂ :=
      Controlled.test_conjugate k _ _ _ _ (hB g')
    refine ⟨c * conjugate c', ![f₁, f₂], ?_, ?_, ?_⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (by simpa [conjugate] using hc')
    · intro i
      fin_cases i
      · exact hB g
      · exact hB'
    · intro n
      simp [p, Fin.prod_univ_two]
  have hBp : ‖I.average (fun n => f n * p n)‖ ≤ LocalWeightsSpec.testSup T I f := by
    rw [testSup_eq _ _ _ product_tests_bounded hI]
    simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hI.le]
    exact div_le_div_of_nonneg_right (le_csSup hs (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)) hI.le
  rw [samplePair_eq]
  have heq : I.average
      (fun n => (c * AtomSpec.nilsequence F g n) * conjugate (c' * AtomSpec.nilsequence F g' n)) W =
      I.average (fun n => f n * p n) := by
    unfold ShortInterval.average
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    simp only [f, p, f₁, f₂, conjugate, star_mul', Complex.ofReal_one, one_mul]
    ring
  exact heq ▸ hBp


private abbrev weightError (k : ℕ) (t θ : ℝ) (s : Finset ℕ) (ν : ℕ → ℝ)
    (old : Option (Finset ℕ × (ℕ → ℝ))) (kind : WeightKind) (z : ℝ) : ℝ :=
  LocalWeightsSpec.testSup (ProductTests k t) (window θ z)
    (LocalWeightsSpec.centered kind s ν old)

private theorem testSup_window_integrable (T : Set IntegerSequence) (f : IntegerSequence)
    (ht : ∀ B ∈ T, OneBoundedOnIntegers B) {Y A B θ : ℝ}
    (hY : 0 < Y) (hA : 0 < A) (hAB : A < B) (hθ : 0 < θ) :
    IntegrableOn (fun z => LocalWeightsSpec.testSup T (window θ z) f)
      (locationRange Y A B) locationMeasure := by
  let E := locationRange Y A B
  have hE : MeasurableSet E := measurableSet_Icc
  have hpos z (hz : z ∈ E) : 0 < z := (mul_pos hA hY).trans_le hz.1
  let S := Finset.Icc (0 : ℤ) ⌊B * Y + θ * (B * Y)⌋
  let L := θ * (A * Y)
  have hL : 0 < L := mul_pos hθ (mul_pos hA hY)
  have hlen z (hz : z ∈ E) : L ≤ (window θ z).length :=
    mul_le_mul_of_nonneg_left hz.1 hθ.le
  have hm := aemeasurable_testSup T f ht (fun z => θ * z) (by fun_prop) E hE
    (fun z hz => hL.trans_le (hlen z hz))
  have hfin := (location_measure_le A B Y hA hY E hE subset_rfl hAB).trans_lt ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (locationMeasure.restrict E) := ⟨by simpa using hfin⟩
  apply Integrable.of_bound hm.aestronglyMeasurable ((∑ n ∈ S, ‖f n‖) / L)
  apply ae_restrict_of_forall_mem hE
  intro z hz
  let I := window θ z
  have hI : 0 < I.length := hL.trans_le (hlen z hz)
  have hsub : I.integers ⊆ S := by
    intro n hn
    have hn' := (mem_integers I n).1 hn
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast ((hpos z hz).trans hn'.1).le,
      Int.le_floor.mpr (hn'.2.trans
        (add_le_add hz.2 (mul_le_mul_of_nonneg_left hz.2 hθ.le)))⟩
  change ‖LocalWeightsSpec.testSup T I f‖ ≤ _
  have hnum : 0 ≤ numeratorSup T f I.integers :=
    le_csSup (numerator_bdd T f I.integers ht) (Set.mem_insert _ _)
  rw [testSup_eq _ _ _ ht hI, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hI.le)]
  refine (div_le_div_of_nonneg_right ?_ hI.le).trans
    (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) hL (hlen z hz))
  apply csSup_le (Set.insert_nonempty _ _)
  rintro x (rfl | ⟨c, hc, rfl⟩)
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ =>
      norm_mul (f n) (c n) ▸ mul_le_of_le_one_right (norm_nonneg _) (ht c hc n))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)))

private theorem unit_weight_removal {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {basis : AdaptedIntegralBasis M d} (hF : AtomSpec.IsFixedObservable basis F)
    {t θ Y P A B : ℝ} {j : ℕ} {s : Finset ℕ} {ν : ℕ → ℝ}
    {old : Option (Finset ℕ × (ℕ → ℝ))} {a b : Representative}
    (hd : (d : ℝ) ≤ t) (hH : basis.structureConstantsHeightAtMost (Real.exp t))
    (hL : basis.lipschitzNorm F ≤ Real.exp t) (hθ : 0 < θ)
    (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hAB : A < B)
    (ha : isUnitTest F θ Y P j A B a) (hb : isUnitTest F θ Y P j A B b) :
    let W := previousGridWeight old
    let E := locationRange (levelScale Y P j) A B
    ‖pairing θ (fun n => W n * currentWeight s ν n.toNat) a b - pairing θ W a b‖ ≤
      ((∫ z in E, weightError k t θ s ν old .product z ∂locationMeasure) +
        ∫ z in E, weightError k t θ s ν old .previous z ∂locationMeasure) := by
  intro W E
  let W' : ℤ → ℝ := fun n => W n * currentWeight s ν n.toNat
  have hE : MeasurableSet E := measurableSet_Icc
  have hZ := level_positive hY hP j
  have hEp : E ⊆ Set.Ioi 0 := fun _ hy => (mul_pos hA hZ).trans_le hy.1
  have hsub : locationMeasure.restrict E ≤ positiveLocations := Measure.restrict_mono hEp le_rfl
  have ha' := unit_boundedSamples hF hY hP hA ha
  have hb' := unit_boundedSamples hF hY hP hA hb
  have hz (W₀ : ℤ → ℝ) (z : ℝ) (hz : z ∉ E) : pairingIntegrand θ W₀ a b z = 0 := by
    unfold pairingIntegrand ShortInterval.average
    rw [Finset.sum_eq_zero (fun n hn => by simp [ha.2.1 z hz n hn]), zero_div]
  change ‖pairing θ W' a b - pairing θ W a b‖ ≤ _
  rw [Down.pairingRestrict θ W' a b E hE hEp (fun z _ => hz W' z),
    Down.pairingRestrict θ W a b E hE hEp (fun z _ => hz W z)]
  have hInt (kind : WeightKind) :
      IntegrableOn (weightError k t θ s ν old kind) E locationMeasure :=
    testSup_window_integrable _ _ product_tests_bounded hZ hA hAB hθ
  rw [← integral_add (hInt .product) (hInt .previous)]
  apply integral_error hE ((ha'.pair_integrable hb' hθ).mono_measure hsub)
    ((ha'.pair_integrable hb' hθ).mono_measure hsub) ((hInt .product).add (hInt .previous))
  intro z hz'
  let I := window θ z
  let f := fun n => a z n * conjugate (b z n)
  let W₁ : ℤ → ℝ := fun n => localWeight .product s ν old n.toNat - 1
  let W₂ : ℤ → ℝ := fun n => localWeight .previous s ν old n.toNat - 1
  have hI : 0 < I.length := mul_pos hθ (hEp hz')
  have heq : pairingIntegrand θ W' a b z - pairingIntegrand θ W a b z =
      I.average f W₁ - I.average f W₂ := by
    simp only [pairingIntegrand, ShortInterval.average, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : 0 ≤ n := by exact_mod_cast ((hEp hz').trans ((mem_integers I n).1 hn).1).le
    have habs : n.natAbs = n.toNat := by omega
    simp only [f, W, W', W₁, W₂, localWeight, previousGridWeight, habs,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · change ‖I.average f W₁‖ ≤ LocalWeightsSpec.testSup (ProductTests k t) I
      (LocalWeightsSpec.centered .product s ν old)
    have hcenter : (fun n => (W₁ n : ℂ)) = LocalWeightsSpec.centered .product s ν old := by
      funext n
      simp [W₁, LocalWeightsSpec.centered]
    rw [← hcenter]
    exact atom_weight_test hF hd hH hL I hI W₁ (a z) (b z)
      (ha.2.2 z (hEp hz')) (hb.2.2 z (hEp hz'))
  · change ‖I.average f W₂‖ ≤ LocalWeightsSpec.testSup (ProductTests k t) I
      (LocalWeightsSpec.centered .previous s ν old)
    have hcenter : (fun n => (W₂ n : ℂ)) = LocalWeightsSpec.centered .previous s ν old := by
      funext n
      simp [W₂, LocalWeightsSpec.centered]
    rw [← hcenter]
    exact atom_weight_test hF hd hH hL I hI W₂ (a z) (b z)
      (ha.2.2 z (hEp hz')) (hb.2.2 z (hEp hz'))

private theorem negligible_add {ι : Type*} {l : Filter ι} {t f g : ι → ℝ}
    (hf : Negligible l t f) (hg : Negligible l t g) :
    Negligible l t (fun i => f i + g i) := by
  intro q hq
  obtain ⟨K, hK, h₁⟩ := hf q hq
  obtain ⟨L, hL, h₂⟩ := hg q hq
  refine ⟨K + L, add_pos hK hL, ?_⟩
  filter_upwards [h₁, h₂] with i hi hi'
  exact (abs_add_le _ _).trans ((add_le_add hi hi').trans_eq (by ring))

private theorem negligible_sum {ι β : Type*} {l : Filter ι} {t : ι → ℝ}
    (s : Finset β) (f : β → ι → ℝ) (hf : ∀ j ∈ s, Negligible l t (f j)) :
    Negligible l t (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro q hq; exact ⟨1, one_pos, Eventually.of_forall fun i => by simpa using (Real.exp_pos (-(t i ^ q))).le⟩
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs] using negligible_add
      (hf j (Finset.mem_insert_self _ _)) (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem negligible_scale {ι : Type*} {l : Filter ι} {t f : ι → ℝ}
    (ht : Tendsto t l atTop) (hf : Negligible l t f) {C L : ℝ} (hL : 0 < L) :
    Negligible l t (fun i => L * Real.exp (C * wordBudget (t i)) * f i) := by
  intro q hq
  obtain ⟨K, hK, h⟩ := hf (q + 2) (by linarith)
  refine ⟨L * K, mul_pos hL hK, ?_⟩
  have hT := (tendsto_rpow_atTop (show 0 < (7 / 8 : ℝ) by norm_num)).comp ht
  filter_upwards [h, ht.eventually_ge_atTop 2, hT.eventually_ge_atTop C] with i hi ht₂ hC'
  change C ≤ t i ^ (7 / 8 : ℝ) at hC'
  have hti : 0 < t i := by linarith
  have hw : (wordBudget (t i) : ℝ) ≤ t i ^ (1 / 8 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hti.le _)
  have hprod : C * wordBudget (t i) ≤ t i := calc
    _ ≤ t i ^ (7 / 8 : ℝ) * t i ^ (1 / 8 : ℝ) :=
      mul_le_mul hC' hw (Nat.cast_nonneg _) (Real.rpow_nonneg hti.le _)
    _ = _ := by rw [← Real.rpow_add hti]; norm_num
  rw [abs_mul, abs_of_nonneg (mul_nonneg hL.le (Real.exp_pos _).le)]
  calc
    _ ≤ L * Real.exp (C * wordBudget (t i)) * (K * Real.exp (-(t i ^ (q + 2)))) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ (L * K) * (Real.exp (t i) * Real.exp (-(t i ^ (q + 2)))) := by
      rw [show L * Real.exp (C * wordBudget (t i)) * (K * Real.exp (-(t i ^ (q + 2)))) =
        (L * K) * (Real.exp (C * wordBudget (t i)) * Real.exp (-(t i ^ (q + 2)))) by ring]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one, show q + 1 + 1 = q + 2 by ring] using
        exp_mul_neg_exp_le ht₂ hq.le (show 0 ≤ (1 : ℝ) by norm_num)) (mul_nonneg hL.le hK.le)

private theorem negligible_root {ι : Type*} {l : Filter ι} {t f : ι → ℝ}
    (ht : Tendsto t l atTop) (hf : Negligible l t f) :
    Negligible l t (fun i => Real.sqrt (f i)) := by
  intro q hq
  obtain ⟨K, hK, h⟩ := hf (q + 1) (by linarith)
  refine ⟨Real.sqrt K, Real.sqrt_pos_of_pos hK, ?_⟩
  filter_upwards [h, ht.eventually_ge_atTop 2] with i hi ht₂
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_sqrt ((le_abs_self _).trans hi)).trans
  rw [Real.sqrt_mul hK.le, Real.sqrt_eq_rpow (Real.exp _),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp, Real.rpow_add (by linarith : 0 < t i), Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left ht₂ (Real.rpow_nonneg (by linarith : 0 ≤ t i) q)]

private theorem fixed_test_bounds {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    (basis : AdaptedIntegralBasis M d) (ht : Tendsto t l atTop) :
    ∀ᶠ i in l, (d : ℝ) ≤ t i ∧ basis.structureConstantsHeightAtMost (Real.exp (t i)) ∧
      basis.lipschitzNorm F ≤ Real.exp (t i) := by
  classical
  let q (i j a : Fin d) := (Basis.rationalBrackets basis i j a).choose
  let H : ℕ := ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, rationalHeight (q i j a)
  have hH (i j a : Fin d) : rationalHeight (q i j a) ≤ H := by
    exact (Finset.single_le_sum (fun a' _ => Nat.zero_le (rationalHeight (q i j a'))) (Finset.mem_univ a)).trans
      ((Finset.single_le_sum (fun j' _ => Nat.zero_le (∑ a', rationalHeight (q i j' a'))) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Nat.zero_le (∑ j', ∑ a', rationalHeight (q i' j' a'))) (Finset.mem_univ i)))
  have hExp := Real.tendsto_exp_atTop.comp ht
  filter_upwards [ht.eventually_ge_atTop (d : ℝ), hExp.eventually_ge_atTop (H : ℝ),
    hExp.eventually_ge_atTop (basis.lipschitzNorm F)] with i hi hh hL
  exact ⟨hi, fun a b c => ⟨q a b c, (Basis.rationalBrackets basis a b c).choose_spec,
    (by exact_mod_cast hH a b c : (rationalHeight (q a b c) : ℝ) ≤ H).trans hh⟩, hL⟩


open private log_P_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private def levelWeightMean (k : ℕ) (t h Y P A B : ℝ) (s : Finset ℕ) (ν : ℕ → ℝ)
    (old : Option (Finset ℕ × (ℕ → ℝ))) (j : ℕ) (kind : WeightKind) : ℝ :=
  ∫ z in locationRange (levelScale Y P j) A B,
    weightError k t (h / Y) s ν old kind z ∂locationMeasure

private theorem weightMean_nonneg (k : ℕ) {t h Y P A B : ℝ} (hh : 0 < h)
    (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A)
    (s : Finset ℕ) (ν : ℕ → ℝ) (old : Option (Finset ℕ × (ℕ → ℝ)))
    (j : ℕ) (kind : WeightKind) :
    0 ≤ levelWeightMean k t h Y P A B s ν old j kind := by
  apply setIntegral_nonneg measurableSet_Icc
  intro z hz
  have hz' : 0 < z := (mul_pos hA (level_positive hY hP j)).trans_le hz.1
  have hl : 0 < (window (h / Y) z).length := mul_pos (div_pos hh hY) hz'
  rw [weightError, testSup_eq _ _ _ product_tests_bounded hl]
  exact div_nonneg (le_csSup (numerator_bdd _ _ _ product_tests_bounded) (Set.mem_insert _ _)) hl.le

private theorem negligible_weightMean {ι : Type*} (l : Filter ι) (t h P X R Y : ι → ℝ)
    (band old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (hScale : LocalScale l t h P X band ν)
    (hOld : useOld = true → PreviousPrimeBand l t h R old μ)
    (hY : ∀ᶠ i in l, 0 < Y i)
    (hYX : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      X i * Real.log (X i) ^ (-C) ≤ Y i ∧ Y i ≤ X i * Real.log (X i) ^ C)
    (k j : ℕ) (hj : 1 ≤ j) (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) (kind : WeightKind) :
    Negligible l t (fun i => levelWeightMean k (t i) (h i) (Y i) (P i) A B (band i)
      (ν i) (oldLaw useOld old μ i) j kind) := by
  have hSc := hScale.2.choose_spec.2
  have hPos : ∀ᶠ i in l, 0 < h i ∧ 0 < Y i ∧ 1 ≤ P i ∧ 1 < X i ∧
      P i ≤ (Real.log (X i)) ^ (1 / 5 : ℝ) := by
    filter_upwards [hScale.1.2.1, hSc, hY] with i hp hx hy
    exact ⟨zero_lt_one.trans hp.1, hy, hp.2.le, hx.1, hx.2.1⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let Z := fun i => levelScale (Y i) (P i) (j + 1)
  have hZX : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      X i * Real.log (X i) ^ (-C) ≤ Z i ∧ Z i ≤ X i * Real.log (X i) ^ C := by
    cases j with
    | zero => simpa [Z, levelScale] using hYX
    | succ j =>
      have hreg := (Down.fullWindowRegime l h Y P X A (B + 1) (j + 2) (j + 1)
        hA (by linarith) (by omega) (by omega) (by omega) hPos hYX).1
      obtain ⟨_, _, _, _, _, C, _, _, hC, he⟩ := hreg
      exact ⟨C, hC, he.mono (fun _ hi => ⟨hi.2.2.1, hi.2.2.2.1⟩)⟩
  obtain ⟨C, hC, hZX⟩ := hZX
  intro q hq
  obtain ⟨K, hK, he⟩ := LocalWeights.controlledProducts.{0,0,_} 2 l t h P X R Z band old ν μ useOld
    hScale hOld kind k 1 one_pos A (B + 1) A C (j + 2 : ℝ) hA (by linarith) hA hC hZX q hq
  have hB : 0 < B := hA.trans_le hAB
  have hPbig : ∀ᶠ i in l, B + 1 ≤ P i := by
    filter_upwards [(log_P_tendsto hScale.1).eventually_ge_atTop (Real.log (B + 1)), hScale.1.2.1]
      with i hbig hhp
    exact (Real.log_le_log_iff (by linarith : 0 < B + 1) (zero_lt_one.trans hhp.2)).mp hbig
  have hhP : ∀ᶠ i in l, h i ≤ P i := by
    filter_upwards [(tendsto_order.mp (Quant.comparison_length l t h P hScale.1)).2 1 one_pos,
      hScale.1.2.1] with i hi hp
    exact (div_le_iff₀ (zero_lt_one.trans hp.2)).mp hi.le |>.trans_eq (one_mul _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [he, hPos, hPbig, hhP] with i hi hpos hBi hhi
  have hp : 0 < P i := zero_lt_one.trans_le hpos.2.2.1
  let E := locationRange (Z i) A B
  have hesub : E ⊆ locationRange (Z i) A (B + 1) :=
    fun _ hz => ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_right (by linarith)
      (level_positive hpos.2.1 hp _).le)⟩
  have hv : LocalWeightsSpec.WindowLength (Z i) A (B + 1) (A * h i)
      (P i ^ (j + 2 : ℝ)) (fun z => (h i / Y i) * z) := by
    refine ⟨fun z hz => ?_, Or.inr ⟨h i / Y i, (div_pos hpos.1 hpos.2.1).le, fun _ _ => rfl⟩⟩
    have hmin : A * h i ≤ A * (h i * P i ^ j) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hpos.1.le
        (one_le_pow₀ hpos.2.2.1)) hA.le
    have hu : (B + 1) * (h i * P i ^ j) ≤ P i ^ (j + 2 : ℝ) := calc
      _ = ((B + 1) * h i) * P i ^ j := by ring
      _ ≤ (P i * P i) * P i ^ j := mul_le_mul_of_nonneg_right
        (mul_le_mul hBi hhi hpos.1.le hp.le) (pow_nonneg hp.le _)
      _ = _ := by
        rw [show (j : ℝ) + 2 = ((j + 2 : ℕ) : ℝ) by simp, Real.rpow_natCast, pow_add]
        ring
    have h := Down.lengthBounds (h i) (Y i) (P i) A (B + 1) j hpos.1 hpos.2.1 hp z hz
    exact ⟨hmin.trans h.2.1, h.2.2.trans hu⟩
  have hm := hi E (fun z => (h i / Y i) * z) (ProductTests k (t i))
    measurableSet_Icc hesub hv (fun _ hB => hB)
  rw [abs_of_nonneg (weightMean_nonneg k hpos.1 hpos.2.1 hp hA _ _ _ _ _)]
  exact hm


private theorem down_contraction {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {basis : AdaptedIntegralBasis M d} (hF : AtomSpec.IsFixedObservable basis F)
    {t θ Y P A B : ℝ} {j : ℕ} {s : Finset ℕ} {ν : ℕ → ℝ} {α : ℕ → ℂ}
    {old : Option (Finset ℕ × (ℕ → ℝ))} {a : Expression}
    (hd : (d : ℝ) ≤ t) (hH : basis.structureConstantsHeightAtMost (Real.exp t))
    (hL : basis.lipschitzNorm F ≤ Real.exp t) (hθ : 0 < θ)
    (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A) (hAB : A < B)
    (hb : bandLaw t P s ν) (hα : ∀ p ∈ s, ‖α p‖ ≤ 1)
    (hW : ∀ n > 0, 0 ≤ previousGridWeight old n)
    (hinv : ∀ p ∈ s, ∀ n : ℤ, previousGridWeight old ((p : ℤ) * n) = previousGridWeight old n)
    (ha : ∀ x ∈ a, isUnitTest F θ Y P j A B x.2) :
    let W := previousGridWeight old
    let E := locationRange (levelScale Y P j) A B
    let e := (∫ z in E, weightError k t θ s ν old .product z ∂locationMeasure) +
      ∫ z in E, weightError k t θ s ν old .previous z ∂locationMeasure
    expressionNorm θ W (downExpression s ν α a) ^ 2 ≤ expressionNorm θ W a ^ 2 + cost a ^ 2 * e := by
  intro W E e
  let W' : ℤ → ℝ := fun n => W n * currentWeight s ν n.toNat
  have hbounded x (hx : x ∈ a) := unit_boundedSamples hF hY hP hA (ha x hx)
  have hid : evaluate (applyTermwise id a) = evaluate a := by
    congr 1
    induction a with
    | nil => rfl
    | cons x a ih => simp [applyTermwise] at ih ⊢
  -- Here the two pairings use different weights, so expand using their difference.
  let Δ : ℤ → ℝ := fun n => W' n - W n
  have hdiff {x y : Representative} (hx : BoundedSamples θ x) (hy : BoundedSamples θ y) :
      pairing θ Δ x y = pairing θ W' x y - pairing θ W x y := by
    unfold pairing
    rw [← integral_sub (hx.pair_integrable hy hθ) (hx.pair_integrable hy hθ)]
    congr 1
    funext z
    simp only [pairingIntegrand, ShortInterval.average, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by simp [Δ, sub_mul]
  have hzero (x : Representative) : pairing θ Δ x (0 : Representative) = 0 := pair_zero_right _ _ _
  have hrem := pairing_expression_error Δ hθ id id id (fun _ => 0) a a
    (fun x hx => ⟨hbounded x hx, hbounded x hx⟩)
    (fun x hx => ⟨hbounded x hx, BoundedSamples.zero θ⟩) e
    (fun x hx y hy => by
      simp only [id_eq, hzero, sub_zero, hdiff (hbounded x hx) (hbounded y hy)]
      exact unit_weight_removal hF hd hH hL hθ hY hP hA hAB (ha x hx) (ha y hy))
  have hz (b : Expression) : evaluate (applyTermwise (fun _ => 0) b) = 0 := by
    induction b with
    | nil => rfl
    | cons x b ih => rw [evaluate_apply_cons, ih, smul_zero, add_zero]
  rw [hid, hz, hzero, sub_zero, hdiff (bounded_evaluate a hbounded) (bounded_evaluate a hbounded),
    ← pow_two] at hrem
  have hle := (Complex.re_le_norm _).trans hrem
  simp only [Complex.sub_re] at hle
  have hjensen := jensen_down s ν α W (evaluate a) hθ (bounded_evaluate a hbounded) hb.1.1 hα
    (fun p hp => (hb.1.2 p hp).1) hW hinv
  change sampleNorm θ W (evaluate (downExpression s ν α a)) ^ 2 ≤ sampleNorm θ W (evaluate a) ^ 2 + _
  rw [square_norm hθ hW, square_norm hθ hW, evaluate_down]
  change _ ≤ (pairing θ W' (evaluate a) (evaluate a)).re at hjensen
  linarith

private theorem negligible_abs {ι : Type*} {l : Filter ι} {t f : ι → ℝ}
    (hf : Negligible l t f) : Negligible l t (fun i => |f i|) := by
  simpa only [Negligible, abs_abs] using hf


theorem approximateIdentities_conditional.{w}
    (exchangeAtLevels : OpsSpec.exchangeAtLevelsStatement.{w})
    (unitUp : OpsSpec.unitUpStatement)
    (costTermwise : OpsSpec.costTermwiseStatement) :
    OperatorIdentitiesSpec.approximateIdentitiesStatement.{w} := by
  intro ι l t h P X Y R band old ν μ useOld α A B s G k d M basis F hF hScale hOld hb hA hAB hs hY hYX
  have ht := hScale.1.1
  obtain ⟨e, U, hU, he⟩ := exchangeAtLevels l t h P X Y R band old ν μ useOld
    (A / 4) (B * 4) s basis F hF hScale hOld (by positivity) (by linarith) hs hY hYX
  let E := fun i j => locationRange (levelScale (Y i) (P i) (j + 1)) (A / 4) (B * 4)
  let m := fun j i => ∫ z in E i j, e i j z ∂locationMeasure
  have hm (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ s + 1) : Negligible l t (m j) := by
    intro q hq
    obtain ⟨K, hK, h⟩ := he q hq
    refine ⟨K, hK, ?_⟩
    filter_upwards [hU, h] with i hi hi'
    rw [abs_of_nonneg (integral_nonneg (hi j hj hj').1)]
    exact hi' j hj hj'
  refine ⟨e, U, hU, hm, ?_⟩
  let J := Finset.Icc 1 (s + 1)
  let ε : ι → ℝ := fun i => ∑ j ∈ J, |m j i|
  have hε : Negligible l t ε := negligible_sum J _ (fun j hj =>
    negligible_abs (hm j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2))
  let B' := B + 1
  have hBB' : B < B' := by dsimp [B']; linarith
  let old' := oldLaw useOld old μ
  let wm := fun kind j i => levelWeightMean k (t i) (h i) (Y i) (P i) A B'
    (band i) (ν i) (old' i) j kind
  let q : ι → ℝ := fun i => ∑ j ∈ J, (|wm .product j i| + |wm .previous j i|)
  have hq : Negligible l t q := by
    apply negligible_sum
    intro j hj
    have hn := (Finset.mem_Icc.mp hj).1
    exact negligible_add
      (negligible_abs (negligible_weightMean l t h P X R Y band old ν μ useOld
        hScale hOld hY hYX k j hn A B' hA (hAB.trans hBB'.le) .product))
      (negligible_abs (negligible_weightMean l t h P X R Y band old ν μ useOld
        hScale hOld hY hYX k j hn A B' hA (hAB.trans hBB'.le) .previous))
  have hOldFacts : ∀ᶠ i in l, ∀ b μ', old' i = some (b, μ') →
      Disjoint (band i) b ∧ (∀ p ∈ b, p.Prime) ∧ IsProbabilityWeight b μ' := by
    cases hold : useOld
    · exact Eventually.of_forall fun i b μ' hi => by simp [old', oldLaw, hold] at hi
    · have hlaw := hOld hold
      filter_upwards [hlaw.1, Quant.previous_band_disjoint l t h P R band old ν μ
        hScale.1 hlaw (hb.mono fun i hi => hi.1.1)] with i hi hd b μ' hEq
      have hEq' : old i = b ∧ μ i = μ' := by simpa [old', oldLaw, hold] using hEq
      rcases hEq' with ⟨rfl, rfl⟩
      exact ⟨hd, fun p hp => (hi.2.2.2 p hp).1, hi.2.2.1⟩
  intro C hC
  let K := fun i => Real.exp (C * wordBudget (t i))
  let ρ := fun i => K i ^ 2 * q i
  let δ := fun i => 2 * K i ^ 2 * ε i + ρ i + Real.sqrt (8 * K i ^ 2 * ε i)
  have hscale (L : ℝ) (hL : 0 < L) (f : ι → ℝ) (hf : Negligible l t f) :
      Negligible l t (fun i => L * K i ^ 2 * f i) := by
    have hpow (i : ι) : K i ^ 2 = Real.exp ((2 * C) * wordBudget (t i)) := by
      simp only [K, ← Real.exp_nat_mul, Nat.cast_ofNat]
      rw [mul_assoc]
    simpa only [hpow] using negligible_scale ht hf (C := 2 * C) (L := L) hL
  have hρ : Negligible l t ρ := by
    simpa only [ρ, one_mul] using hscale 1 one_pos q hq
  refine ⟨δ, negligible_add (negligible_add (hscale 2 zero_lt_two ε hε) hρ)
    (negligible_root ht (hscale 8 (by norm_num) ε hε)), ?_⟩
  filter_upwards [hU, hb, hY, hScale.1.2.1, hOldFacts, fixed_test_bounds basis ht, ht.eventually_ge_atTop 1]
    with i hUi hbi hYi hHP hOi hFi hti
  have hh := zero_lt_one.trans hHP.1
  have hp := zero_lt_one.trans hHP.2
  have hθ := div_pos hh hYi
  let W := previousGridWeight (old' i)
  have hWi (n : ℤ) (_ : 0 < n) : 0 ≤ W n :=
    localWeight_nonneg .previous _ _ _ hbi.1.1.1 (fun b μ' heq => (hOi b μ' heq).2.2) n.natAbs
  have hinv := Pairing.previous_grid_weight_dilation (P i) (band i) (ν i) (old' i)
    hbi.1.1 (fun b μ' heq => ⟨(hOi b μ' heq).1, (hOi b μ' heq).2.1⟩)
  have hwidth : 1 + bandWidth (t i) ≤ 2 := by
    have hw : bandWidth (t i) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (pow_nonneg (Real.log_nonneg hti) _))
    linarith
  have hεi : 0 ≤ ε i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hqi : 0 ≤ q i := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hρi : 0 ≤ ρ i := mul_nonneg (sq_nonneg _) hqi
  have hεj (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ s + 1) : m j i ≤ ε i :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (m j i))
      (Finset.mem_Icc.mpr ⟨hj, hj'⟩))
  refine pointwise_identities hF unitUp costTermwise hθ hYi hp hA hAB hwidth hbi.1 hbi.2 hWi
    hεi hρi hUi hεj ?_
  intro j hj hj' a ha ha'
  have hc := down_contraction hF hFi.1 hFi.2.1 hFi.2.2 hθ hYi hp hA (hAB.trans_lt hBB')
    hbi.1 hbi.2 hWi hinv (a := a) (j := j)
    (fun x hx => unit_enlarge hYi hp le_rfl hBB'.le (ha' x hx))
  have hqj : wm .product j i + wm .previous j i ≤ q i :=
    (add_le_add (le_abs_self _) (le_abs_self _)).trans
      (Finset.single_le_sum
        (f := fun j => |wm .product j i| + |wm .previous j i|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_Icc.mpr ⟨hj, hj'⟩))
  have hmulk : cost a ^ 2 * (wm .product j i + wm .previous j i) ≤ ρ i :=
    (mul_le_mul_of_nonneg_left hqj (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cost_nonneg a) ha 2) hqi)
  exact hc.trans (add_le_add_right hmulk _)

end
end LocalUniformity.OperatorIdentities

universe v8_closure_3c1094cbcd489937_u0
theorem _root_.«LocalUniformity».«OperatorIdentities».«approximateIdentities» : _root_.«LocalUniformity».«OperatorIdentitiesSpec».«approximateIdentitiesStatement».{v8_closure_3c1094cbcd489937_u0} :=
  @_root_.«LocalUniformity».«OperatorIdentities».«approximateIdentities_conditional».{v8_closure_3c1094cbcd489937_u0} (@_root_.«LocalUniformity».«Ops».«exchangeAtLevels».{v8_closure_3c1094cbcd489937_u0}) (@_root_.«LocalUniformity».«Ops».«unitUp») (@_root_.«LocalUniformity».«Ops».«costTermwise»)
