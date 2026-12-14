import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.BinStep
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Down
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace LocalUniformity.BinStep

noncomputable section

open BinStepSpec

theorem fullWindow : fullWindowStatement := by
  intro θ Y P A B hθ hY hP l hl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  intro y hy
  change θ * y = θ * y ∧ A * (θ * Y * P ^ j) ≤ θ * y ∧ θ * y ≤ B * (θ * Y * P ^ j)
  change A * (Y * P ^ j) ≤ y ∧ y ≤ B * (Y * P ^ j) at hy
  exact ⟨rfl, by nlinarith only [mul_le_mul_of_nonneg_left hy.1 hθ.le],
    by nlinarith only [mul_le_mul_of_nonneg_left hy.2 hθ.le]⟩

private theorem mem_bin {lower upper t : ℝ} {k p : ℕ} :
    p ∈ bin lower upper t k ↔
      p.Prime ∧ binLeft lower t k < (p : ℝ) ∧
        (p : ℝ) ≤ upper ∧ (p : ℝ) ≤ binLeft lower t k * (1 + DownSpec.bandWidth t) := by
  unfold bin binLeft completePrimeBand
  rw [Finset.mem_filter, mem_primesUpTo, le_min_iff, pow_succ, mul_assoc]
  tauto

private theorem bin_subset {lower upper t : ℝ} (hlower : 0 ≤ lower) (k : ℕ) :
    bin lower upper t k ⊆ completePrimeBand lower upper := by
  intro p hp
  rcases mem_bin.mp hp with ⟨hprime, hp, hu, _⟩
  rw [completePrimeBand, Finset.mem_filter, mem_primesUpTo]
  refine ⟨⟨hprime, hu⟩, ?_⟩
  apply lt_of_le_of_lt _ hp
  unfold binLeft
  exact le_mul_of_one_le_right hlower
    (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_nonneg _)))

private theorem scale_location_restrict (d : ℝ) (hd : 0 < d) :
    Measure.map (fun y : ℝ => d * y) (QuantSpec.locationMeasure.restrict (Ioi 0)) =
      QuantSpec.locationMeasure.restrict (Ioi 0) := by
  have hm : Measurable (fun y : ℝ => d * y) := measurable_const.mul measurable_id
  have hp : (fun y : ℝ => d * y) ⁻¹' Ioi 0 = Ioi 0 := by
    ext y
    exact mul_pos_iff_of_pos_left hd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  nth_rw 2 [← Down.locationScale d hd]
  rw [Measure.map_apply hm (hs.inter measurableSet_Ioi), preimage_inter, hp]

private theorem pairing_integrand_measurable (θ : ℝ) (W : ℤ → ℝ)
    (a b : DownSpec.Representative) (ha : DownSpec.measurableRepresentative a)
    (hb : DownSpec.measurableRepresentative b) :
    Measurable (DownSpec.pairingIntegrand θ W a b) := by
  classical
  let f (n : ℤ) (y : ℝ) : ℂ :=
    if n ∈ (DownSpec.window θ y).integers then (W n : ℂ) * (a y n * conjugate (b y n))
    else 0
  have hm (n : ℤ) : Measurable (f n) := by
    apply Measurable.ite
    · change MeasurableSet {y : ℝ | n ∈ (DownSpec.window θ y).integers}
      have heq : {y : ℝ | n ∈ (DownSpec.window θ y).integers} =
          {y : ℝ | y < (n : ℝ)} ∩ {y : ℝ | (n : ℝ) ≤ y + θ * y} := by
        ext y
        exact mem_integers _ _
      rw [heq]
      exact (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (by fun_prop))
    · exact measurable_const.mul ((ha n).mul (Complex.continuous_conj.measurable.comp (hb n)))
    · exact measurable_const
  have he (y : ℝ) : (∑' n, f n y) = ∑ n ∈ (DownSpec.window θ y).integers,
      (W n : ℂ) * (a y n * conjugate (b y n)) := by
    rw [tsum_eq_sum (s := (DownSpec.window θ y).integers) (fun n hn => by simp [f, hn])]
    exact Finset.sum_congr rfl (fun n hn => by simp [f, hn])
  unfold DownSpec.pairingIntegrand ShortInterval.average
  simp_rw [← he]
  exact (Measurable.tsum hm).div
    (Complex.continuous_ofReal.measurable.comp (by change Measurable (fun y : ℝ => θ * y); fun_prop))

private theorem pairing_integrand_integrable (θ A B : ℝ) (hθ : 0 < θ) (hA : 0 < A)
    (W : ℤ → ℝ) (r : IntegerSequence) (b : DownSpec.Representative)
    (hb : DownSpec.measurableRepresentative b) (hs : DownSpec.supportedOn θ b (Icc A B))
    (hu : ∀ y > 0, ∀ n ∈ (DownSpec.window θ y).integers, ‖b y n‖ ≤ 1) :
    IntegrableOn (DownSpec.pairingIntegrand θ W (fun _ => r) b) (Ioi 0)
      QuantSpec.locationMeasure := by
  classical
  let μ := QuantSpec.locationMeasure
  let f := DownSpec.pairingIntegrand θ W (fun _ => r) b
  have hS : Icc A B ⊆ Ioi 0 := fun y hy => hA.trans_le hy.1
  have hzero (y : ℝ) (hy : y ∉ Icc A B) : f y = 0 := by
    unfold f DownSpec.pairingIntegrand ShortInterval.average
    rw [Finset.sum_eq_zero (fun n hn => by simp [hs y hy n hn, conjugate]), zero_div]
  have hres : IntegrableOn f (Icc A B) μ := by
    let T := Finset.Icc (0 : ℤ) ⌊B + θ * B⌋
    have hm : Measurable f := pairing_integrand_measurable θ W _ b
      (fun _ => measurable_const) hb
    have hmass : μ (Icc A B) < ∞ := by
      unfold μ QuantSpec.locationMeasure
      rw [withDensity_apply _ measurableSet_Icc]
      calc
        _ ≤ ∫⁻ _ in Icc A B, ENNReal.ofReal A⁻¹ ∂volume :=
          setLIntegral_mono' measurableSet_Icc
            (fun y hy => ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (hS hy) hA).mpr hy.1))
        _ < ∞ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
    apply IntegrableOn.of_bound (C := (∑ n ∈ T, ‖(W n : ℂ)‖ * ‖r n‖) / (θ * A))
      hmass hm.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [] with y hy
    have hy₀ : 0 < y := hS hy
    have hsub : (DownSpec.window θ y).integers ⊆ T := by
      intro n hn
      have hn' := (mem_integers _ _).mp hn
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (hy₀.trans hn'.1).le,
        Int.le_floor.mpr (hn'.2.trans (add_le_add hy.2 (mul_le_mul_of_nonneg_left hy.2 hθ.le)))⟩
    change ‖(∑ n ∈ (DownSpec.window θ y).integers, (W n : ℂ) * (r n * conjugate (b y n))) /
        ((θ * y : ℝ) : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hθ.le hy₀.le)]
    have hsum : ‖∑ n ∈ (DownSpec.window θ y).integers,
        (W n : ℂ) * (r n * conjugate (b y n))‖ ≤ ∑ n ∈ T, ‖(W n : ℂ)‖ * ‖r n‖ := by
      apply (norm_sum_le _ _).trans
      apply le_trans (Finset.sum_le_sum ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      intro n hn
      rw [norm_mul, norm_mul, conjugate, norm_star, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (hu y hy₀ n hn)
    exact (div_le_div_of_nonneg_right hsum (mul_nonneg hθ.le hy₀.le)).trans
      (div_le_div_of_nonneg_left (Finset.sum_nonneg (fun _ _ => by positivity))
        (mul_pos hθ hA) (mul_le_mul_of_nonneg_left hy.1 hθ.le))
  change IntegrableOn f (Ioi 0) μ
  rw [show f = (Icc A B).indicator f by
    funext y
    by_cases hy : y ∈ Icc A B <;> simp [hy, hzero]]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (by simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hS]
      using hres)

private theorem sampled_dilation (θ y : ℝ) (d : ℕ) (hd : 0 < d) (hy : 0 < y)
    (W D : ℕ → ℝ) (r : ArithmeticSequence) (α : ℂ) (b : DownSpec.Representative)
    (hinv : ∀ n, W (d * n) = W n ∧ D (d * n) = D n)
    (hr : ∀ n > 0, r (d * n) = α * r n) :
    DownSpec.pairingIntegrand θ (fun n => W n.toNat)
      (fun _ n => zeroExtend r n * (D n.toNat : ℂ))
      (fun z n => conjugate α * b ((d : ℝ) * z) ((d : ℤ) * n)) y =
    DownSpec.pairingIntegrand θ
      (fun n => W n.toNat * D n.toNat * (if d ∣ n.toNat then (d : ℝ) else 0))
      (fun _ => zeroExtend r) b ((d : ℝ) * y) := by
  classical
  have hdp : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hy' := mul_pos hdr hy
  let e : ℤ ↪ ℤ := ⟨fun n => (d : ℤ) * n, fun _ _ h => mul_left_cancel₀ hdp.ne' h⟩
  let I := (DownSpec.window θ y).integers
  let J := (DownSpec.window θ ((d : ℝ) * y)).integers
  have hnat {n : ℤ} (hn : n ∈ J) : 0 < n := by
    exact_mod_cast hy'.trans ((mem_integers _ _).mp hn).1
  have himage : I.map e = J.filter (fun n => d ∣ n.toNat) := by
    ext n
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hj := (Down.scaledMem θ y d m hd).mp hm
      exact ⟨hj, by
        change d ∣ ((d : ℤ) * m).toNat
        have hm₀ : 0 ≤ m := by exact_mod_cast (hy.trans ((mem_integers _ _).mp hm).1).le
        rw [Int.toNat_mul hdp.le hm₀, Int.toNat_natCast]
        exact dvd_mul_right d m.toNat⟩
    · rintro ⟨hn, hm⟩
      obtain ⟨m, he⟩ := hm
      have hnm : n = (d : ℤ) * (m : ℤ) := by
        exact_mod_cast (Int.toNat_of_nonneg (hnat hn).le).symm.trans
          (congrArg (fun q : ℕ => (q : ℤ)) he)
      exact ⟨m, (Down.scaledMem θ y d m hd).mpr (hnm ▸ hn), hnm.symm⟩
  have hs : (∑ n ∈ J, ((W n.toNat * D n.toNat *
      (if d ∣ n.toNat then (d : ℝ) else 0) : ℝ) : ℂ) *
      (zeroExtend r n * conjugate (b ((d : ℝ) * y) n))) =
      (d : ℂ) * ∑ n ∈ I, (W n.toNat : ℂ) *
        ((zeroExtend r n * (D n.toNat : ℂ)) *
          conjugate (conjugate α * b ((d : ℝ) * y) ((d : ℤ) * n))) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ n ∈ J.filter (fun n => d ∣ n.toNat),
          (d : ℂ) * (((W n.toNat * D n.toNat : ℝ) : ℂ) *
            (zeroExtend r n * conjugate (b ((d : ℝ) * y) n))) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hh : d ∣ n.toNat <;> simp [hh]; ring
      _ = _ := by
        rw [← himage, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro n hn
        have hn₀ : 0 < n := by exact_mod_cast hy.trans ((mem_integers _ _).mp hn).1
        have hz : 0 < (d : ℤ) * n := mul_pos hdp hn₀
        have hnN : 0 < n.toNat := by omega
        have he : e n = (d : ℤ) * n := rfl
        simp only [he, zeroExtend, ite_eq_left hz, ite_eq_left hn₀,
          Int.toNat_mul hdp.le hn₀.le, Int.toNat_natCast, (hinv _).1, (hinv _).2, hr _ hnN,
          Complex.ofReal_mul, conjugate, star_mul, star_star]
        ring
  unfold DownSpec.pairingIntegrand ShortInterval.average
  change (_ : ℂ) / ((θ * y : ℝ) : ℂ) = _ / ((θ * ((d : ℝ) * y) : ℝ) : ℂ)
  rw [hs]
  push_cast
  rw [show (θ : ℂ) * ((d : ℂ) * (y : ℂ)) = (d : ℂ) * ((θ : ℂ) * (y : ℂ)) by ring]
  exact (mul_div_mul_left _ _ (by exact_mod_cast hd.ne')).symm

private theorem tuple_dilation {S : Finset ℕ} {R : ℝ} {r α : ArithmeticSequence}
    {W D : ℕ → ℝ} {l : ℕ} (q : Fin l → ℕ) (hq : ∀ i, q i ∈ S)
    (hp : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ R) (hr : DilSpec.ExactPrimeDilations R r α)
    (hinv : ∀ p ∈ S, ∀ n, W (p * n) = W n ∧ D (p * n) = D n) :
    let d := ∏ i, q i
    0 < d ∧ (∀ n, W (d * n) = W n ∧ D (d * n) = D n) ∧
      ∀ n > 0, r (d * n) = (∏ i, α (q i)) * r n := by
  classical
  dsimp only
  have hprod (T : Finset (Fin l)) :
      let d := ∏ i ∈ T, q i
      0 < d ∧ (∀ n, W (d * n) = W n ∧ D (d * n) = D n) ∧
        ∀ n > 0, r (d * n) = (∏ i ∈ T, α (q i)) * r n := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      simp only [Finset.prod_insert hi]
      rcases ih with ⟨hd, hw, har⟩
      obtain ⟨hp', hR⟩ := hp (q i) (hq i)
      refine ⟨Nat.mul_pos hp'.pos hd, ?_, ?_⟩
      · intro n
        simpa only [mul_assoc, (hinv _ (hq i) _).1, (hinv _ (hq i) _).2] using hw n
      · intro n hn
        rw [mul_assoc, (hr _ hp' hR).2 _ (Nat.mul_pos hd hn), har n hn, mul_assoc]
  exact hprod Finset.univ

set_option maxHeartbeats 600000 in
theorem dilation : dilationStatement := by
  classical
  intro θ Y P u R S ν r α W D l b hθ hY hP hu hl hlu hp hr hWD hb hbunit hbsupp
  let T := Fintype.piFinset fun _ : Fin l => S
  let d (q : Fin l → ℕ) := ∏ i, q i
  let c (q : Fin l → ℕ) := ∏ i, ν (q i)
  let A (q : Fin l → ℕ) := ∏ i, α (q i)
  let Z := DownSpec.levelScale Y P l
  let f := cutoffVector (Y / P) r D
  let V (q : Fin l → ℕ) (n : ℕ) :=
    W n * D n * (if d q ∣ n then (d q : ℝ) else 0)
  let g (q : Fin l → ℕ) := DownSpec.pairingIntegrand θ (fun n => V q n.toNat)
    (fun _ => zeroExtend r) b
  have hZ : Z = (Y / P) * P ^ l := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
    simp only [Z, DownSpec.levelScale, pow_succ]
    field_simp
  have hZ₀ : 0 < Z := by rw [hZ]; positivity
  have hdp (q) (hq : q ∈ T) : 0 < d q ∧
      (∀ n, W (d q * n) = W n ∧ D (d q * n) = D n) ∧
      ∀ n > 0, r (d q * n) = A q * r n :=
    tuple_dilation q (Fintype.mem_piFinset.mp hq)
      (fun p hp' => ⟨(hp p hp').1, (hp p hp').2.2.2⟩) hr hWD
  have hdm (q) (hq : q ∈ T) : P ^ l ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ 2 * P ^ l := by
    have hq' := Fintype.mem_piFinset.mp hq
    unfold d
    rw [Nat.cast_prod]
    constructor
    · calc
        _ = ∏ _ : Fin l, P := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hP.le)
          (fun i _ => (hp _ (hq' i)).2.1)
    · calc
        _ ≤ ∏ _ : Fin l, (1 + u) * P := Finset.prod_le_prod₀
          (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hp _ (hq' i)).2.2.1)
        _ = (1 + u) ^ l * P ^ l := by simp [mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlu (by positivity)
  have hcut (y : ℝ) (q) (hq : q ∈ T)
      (hz : (d q : ℝ) * y ∈ QuantSpec.locationRange Z (1 / 2) 4) :
      y ∈ QuantSpec.locationRange (Y / P) (1 / 4) 6 := by
    obtain ⟨hd₁, hd₂⟩ := hdm q hq
    have hz₁ := hz.1
    have hz₂ := hz.2
    rw [hZ] at hz₁ hz₂
    change (1 / 2 : ℝ) * ((Y / P) * P ^ l) ≤ (d q : ℝ) * y at hz₁
    change (d q : ℝ) * y ≤ 4 * ((Y / P) * P ^ l) at hz₂
    have hdpos : 0 < (d q : ℝ) := by exact_mod_cast (hdp q hq).1
    have hy : 0 ≤ y := (mul_nonneg_iff_of_pos_left hdpos).mp
      ((show 0 ≤ (1 / 2 : ℝ) * ((Y / P) * P ^ l) by positivity).trans hz₁)
    constructor
    · by_contra! hc
      change y < 1 / 4 * (Y / P) at hc
      have hh := mul_lt_mul_of_pos_left hc (show 0 < (2 : ℝ) * P ^ l by positivity)
      nlinarith only [hh, mul_le_mul_of_nonneg_right hd₂ hy, hz₁]
    · change y ≤ 6 * (Y / P)
      by_contra! hc
      have hh := mul_lt_mul_of_pos_left hc (show 0 < P ^ l by positivity)
      nlinarith only [hh, mul_le_mul_of_nonneg_right hd₁ hy, hz₂,
        show 0 < (Y / P) * P ^ l by positivity]
  have hsample (q) (hq : q ∈ T) (y : ℝ) (hy : 0 < y) :
      DownSpec.pairingIntegrand θ (fun n => W n.toNat) f
        (fun z n => conjugate (A q) * b ((d q : ℝ) * z) ((d q : ℤ) * n)) y =
      g q ((d q : ℝ) * y) := by
    obtain ⟨hd, hi, hdil⟩ := hdp q hq
    by_cases hs : (d q : ℝ) * y ∈ QuantSpec.locationRange Z (1 / 2) 4
    · have he := sampled_dilation θ y (d q) hd hy W D r (A q) b hi hdil
      unfold DownSpec.pairingIntegrand ShortInterval.average at he ⊢
      simpa only [f, cutoffVector, ite_eq_left (hcut y q hq hs), g, V,
        DownSpec.pairingIntegrand, ShortInterval.average] using he
    · unfold g DownSpec.pairingIntegrand ShortInterval.average
      rw [Finset.sum_eq_zero (fun n hn => by
        have h := hbsupp _ hs _ ((Down.scaledMem _ _ _ _ hd).mp hn)
        simp [h, conjugate]), Finset.sum_eq_zero (fun n hn => by
        simp [hbsupp _ hs _ hn, conjugate]), zero_div, zero_div]
  have hL (y : ℝ) (hy : 0 < y) :
      DownSpec.pairingIntegrand θ (fun n => W n.toNat) f
        (((DownSpec.down S ν α : DownSpec.Representative → DownSpec.Representative)^[l]) b) y =
      ∑ q ∈ T, (c q : ℂ) * g q ((d q : ℝ) * y) := by
    rw [Finset.sum_congr rfl fun q hq => by rw [← hsample q hq y hy]]
    unfold DownSpec.pairingIntegrand ShortInterval.average
    have hit (n : ℤ) :
        ((DownSpec.down S ν α : DownSpec.Representative → DownSpec.Representative)^[l]) b y n =
          DownSpec.independentDown S ν α l b y n := Down.iterateDown S ν α l b y n
    simp only [hit, DownSpec.independentDown, weightedAverage, Complex.real_smul,
      d, conjugate, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
      div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro n _
    simp only [c, A, map_prod, starRingEnd_self_apply]
    ring
  have hR (y : ℝ) :
      DownSpec.pairingIntegrand θ
        (fun n => W n.toNat * D n.toNat * primeDrawWeight S ν l n.toNat)
        (fun _ => zeroExtend r) b y =
      ∑ q ∈ T, (c q : ℂ) * g q y := by
    unfold g DownSpec.pairingIntegrand ShortInterval.average
    simp only [primeDrawWeight, weightedAverage, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_sum, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro n _
    simp only [c, V, d, Complex.ofReal_mul]
    ring
  let μ := QuantSpec.locationMeasure.restrict (Ioi 0)
  have hgi (q) : Integrable (g q) μ :=
    pairing_integrand_integrable θ _ _ hθ (mul_pos (by norm_num) hZ₀)
      _ _ b hb hbsupp hbunit
  have hgm (q) : Measurable (g q) :=
    pairing_integrand_measurable θ _ _ b (fun _ => measurable_const) hb
  have hmap (q) (hq : q ∈ T) :
      Measure.map (fun y : ℝ => (d q : ℝ) * y) μ = μ :=
    scale_location_restrict _ (by exact_mod_cast (hdp q hq).1)
  have hphi (q) : Measurable (fun y : ℝ => (d q : ℝ) * y) :=
    measurable_const.mul measurable_id
  unfold correlation DownSpec.pairing
  rw [setIntegral_congr_fun measurableSet_Ioi hL,
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => hR y)]
  change (∫ y, ∑ q ∈ T, (c q : ℂ) * g q ((d q : ℝ) * y) ∂μ) =
    ∫ y, ∑ q ∈ T, (c q : ℂ) * g q y ∂μ
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [integral_const_mul, integral_const_mul, ← integral_map (hphi q).aemeasurable
      (hgm q).aestronglyMeasurable, hmap q hq]
  · exact fun q _ => (hgi q).const_mul _
  · intro q hq
    apply Integrable.const_mul
    have hh : Integrable (g q) (Measure.map (fun y : ℝ => (d q : ℝ) * y) μ) := by
      rw [hmap q hq]
      exact hgi q
    exact hh.comp_measurable (hphi q)

private theorem secondMain_bound (P : ℝ) (S : Finset ℕ) (ν : ℕ → ℝ)
    (hP : 1 ≤ P) (hlaw : QuantSpec.PrimeBandLaw P S ν) :
    secondMain S ν ≤ 64 * (1 + P / (S.card : ℝ)) ^ 4 := by
  classical
  obtain ⟨hprob, hp⟩ := hlaw
  obtain ⟨hnn, hsum⟩ := hprob
  let T := Fintype.piFinset fun _ : Fin 2 => S
  let w (p : Fin 2 → ℕ) := ∏ j, ν (p j)
  have hT : ∑ p ∈ T, w p = 1 := by
    simp only [T, w, ← Finset.prod_univ_sum, hsum, Finset.prod_const_one]
  have hloc (p : Fin 2 → ℕ) (hpm : p ∈ T) :
      ∑ q ∈ S, ν q * ((∏ j, p j).gcd q : ℝ) ≤ 1 + 8 * (P / (S.card : ℝ)) := by
    have hm := Fintype.mem_piFinset.mp hpm
    have hterm (q : ℕ) (hqm : q ∈ S) : ((∏ j, p j).gcd q : ℝ) ≤
        1 + (if q = p 0 then (p 0 : ℝ) else 0) + (if q = p 1 then (p 1 : ℝ) else 0) := by
      have hq := (hp q hqm).1
      rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right (∏ j, p j) q) with h | h
      · rw [h, Nat.cast_one]
        have h₀ : 0 ≤ (if q = p 0 then (p 0 : ℝ) else 0) := by split <;> positivity
        have h₁ : 0 ≤ (if q = p 1 then (p 1 : ℝ) else 0) := by split <;> positivity
        linarith
      · rw [h]
        have hdiv := (Nat.gcd_eq_right_iff_dvd.mp h)
        rw [Fin.prod_univ_two, hq.dvd_mul] at hdiv
        rcases hdiv with hdiv | hdiv
        · have hq₀ := (Nat.prime_dvd_prime_iff_eq hq (hp _ (hm 0)).1).mp hdiv
          rw [ite_eq_left hq₀, ← hq₀]
          have hh : 0 ≤ (if q = p 1 then (p 1 : ℝ) else 0) := by split <;> positivity
          linarith
        · have hq₁ := (Nat.prime_dvd_prime_iff_eq hq (hp _ (hm 1)).1).mp hdiv
          rw [ite_eq_left hq₁, ← hq₁]
          have hh : 0 ≤ (if q = p 0 then (p 0 : ℝ) else 0) := by split <;> positivity
          linarith
    have hterm' (j : Fin 2) : ν (p j) * (p j : ℝ) ≤ 4 * (P / (S.card : ℝ)) := by
      calc
        _ ≤ (2 / (S.card : ℝ)) * (2 * P) :=
          mul_le_mul ((hp _ (hm j)).2.2.2.2) ((hp _ (hm j)).2.2.1)
            (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ q ∈ S, ν q *
          (1 + (if q = p 0 then (p 0 : ℝ) else 0) + (if q = p 1 then (p 1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hterm q hq) (hnn q hq))
      _ = 1 + ν (p 0) * (p 0 : ℝ) + ν (p 1) * (p 1 : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_one, hsum, mul_ite, mul_zero,
          Finset.sum_ite_eq', hm, ite_true]
      _ ≤ _ := by linarith [hterm' 0, hterm' 1]
  have hgcd (a b c : ℕ) (ha : 0 < a) :
      (a.gcd (b * c) : ℝ) ≤ (a.gcd b : ℝ) * (a.gcd c : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha)
      (Nat.gcd_pos_of_pos_left _ ha)) (gcd_mul_dvd_mul_gcd a b c)
  have hnnw (p : Fin 2 → ℕ) (hpm : p ∈ T) : 0 ≤ w p :=
    Finset.prod_nonneg (fun j _ => hnn _ (Fintype.mem_piFinset.mp hpm j))
  have he (p : Fin 2 → ℕ) (hpm : p ∈ T) :
      (∑ q ∈ T, w q * (Nat.gcd (∏ j, p j) (∏ j, q j) : ℝ)) ≤
        (1 + 8 * (P / (S.card : ℝ))) ^ 2 := by
    have hap : 0 < ∏ j, p j :=
      Finset.prod_pos (fun j _ => (hp _ (Fintype.mem_piFinset.mp hpm j)).1.pos)
    calc
      _ ≤ ∑ q ∈ T, ∏ j, ν (q j) * ((∏ j, p j).gcd (q j) : ℝ) := by
        apply Finset.sum_le_sum
        intro q hqm
        unfold w
        simp only [Fin.prod_univ_two]
        calc
          _ ≤ (ν (q 0) * ν (q 1)) *
              (((p 0 * p 1).gcd (q 0) : ℝ) * ((p 0 * p 1).gcd (q 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (hgcd (p 0 * p 1) (q 0) (q 1) (by simpa only [Fin.prod_univ_two] using hap))
              (mul_nonneg (hnn _ (Fintype.mem_piFinset.mp hqm 0))
                (hnn _ (Fintype.mem_piFinset.mp hqm 1)))
          _ = _ := by ring
      _ = (∑ q ∈ S, ν q * ((∏ j, p j).gcd q : ℝ)) ^ 2 := by
        symm
        exact Finset.sum_pow' S (fun q => ν q * ((∏ j, p j).gcd q : ℝ)) 2
      _ ≤ _ := pow_le_pow_left₀
        (Finset.sum_nonneg (fun q hq => mul_nonneg (hnn q hq) (Nat.cast_nonneg _))) (hloc p hpm) _
  unfold secondMain
  change (∑ p ∈ T, ∑ q ∈ T, w p * w q * (Nat.gcd (∏ j, p j) (∏ j, q j) : ℝ)) ≤ _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ T, w p * (1 + 8 * (P / (S.card : ℝ))) ^ 2 :=
      Finset.sum_le_sum (fun p hm => mul_le_mul_of_nonneg_left (he p hm) (hnnw p hm))
    _ = (1 + 8 * (P / (S.card : ℝ))) ^ 2 := by rw [← Finset.sum_mul, hT, one_mul]
    _ ≤ 64 * (1 + P / (S.card : ℝ)) ^ 4 := by
      have hz : 0 ≤ P / (S.card : ℝ) := by positivity
      calc
        _ ≤ (8 * (1 + P / (S.card : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity)
          (by linarith) _
        _ = 64 * ((1 + P / (S.card : ℝ)) ^ 2) := by ring
        _ ≤ _ := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
          gcongr
          exact le_self_pow₀ (by nlinarith only [hz, sq_nonneg (P / (S.card : ℝ))]) (by decide)

open private longMean_single_divisor divisorIndicator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

set_option maxHeartbeats 600000 in
theorem secondMoment : secondMomentStatement := by
  classical
  refine ⟨64, by norm_num, ?_⟩
  intro P S ν hP hlaw
  refine ⟨secondMain_bound P S ν hP hlaw, ?_⟩
  intro J hv hJ
  let T := Fintype.piFinset fun _ : Fin 2 => S
  let w (p : Fin 2 → ℕ) := ∏ j, ν (p j)
  let d (p : Fin 2 → ℕ) := ∏ j, p j
  let G (p q : Fin 2 → ℕ) := (d p).gcd (d q)
  let L (p q : Fin 2 → ℕ) := (d p).lcm (d q)
  let c (p q : Fin 2 → ℕ) := w p * w q * (G p q : ℝ)
  have hd (p) (hp : p ∈ T) : 0 < d p := Finset.prod_pos (fun j _ =>
    (hlaw.2 _ (Fintype.mem_piFinset.mp hp j)).1.pos)
  have hw (p) (hp : p ∈ T) : 0 ≤ w p :=
    Finset.prod_nonneg (fun j _ => hlaw.1.1 _ (Fintype.mem_piFinset.mp hp j))
  have hC (p q) (hp : p ∈ T) (hq : q ∈ T) : 0 ≤ c p q :=
    mul_nonneg (mul_nonneg (hw p hp) (hw q hq)) (Nat.cast_nonneg _)
  have hsumw : ∑ p ∈ T, w p = 1 := by
    simp only [T, w, ← Finset.prod_univ_sum, hlaw.1.2, Finset.prod_const_one]
  have hdle (p) (hp : p ∈ T) : (d p : ℝ) ≤ (2 * P) ^ 2 := by
    unfold d
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _ : Fin 2, (2 * P) := Finset.prod_le_prod₀
        (fun _ _ => Nat.cast_nonneg _) (fun j _ => (hlaw.2 _ (Fintype.mem_piFinset.mp hp j)).2.2.1)
      _ = _ := by simp
  have hGL (p q) : (G p q : ℝ) * (L p q : ℝ) = (d p : ℝ) * (d q : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm (d p) (d q)
  have he (n : ℕ) : primeDrawWeight S ν 2 n ^ 2 =
      ∑ p ∈ T, ∑ q ∈ T, c p q * divisorIndicator (L p q) n := by
    unfold primeDrawWeight weightedAverage
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    change (w p * (if d p ∣ n then (d p : ℝ) else 0)) *
        (w q * (if d q ∣ n then (d q : ℝ) else 0)) =
      c p q * (if L p q ∣ n then (L p q : ℝ) else 0)
    simp only [show L p q ∣ n ↔ d p ∣ n ∧ d q ∣ n from Nat.lcm_dvd_iff]
    by_cases h₁ : d p ∣ n <;> by_cases h₂ : d q ∣ n <;> simp only [h₁, h₂, and_self,
      and_false, false_and, ite_true, ite_false, mul_zero, zero_mul]
    calc
      _ = w p * w q * ((d p : ℝ) * (d q : ℝ)) := by ring
      _ = _ := by rw [← hGL]; unfold c; ring
  have hmean : WeightMomSpec.longMean J (fun n => primeDrawWeight S ν 2 n ^ 2) =
      ∑ p ∈ T, ∑ q ∈ T, c p q * WeightMomSpec.longMean J (divisorIndicator (L p q)) := by
    unfold WeightMomSpec.longMean
    simp_rw [he, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.sum_comm
  rw [hmean]
  change |(∑ p ∈ T, ∑ q ∈ T, c p q * WeightMomSpec.longMean J (divisorIndicator (L p q))) -
      (∑ p ∈ T, ∑ q ∈ T, c p q)| ≤ _
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub_one]
  calc
    _ ≤ ∑ p ∈ T, ∑ q ∈ T, |c p q * (WeightMomSpec.longMean J (divisorIndicator (L p q)) - 1)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ p ∈ T, ∑ q ∈ T, w p * w q * ((2 * P) ^ 4 / J.length) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul, abs_of_nonneg (hC p q hp hq)]
      calc
        _ ≤ c p q * ((L p q : ℝ) / J.length) :=
          mul_le_mul_of_nonneg_left
            (longMean_single_divisor J hJ hv (L p q) (Nat.lcm_pos (hd p hp) (hd q hq))) (hC p q hp hq)
        _ = w p * w q * (((d p : ℝ) * (d q : ℝ)) / J.length) := by
          unfold c
          calc
            _ = w p * w q * (((G p q : ℝ) * (L p q : ℝ)) / J.length) := by ring
            _ = _ := by rw [hGL]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw p hp) (hw q hq))
          apply div_le_div_of_nonneg_right _ hJ.le
          rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
          exact mul_le_mul (hdle p hp) (hdle q hq) (Nat.cast_nonneg _) (sq_nonneg _)
    _ = _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsumw, one_mul]

universe u v

open private scheduleGrowth interiorEndpoints lastEndpoints monoStages sqrt_le_self from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched

private theorem stage_ends {e : Stage} {H : ℝ}
    (hE : SchedSpec.fixedExponents e.b₁ e.B₁ e.b₂ e.B e.a)
    (hL : 1 < Real.log e.X) (hSch : StartSpec.IsSchedule e.X H e.m e.t)
    (hl : ∀ i ≤ e.m, 1 ≤ e.t i) (hg : ∀ i < e.m, 4 * e.t i ≤ e.t (i + 1))
    (ha : Real.exp (-(e.t e.m / 2)) ≤ e.a) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ e.m) :
    1 < (e.ends i).1 ∧ (e.ends i).2 ≤ Real.log e.X ^ (1 / 10 : ℝ) := by
  rcases hE with ⟨_, _, _, _, ha₀, ha₁⟩
  by_cases hit : i = e.m
  · subst i
    unfold Stage.ends
    rw [lastEndpoints hSch.1]
    exact ⟨Real.one_lt_rpow hL ha₀, le_rfl⟩
  have hieq : e.ends i = (StartSpec.stageLength (e.t i),
      StartSpec.stageLength (e.t i + Real.sqrt (e.t i))) := by
    unfold Stage.ends
    rw [interiorEndpoints (by omega) (by omega), Nat.add_sub_cancel]
  rw [hieq]
  refine ⟨Real.one_lt_exp_iff.mpr (Real.exp_pos _), ?_⟩
  trans (Real.log e.X) ^ e.a
  · change Real.exp (Real.exp (e.t i + Real.sqrt (e.t i))) ≤ _
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hL)]
    apply Real.exp_le_exp.mpr
    have ht := monoStages hl hg (show i ≤ e.m - 1 by omega) (show e.m - 1 ≤ e.m by omega)
    have hg' := hg (e.m - 1) (by omega)
    rw [show e.m - 1 + 1 = e.m by omega] at hg'
    have htL : Real.exp (e.t e.m) = Real.log (Real.log e.X) := by
      rw [hSch.2.1, Real.exp_log (Real.log_pos hL)]
    calc
      _ ≤ Real.exp (e.t e.m / 2) := Real.exp_le_exp.mpr
        (by linarith [sqrt_le_self (hl i him)])
      _ = Real.exp (-(e.t e.m / 2)) * Real.exp (e.t e.m) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by rw [htL, mul_comm (Real.log (Real.log e.X)) e.a]
                  exact mul_le_mul_of_nonneg_right ha (Real.log_pos hL).le
  · exact Real.rpow_le_rpow_of_exponent_le hL.le ha₁.le

private theorem stage_left_pos {e : Stage} {i k : ℕ} (hl : 0 < (e.ends i).1) :
    0 < e.left i k := by
  unfold Stage.left binLeft
  exact mul_pos hl (pow_pos (add_pos_of_pos_of_nonneg one_pos (Real.exp_nonneg _)) _)

private theorem band_primes {e : Stage} {i p : ℕ} (hp : p ∈ e.band i) : p.Prime := by
  unfold Stage.band SchedSpec.band completePrimeBand at hp
  exact ((mem_primesUpTo _ _).mp (Finset.mem_filter.mp hp).1).1

private theorem stage_primes_subset {e : Stage} {i k : ℕ} (hl : 0 ≤ (e.ends i).1) :
    e.primes i k ⊆ e.band (i + 1) :=
  bin_subset hl k

private theorem stage_past_split (e : Stage) (i : ℕ) (hi : 1 ≤ i) (h : ℕ → ℕ) (n : ℕ) :
    e.past i h n = QuantSpec.previousWeight (e.old i h) n * e.past (i - 1) h n := by
  by_cases ht : 1 < i
  · unfold Stage.past Stage.old
    rw [ite_eq_left ht]
    nth_rw 1 [show i = i - 1 + 1 by omega]
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ i - 1)]
    simp only [QuantSpec.previousWeight]
    rw [mul_comm]
  · have he : i = 1 := by omega
    simp [he, Stage.past, Stage.old, QuantSpec.previousWeight]

private theorem stage_invariant {e : Stage} {i k : ℕ} {h : ℕ → ℕ}
    (hi : 1 ≤ i) (him : i ≤ e.m)
    (hl : ∀ j : ℕ, 1 ≤ j → j ≤ e.m → 0 ≤ (e.ends j).1)
    (hdis : ((Finset.range (e.m + 2) : Set ℕ).PairwiseDisjoint e.band))
    (p : ℕ) (hp : p ∈ e.primes i k) (n : ℕ) :
    QuantSpec.previousWeight (e.old i h) (p * n) = QuantSpec.previousWeight (e.old i h) n ∧
    e.past (i - 1) h (p * n) * e.future i (p * n) =
      e.past (i - 1) h n * e.future i n := by
  have hpm := stage_primes_subset (hl i hi him) hp
  have hp' := band_primes hpm
  have hcop {j q : ℕ} (hj : j < e.m + 2) (hj' : j ≠ i + 1) (hq : q ∈ e.band j) :
      q.Coprime p := by
    have hd := hdis (Finset.mem_range.mpr hj) (Finset.mem_range.mpr (by omega)) hj'
    have hne : q ≠ p := by
      rintro rfl
      exact (Finset.disjoint_left.mp hd) hq hpm
    have hq' := band_primes hq
    exact hq'.coprime_iff_not_dvd.mpr
      (fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hq' hp').mp hdvd))
  have hbin (j : ℕ) (hj : 1 ≤ j) (hj' : j < i) :
      primeDrawWeight (e.primes j (h j)) (harmonicLaw (e.primes j (h j))) 2 (p * n) =
        primeDrawWeight (e.primes j (h j)) (harmonicLaw (e.primes j (h j))) 2 n :=
    primeDrawWeight_coprime_dilation _ _ _ _ _ (fun q hq =>
      hcop (by omega : j + 1 < e.m + 2) (by omega) (stage_primes_subset (hl j hj (by omega)) hq))
  have hband (j : ℕ) (hj : j < e.m + 2) (hj' : j ≠ i + 1) :
      bandWeight (e.band j) (p * n) = bandWeight (e.band j) n :=
    bandWeight_coprime_dilation _ _ _ (fun q hq => hcop hj hj' hq)
  constructor
  · unfold Stage.old
    split_ifs with hi'
    · exact hbin (i - 1) (by omega) (by omega)
    · rfl
  · congr 1
    · unfold Stage.past
      exact Finset.prod_congr rfl (fun j hj =>
        hbin j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega))
    · unfold Stage.future SchedSpec.productWeight
      rw [hband 0 (by omega) (by omega), hband 1 (by omega) (by omega)]
      congr 1
      exact Finset.prod_congr rfl (fun j hj => by
        have := Finset.mem_Icc.mp hj
        exact hband j (by omega) (by omega))

private theorem widthTendsto : Tendsto DownSpec.bandWidth atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop)

set_option maxHeartbeats 600000 in
theorem exactStage : exactStageStatement.{u,v} := by
  classical
  intro b₁ B₁ b₂ B a hE s₀ hs₀ N k d M basis F hF X H m t hSch
  have ha₀ := hE.2.2.2.2.1
  have htop : Tendsto (fun j => t j (m j)) atTop atTop := by
    refine tendsto_atTop.mpr (fun R => ?_)
    filter_upwards [scheduleGrowth hSch R] with j hj
    exact (le_max_right _ _).trans (hj.1 _ le_rfl)
  have hlim : Tendsto (fun x : ℝ => (1 + DownSpec.bandWidth x) ^ s₀) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).add widthTendsto).pow s₀
  have hwidth := hlim.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hwidth
  have hsmall : ∀ᶠ j in atTop, Real.exp (-(t j (m j) / 2)) ≤ a := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (htop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact hh.eventually (eventually_le_nhds ha₀)
  have hL : ∀ᶠ j in atTop, 1 < Real.log (X j) :=
    (Real.tendsto_log_atTop.comp hSch.1.1).eventually_gt_atTop 1
  have hdis := (Sched.bandAsymptotics b₁ B₁ b₂ B a hE X H m t hSch).1
  filter_upwards [hSch.2.2, scheduleGrowth hSch K, hsmall, hL, hdis, hSch.1.2.2] with j hj hg hsmall hL hdis hAdm
  intro i hi him k history
  dsimp only
  let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
  change e.good i k → (∀ l ∈ Finset.Ico 1 i, e.good l (history l)) → _
  intro hgood _ r α hr l hl b hb
  have hX' : 0 < X j := by
    obtain ⟨hH, hHX⟩ := hAdm
    exact hH.trans_le hHX
  have hend (v : ℕ) (hv : 1 ≤ v) (hvm : v ≤ m j) :
      1 < (e.ends v).1 ∧ (e.ends v).2 ≤ Real.log (X j) ^ (1 / 10 : ℝ) :=
    stage_ends hE hL hj (fun i hi => (le_max_left _ _).trans (hg.1 i hi)) hg.2 hsmall hv hvm
  have hP : 0 < e.left i k := stage_left_pos (zero_lt_one.trans (hend i hi him).1)
  have hY : 0 < e.scale i history := mul_pos hX'
    (Finset.prod_pos fun v hv => have hv' := Finset.mem_Ico.mp hv
                                 stage_left_pos (zero_lt_one.trans (hend v hv'.1 (by omega)).1))
  have hθ : 0 < e.heat := div_pos (Real.exp_pos _) hX'
  have hl₀ : 1 ≤ l := by
    rcases hl with rfl | hl
    · exact le_rfl
    · rw [hl]; change _ ≤ (if i < m j then 2 else s₀); split <;> omega
  have hls : l ≤ s₀ := by
    rcases hl with rfl | hl
    · omega
    · rw [hl]; change (if i < m j then 2 else s₀) ≤ _; split <;> omega
  have hlw : (1 + DownSpec.bandWidth (e.t i)) ^ l ≤ 2 :=
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.exp_nonneg _)) hls).trans
      (hK _ ((le_max_right _ _).trans (hg.1 i him)))
  let S := e.primes i k
  let W := QuantSpec.previousWeight (e.old i history)
  let D := fun n => e.past (i - 1) history n * e.future i n
  have hp (p : ℕ) (hpm : p ∈ S) :
      p.Prime ∧ e.left i k ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (1 + DownSpec.bandWidth (e.t i)) * e.left i k ∧
        (p : ℝ) ≤ Real.log (X j) ^ (B + 1) := by
    obtain ⟨hp, hp₁, hp₂, hp₃⟩ := mem_bin.mp hpm
    exact ⟨hp, hp₁.le, by rwa [mul_comm], (hp₂.trans (hend i hi him).2).trans
      (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1]))⟩
  have hb' (y) (hy : 0 < y) (n : ℤ) (hn : n ∈ (DownSpec.window e.heat y).integers) :
      ‖b y n‖ ≤ 1 :=
    Atoms.closedAtomHullUnitBound basis F (DownSpec.window e.heat y) hF
      (sampleOn (DownSpec.window e.heat y) (b y)) (hb.2.2 y hy) ⟨n, hn⟩
  have he := dilation e.heat (e.scale i history) (e.left i k) (DownSpec.bandWidth (e.t i))
    (Real.log (X j) ^ (B + 1)) S (harmonicLaw S) r α W D l b hθ hY hP (Real.exp_nonneg _)
    hl₀ hlw hp hr.2 (stage_invariant hi him (fun v hv hvm =>
      (zero_lt_one.trans (hend v hv hvm).1).le) hdis.1) hb.1 hb' hb.2.1
  refine he.trans ?_
  apply congrArg (fun D' => correlation e.heat D' r b)
  funext n
  rw [stage_past_split e i hi history n]
  unfold W D
  ring

/-- A geometric partition can lose at most one harmonic contribution per
insufficiently populated bin. The terms after the first telescope. -/
private theorem badMass_bound (lower upper t : ℝ) (hl : Real.exp 1 ≤ lower)
    (hu : lower < upper) (_ht : 0 < t) (hw : DownSpec.bandWidth t ≤ 1) :
    badMass lower upper t ≤
      (1 + 2 * (Real.log (Real.log upper) - Real.log (Real.log lower))) / t ^ 2 := by
  classical
  let u := DownSpec.bandWidth t
  let P := binLeft lower t
  let B := bin lower upper t
  have hu₀ : 0 < u := Real.exp_pos _
  have hq : 1 < 1 + u := by linarith
  have hl₀ : 0 < lower := (Real.exp_pos _).trans_le hl
  have hlog : 1 ≤ Real.log lower := by
    have he := Real.log_le_log (Real.exp_pos _) hl
    rwa [Real.log_exp] at he
  have hP₀ : P 0 = lower := by simp [P, binLeft]
  have hPstep (k) : P (k + 1) = P k * (1 + u) := by simp [P, binLeft, u, pow_succ, mul_assoc]
  have hmono : Monotone P := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hab) hl₀.le
  have hP (k) : 0 < P k := hl₀.trans_le (hP₀ ▸ hmono (Nat.zero_le k))
  have hPL (k) : 1 ≤ Real.log (P k) :=
    hlog.trans (Real.log_le_log hl₀ (hP₀ ▸ hmono (Nat.zero_le k)))
  have hbig : ∀ x : ℝ, ∃ k, x ≤ P k := by
    intro x
    have hlim : Tendsto P atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop hl₀
    exact (hlim.eventually_ge_atTop x).exists
  let N := Nat.find (hbig upper)
  have hN : upper ≤ P N := Nat.find_spec (hbig upper)
  have hN₀ : 0 < N := by
    by_contra! hn
    have he : N = 0 := by omega
    rw [he, hP₀] at hN
    exact (not_le_of_gt hu) hN
  have hNm : P (N - 1) < upper :=
    lt_of_not_ge (Nat.find_min (hbig upper) (by omega))
  have hcover (p : ℕ) (hp : p ∈ completePrimeBand lower upper) :
      ∃ k ∈ Finset.range N, p ∈ B k := by
    obtain ⟨hprime, hpl, hpu⟩ := (mem_completePrimeBand _ _ _).mp hp
    let n := Nat.find (hbig (p : ℝ))
    have hn : (p : ℝ) ≤ P n := Nat.find_spec (hbig _)
    have hn₀ : 0 < n := by
      by_contra! hh
      rw [show n = 0 by omega, hP₀] at hn
      exact (not_le_of_gt hpl) hn
    have hnN : n ≤ N := Nat.find_min' (hbig (p : ℝ)) (hpu.trans hN)
    have hlf : P (n - 1) < (p : ℝ) :=
      lt_of_not_ge (Nat.find_min (hbig (p : ℝ)) (by omega))
    refine ⟨n - 1, Finset.mem_range.mpr (by omega), mem_bin.mpr ⟨hprime, hlf, hpu, ?_⟩⟩
    change (p : ℝ) ≤ P (n - 1) * (1 + u)
    rw [← hPstep, show n - 1 + 1 = n by omega]
    exact hn
  let K := (Finset.range N).filter (fun k => ¬ retained lower upper t k)
  have hdis : (K : Set ℕ).PairwiseDisjoint B := by
    intro k hk l hl hkl
    have aux (a b : ℕ) (hab : a < b) : Disjoint (B a) (B b) := by
      apply Finset.disjoint_left.mpr
      intro p hpa hpb
      have ha := (mem_bin.mp hpa).2.2.2
      have hb := (mem_bin.mp hpb).2.1
      change (p : ℝ) ≤ P a * (1 + u) at ha
      rw [← hPstep] at ha
      exact (not_le_of_gt hb) (ha.trans (hmono hab))
    rcases lt_or_gt_of_ne hkl with h | h
    · exact aux _ _ h
    · exact (aux _ _ h).symm
  have hsub : (completePrimeBand lower upper).filter (fun p =>
      ¬ ∃ k, retained lower upper t k ∧ p ∈ B k) ⊆ K.biUnion B := by
    intro p hp
    obtain ⟨hp, hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk, hpk⟩ := hcover p hp
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr
      ⟨hk, fun hk' => hbad ⟨k, hk', hpk⟩⟩, hpk⟩
  have hbin (k) (hk : k ∈ K) : harmonicMass (B k) ≤ u / (t ^ 2 * Real.log (P k)) := by
    by_cases he : (B k).Nonempty
    · have hcard : ((B k).card : ℝ) ≤ u * P k / (t ^ 2 * Real.log (P k)) :=
        le_of_not_ge (fun hh => (Finset.mem_filter.mp hk).2 ⟨he, hh⟩)
      calc
        _ ≤ ∑ _ ∈ B k, 1 / P k := by
          unfold harmonicMass
          exact Finset.sum_le_sum (fun p hp =>
            one_div_le_one_div_of_le (hP k) (mem_bin.mp hp).2.1.le)
        _ = ((B k).card : ℝ) / P k := by simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply (div_le_iff₀ (hP k)).mpr
          convert hcard using 1
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [harmonicMass, Finset.sum_empty]
      exact div_nonneg hu₀.le (mul_nonneg (sq_nonneg _) (zero_le_one.trans (hPL k)))
  have hloginc : u / 2 ≤ Real.log (1 + u) := by
    have hh := Real.le_log_one_add_of_nonneg hu₀.le
    refine le_trans ?_ hh
    apply (le_div_iff₀ (by positivity : 0 < u + 2)).mpr
    have hProd := mul_le_mul_of_nonneg_left (show u ≤ 1 from hw) hu₀.le
    nlinarith
  have htel (k) :
      u / Real.log (P (k + 1)) ≤
        2 * (Real.log (Real.log (P (k + 1))) - Real.log (Real.log (P k))) := by
    let x := Real.log (P (k + 1))
    let y := Real.log (P k)
    have hx : 0 < x := zero_lt_one.trans_le (hPL (k + 1))
    have hy : 0 < y := zero_lt_one.trans_le (hPL k)
    have hxy : x - y = Real.log (1 + u) := by
      unfold x y
      rw [hPstep, Real.log_mul (hP k).ne' (by positivity : (1 + u) ≠ 0)]
      ring
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div, Real.log_div hx.ne' hy.ne',
      show 1 - y / x = (x - y) / x by field_simp] at hh
    have hmax : u ≤ 2 * (x - y) := by rw [hxy]; linarith
    change u / x ≤ 2 * (Real.log x - Real.log y)
    calc
      _ ≤ (2 * (x - y)) / x := div_le_div_of_nonneg_right hmax hx.le
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hbound : (∑ k ∈ Finset.range N, u / Real.log (P k)) ≤
      1 + 2 * (Real.log (Real.log upper) - Real.log (Real.log lower)) := by
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hN₀.ne'
    rw [hM, Finset.sum_range_succ']
    have hbase : u / Real.log (P 0) ≤ 1 := by
      apply (div_le_iff₀ (zero_lt_one.trans_le (hPL 0))).mpr
      simpa using (hw.trans (hPL 0))
    have hlog₁ : Real.log (Real.log (P M)) ≤ Real.log (Real.log upper) := by
      apply Real.log_le_log (zero_lt_one.trans_le (hPL M))
      apply Real.log_le_log (hP M)
      simpa [hM] using hNm.le
    calc
      _ ≤ (∑ k ∈ Finset.range M,
            2 * (Real.log (Real.log (P (k + 1))) - Real.log (Real.log (P k)))) + 1 :=
        add_le_add (Finset.sum_le_sum (fun k _ => htel k)) hbase
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => Real.log (Real.log (P k))) M, hP₀]
        linarith
  calc
    badMass lower upper t ≤ harmonicMass (K.biUnion B) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = ∑ k ∈ K, harmonicMass (B k) := by unfold harmonicMass; rw [Finset.sum_biUnion hdis]
    _ ≤ ∑ k ∈ Finset.range N, u / (t ^ 2 * Real.log (P k)) := by
      apply (Finset.sum_le_sum hbin).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ => div_nonneg hu₀.le (mul_nonneg (sq_nonneg _) (zero_le_one.trans (hPL k))))
    _ ≤ _ := by
      simp_rw [mul_comm (t ^ 2), ← div_div, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right hbound (sq_nonneg _)

set_option maxHeartbeats 400000 in
theorem loss : lossStatement := by
  classical
  intro b₁ B₁ b₂ B a hE
  have ha := hE.2.2.2.2.1
  have ha' := hE.2.2.2.2.2
  let D := Real.log (1 / (10 * a))
  have hD : 0 < D := Real.log_pos (by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith)
  let C := 6 + 2 * (1 + 2 * D) / D
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro X H m t hSch
  obtain ⟨_, _, _, _, hTop, hMid, _⟩ := Sched.bandAsymptotics b₁ B₁ b₂ B a hE X H m t hSch
  have heX : Tendsto (fun j => Real.log (X j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hSch.1.1
  have heL : ∀ᶠ j in atTop, 1 < Real.log (X j) := heX.eventually_gt_atTop _
  have heP : ∀ᶠ j in atTop, Real.exp 1 ≤ Real.log (X j) ^ a :=
    ((tendsto_rpow_atTop ha).comp heX).eventually_ge_atTop _
  have heM := hMid (1 / 2) (by norm_num)
  have heT := hTop.eventually (eventually_ge_nhds (show D / 2 < D by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (widthTendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [hSch.2.2, scheduleGrowth hSch K, heL, heP, heM, heT]
    with j hj hg hL hP hM hT
  intro i hi him
  dsimp only
  let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
  have ht₁ : 1 ≤ t j i := (le_max_left _ _).trans (hg.1 _ him)
  have ht : 0 < t j i := zero_lt_one.trans_le ht₁
  have hw := hK _ ((le_max_right _ _).trans (hg.1 _ him))
  have hC₁ : 6 ≤ C := by
    unfold C
    exact le_add_of_nonneg_right (by positivity)
  by_cases hlast : i = m j
  · subst i
    have hends : e.ends (m j) = (Real.log (X j) ^ a, Real.log (X j) ^ (1 / 10 : ℝ)) :=
      lastEndpoints hj.1
    change badMass (e.ends (m j)).1 (e.ends (m j)).2 (t j (m j)) ≤
      C / (t j (m j)) ^ 2 * harmonicMass (e.band (m j + 1))
    rw [hends]
    have hupper := Real.rpow_lt_rpow_of_exponent_lt hL ha'
    refine (badMass_bound _ _ _ hP hupper ht hw).trans ?_
    have hlog : 0 < Real.log (Real.log (X j)) := Real.log_pos hL
    have hdiff :
        Real.log (Real.log (Real.log (X j) ^ (1 / 10 : ℝ))) -
          Real.log (Real.log (Real.log (X j) ^ a)) = D := by
      rw [Real.log_rpow (zero_lt_one.trans hL), Real.log_rpow (zero_lt_one.trans hL),
        Real.log_mul (by norm_num : (1 / 10 : ℝ) ≠ 0) hlog.ne',
        Real.log_mul ha.ne' hlog.ne']
      unfold D
      rw [show (1 / (10 * a) : ℝ) = (1 / 10) / a by ring, Real.log_div (by norm_num) ha.ne']
      ring
    rw [hdiff, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hT' : D / 2 ≤ harmonicMass (e.band (m j + 1)) := hT
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ C * (D / 2) := by
        have he : C * (D / 2) = 3 * D + (1 + 2 * D) := by unfold C; field_simp; ring
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hT' hC
  · have hi' : i < m j := by omega
    have hends : e.ends i = (StartSpec.stageLength (t j i),
        StartSpec.stageLength (t j i + Real.sqrt (t j i))) := by
      change SchedSpec.endpoints b₁ B₁ b₂ B a (X j) (m j) (t j) (i + 1) = _
      rw [interiorEndpoints (by omega) (by omega), Nat.add_sub_cancel]
    change badMass (e.ends i).1 (e.ends i).2 (t j i) ≤
      C / (t j i) ^ 2 * harmonicMass (e.band (i + 1))
    rw [hends]
    have hs₀ := Real.sqrt_pos.2 ht
    have hs₁ : 1 ≤ Real.sqrt (t j i) := by
      simpa using Real.sqrt_le_sqrt ht₁
    have hlower : Real.exp 1 ≤ StartSpec.stageLength (t j i) :=
      Real.exp_le_exp.mpr (Real.one_le_exp_iff.mpr ht.le)
    have hupper : StartSpec.stageLength (t j i) <
        StartSpec.stageLength (t j i + Real.sqrt (t j i)) :=
      Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hs₀))
    refine (badMass_bound _ _ _ hlower hupper ht hw).trans ?_
    simp only [StartSpec.stageLength, Real.log_exp, add_sub_cancel_left]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hM' : |harmonicMass (e.band (i + 1)) / Real.sqrt (t j i) - 1| ≤ 1 / 2 := hM i hi hi'
    have hM'' : Real.sqrt (t j i) / 2 ≤ harmonicMass (e.band (i + 1)) := by
      have hh : (1 / 2 : ℝ) ≤ harmonicMass (e.band (i + 1)) / Real.sqrt (t j i) := by
        linarith [(abs_le.mp hM').1]
      have hh' := (le_div_iff₀ hs₀).mp hh
      linarith
    calc
      _ ≤ 6 * harmonicMass (e.band (i + 1)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (by linarith)

private theorem harmonic_bandLaw {lower upper t : ℝ} {k : ℕ}
    (hl : 0 < lower) (hu : DownSpec.bandWidth t ≤ 1)
    (hS : (bin lower upper t k).Nonempty) :
    DownSpec.bandLaw t (binLeft lower t k) (bin lower upper t k)
      (harmonicLaw (bin lower upper t k)) := by
  classical
  let S := bin lower upper t k
  let P := binLeft lower t k
  let M := harmonicMass S
  have hP : 0 < P := mul_pos hl (pow_pos (by unfold DownSpec.bandWidth; positivity) _)
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime ∧ P ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 2 * P ∧ (p : ℝ) ≤ (1 + DownSpec.bandWidth t) * P := by
    obtain ⟨h₁, h₂, _, h₄⟩ := mem_bin.mp hp
    have h₄' : (p : ℝ) ≤ (1 + DownSpec.bandWidth t) * P := by rwa [mul_comm]
    exact ⟨h₁, h₂.le, h₄'.trans (mul_le_mul_of_nonneg_right (by linarith) hP.le), h₄'⟩
  have hprime (p) (hpm : p ∈ S) := (hp p hpm).1
  have hM : 0 < M := harmonicMass_pos S hS hprime
  have hMc : M ≤ (S.card : ℝ) / P := by
    calc
      M ≤ ∑ _ ∈ S, 1 / P := Finset.sum_le_sum
        (fun p hp' => one_div_le_one_div_of_le hP (hp p hp').2.1)
      _ = _ := by simp [div_eq_mul_inv]
  have hMl : (S.card : ℝ) / (2 * P) ≤ M := by
    calc
      _ = ∑ _ ∈ S, 1 / (2 * P) := by simp [div_eq_mul_inv]
      _ ≤ M := Finset.sum_le_sum (fun p hp' =>
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (hprime p hp').pos) (hp p hp').2.2.1)
  refine ⟨⟨harmonicLaw_isProbabilityWeight S hS hprime, ?_⟩, fun p hp' => (hp p hp').2.2.2⟩
  intro p hp'
  obtain ⟨hp₀, hp₁, hp₂, _⟩ := hp p hp'
  have hpnpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp₀.pos
  have hSpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  change p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧
    1 / (2 * (S.card : ℝ)) ≤ 1 / ((p : ℝ) * M) ∧
    1 / ((p : ℝ) * M) ≤ 2 / (S.card : ℝ)
  refine ⟨hp₀, hp₁, hp₂, one_div_le_one_div_of_le (mul_pos hpnpos hM) ?_, ?_⟩
  · calc
      _ ≤ (2 * P) * ((S.card : ℝ) / P) :=
        mul_le_mul hp₂ hMc hM.le (by positivity)
      _ = _ := by field_simp
  · calc
      _ ≤ 1 / (P * ((S.card : ℝ) / (2 * P))) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul hp₁ hMl (by positivity) hpnpos.le)
      _ = _ := by field_simp

private theorem bin_ratio {lower upper t : ℝ} {k : ℕ} (hl : 1 < lower) (ht : 0 < t)
    (h : retained lower upper t k) :
    binLeft lower t k / ((bin lower upper t k).card : ℝ) ≤
      t ^ 2 * Real.log (binLeft lower t k) / DownSpec.bandWidth t := by
  let P := binLeft lower t k
  let M := ((bin lower upper t k).card : ℝ)
  let u := DownSpec.bandWidth t
  have hP : 1 < P := hl.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hl).le
    (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_nonneg _))))
  have hM : 0 < M := Nat.cast_pos.mpr h.1.card_pos
  have hu : 0 < u := Real.exp_pos _
  have hden : 0 < t ^ 2 * Real.log P := mul_pos (sq_pos_of_pos ht) (Real.log_pos hP)
  have hh : u * P / (t ^ 2 * Real.log P) ≤ M := h.2
  have hm := (div_le_iff₀ hden).mp hh
  change P / M ≤ t ^ 2 * Real.log P / u
  apply (div_le_div_iff₀ hM hu).mpr
  rwa [mul_comm P u, mul_comm (t ^ 2 * Real.log P) M]

private theorem eventual_log_bounds :
    ∀ᶠ x : ℝ in atTop, x ^ 2 ≤ Real.exp x ∧ Real.log x ^ (3 : ℕ) ≤ x := by
  have h₁ := (isLittleO_pow_exp_pos_mul_atTop 2 (b := 1) one_pos).bound (by norm_num : (0 : ℝ) < 1)
  have h₂ := (isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 by norm_num)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h₁, h₂, eventually_ge_atTop (1 : ℝ)] with x h₁ h₂ hx
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_of_pos (Real.exp_pos x)] at h₁
  have h₂' : |Real.log x ^ (3 : ℝ)| ≤ x := by
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using h₂
  refine ⟨h₁, ?_⟩
  have hh : Real.log x ^ (3 : ℝ) ≤ x := (le_abs_self _).trans h₂'
  rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hh

private theorem geometric_stage_sum {t : ℕ → ℝ} {m : ℕ} (ht : ∀ i ≤ m, 1 ≤ t i)
    (hg : ∀ i < m, 4 * t i ≤ t (i + 1)) {k : ℕ} (hk : k ≤ m) :
    ∑ l ∈ Finset.Ico 1 (k + 1), t l ≤ 2 * t k := by
  induction k with
  | zero => simp; linarith [ht 0 (by omega)]
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    linarith [ih (by omega), hg k (by omega), ht k (by omega)]

set_option maxHeartbeats 450000 in
theorem earlyCost : earlyCostStatement := by
  classical
  intro b₁ B₁ b₂ B a hE X H m t hSch ε hε
  have hsmall :
      ∀ᶠ x : ℝ in atTop, 160 * Real.log (Real.log x) ^ (2 : ℕ) ≤ ε * Real.log x := by
    have hh := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
      (show 0 < ε / 160 by positivity)
    filter_upwards [Real.tendsto_log_atTop.eventually hh,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hx₁
    have hh : |Real.log (Real.log x) ^ (2 : ℝ)| ≤ ε / 160 * Real.log x := by
      simpa only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hx₁)] using hx
    have hh' := (le_abs_self _).trans hh
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hh'
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventual_log_bounds.and (hsmall.and
      (widthTendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))))
  filter_upwards [hSch.2.2, scheduleGrowth hSch (max K 4)] with j hj hg
  intro i hi him history
  dsimp only
  let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
  intro hHist
  have htemp (l : ℕ) (hl : l ≤ m j) : 1 ≤ t j l ∧ K ≤ t j l :=
    ⟨(le_max_left _ _).trans (hg.1 _ hl), (le_max_left K 4).trans ((le_max_right _ _).trans (hg.1 _ hl))⟩
  have hcost (l) (hl : l ∈ Finset.Ico 1 (i - 1)) :
      Real.log (secondMain (e.primes l (history l))
        (harmonicLaw (e.primes l (history l)))) ≤ 20 * t j l := by
    have hh := Finset.mem_Ico.mp hl
    have hll : l < m j := by omega
    have hends : e.ends l = (StartSpec.stageLength (t j l),
        StartSpec.stageLength (t j l + Real.sqrt (t j l))) := by
      change SchedSpec.endpoints b₁ B₁ b₂ B a (X j) (m j) (t j) (l + 1) = _
      rw [interiorEndpoints (by omega) (by omega), Nat.add_sub_cancel]
    let T := t j l
    let P := e.left l (history l)
    let S := e.primes l (history l)
    have hT : 1 ≤ T := (htemp l hll.le).1
    obtain ⟨⟨hpow, hlog⟩, _, hw⟩ := hK T (htemp l hll.le).2
    have hgood := hHist l (Finset.mem_Ico.mpr ⟨hh.1, by omega⟩)
    have hlow : 1 < (e.ends l).1 := by rw [hends]; exact Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    have hP : 1 < P := hlow.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hlow).le
       (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_nonneg _))))
    have hlaw : DownSpec.bandLaw T P S (harmonicLaw S) :=
      harmonic_bandLaw (zero_lt_one.trans hlow) hw hgood.1
    have hPr : P ≤ StartSpec.stageLength (T + Real.sqrt T) := by
      obtain ⟨p, hp⟩ := hgood.1
      obtain ⟨_, hp₁, hp₂, _⟩ := mem_bin.mp hp
      change (p : ℝ) ≤ (e.ends l).2 at hp₂
      exact hp₁.le.trans (by simpa [hends] using hp₂)
    have hlogP : Real.log P ≤ Real.exp (T + Real.sqrt T) := by
      simpa only [StartSpec.stageLength, Real.log_exp] using Real.log_le_log (zero_lt_one.trans hP) hPr
    have hR : P / (S.card : ℝ) ≤ Real.exp (4 * T) := by
      refine (bin_ratio hlow (zero_lt_one.trans_le hT) hgood).trans ?_
      change T ^ 2 * Real.log P / DownSpec.bandWidth T ≤ _
      rw [DownSpec.bandWidth, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      calc
        _ ≤ (Real.exp T * Real.exp (T + Real.sqrt T)) * Real.exp T :=
          mul_le_mul (mul_le_mul hpow hlogP (Real.log_nonneg hP.le) (Real.exp_nonneg _))
            (Real.exp_le_exp.mpr hlog) (by positivity) (by positivity)
        _ ≤ _ := by simp only [← Real.exp_add, Real.exp_le_exp]; linarith [sqrt_le_self hT]
    have hbound := secondMain_bound P S (harmonicLaw S) hP.le hlaw.1
    have hp' : 0 < secondMain S (harmonicLaw S) := by
      let A := Fintype.piFinset fun _ : Fin 2 => S
      let c (p : Fin 2 → ℕ) := ∏ j, harmonicLaw S (p j)
      have hc : ∑ p ∈ A, c p = 1 := by
        simp only [A, c, ← Finset.prod_univ_sum, hlaw.1.1.2, Finset.prod_const_one]
      have hsum : 1 ≤ secondMain S (harmonicLaw S) := by
        calc
          1 = ∑ p ∈ A, ∑ q ∈ A, c p * c q := by simp only [← Finset.mul_sum, hc, mul_one]
          _ ≤ _ := by
            unfold secondMain
            apply Finset.sum_le_sum
            intro p hp
            apply Finset.sum_le_sum
            intro q hq
            have nonneg (p) (hp : p ∈ A) : 0 ≤ c p :=
              Finset.prod_nonneg (fun j _ => hlaw.1.1.1 _ (Fintype.mem_piFinset.mp hp j))
            have hpos : 0 < ∏ j, p j := Finset.prod_pos (fun j _ =>
              (hlaw.1.2 _ (Fintype.mem_piFinset.mp hp j)).1.pos)
            exact le_mul_of_one_le_right (mul_nonneg (nonneg p hp) (nonneg q hq))
              (by exact_mod_cast Nat.gcd_pos_of_pos_left (∏ j, q j) hpos)
      exact zero_lt_one.trans_le hsum
    have hR₂ : 1 + P / (S.card : ℝ) ≤ 2 * Real.exp (4 * T) := by
      linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 4 * T by linarith)]
    have hKexp : (1024 : ℝ) ≤ Real.exp (4 * T) := by
      have htbig : 4 ≤ T :=
        (le_max_right K 4).trans ((le_max_right _ _).trans (hg.1 _ hll.le))
      have habs : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      calc
        _ ≤ Real.exp 1 ^ (10 : ℕ) := by
          exact_mod_cast (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) habs 10)
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    apply (Real.log_le_iff_le_exp hp').mpr
    calc
      _ ≤ 64 * (2 * Real.exp (4 * T)) ^ (4 : ℕ) :=
        hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR₂ _) (by norm_num))
      _ = 1024 * Real.exp (16 * T) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (4 * T) * Real.exp (16 * T) := mul_le_mul_of_nonneg_right hKexp (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  change (∑ l ∈ Finset.Ico 1 (i - 1), _) ≤ ε * Real.log (t j i)
  by_cases hi₂ : i ≤ 2
  · have hEmpty : Finset.Ico 1 (i - 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hEmpty, Finset.sum_empty]
    exact mul_nonneg hε.le (Real.log_nonneg (htemp i him).1)
  · have hprev : (t j (i - 2)) = (Real.log (t j (i - 1))) ^ 2 := by
      simpa only [show i - 2 + 1 = i - 1 by omega] using (hj.2.2.2.1 (i - 2) (by omega)).1
    have hcurr : (t j (i - 1)) = (Real.log (t j i)) ^ 2 := by
      simpa only [show i - 1 + 1 = i by omega] using (hj.2.2.2.1 (i - 1) (by omega)).1
    have ht₁ : 1 < t j i := by
      have hh := hg.2 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hh
      linarith [(htemp (i - 1) (by omega)).1]
    have hte : t j (i - 2) = 4 * (Real.log (Real.log (t j i))) ^ 2 := by
      rw [hprev, hcurr, Real.log_pow, Nat.cast_ofNat]
      ring
    have hsm := ((hK _ (htemp i him).2).2.1)
    calc
      _ ≤ ∑ l ∈ Finset.Ico 1 (i - 1), 20 * t j l := Finset.sum_le_sum hcost
      _ ≤ 20 * (2 * t j (i - 2)) := by
        rw [← Finset.mul_sum, show i - 1 = i - 2 + 1 by omega]
        exact mul_le_mul_of_nonneg_left
          (geometric_stage_sum (fun v hv => (htemp v hv).1) hg.2 (by omega)) (by norm_num)
      _ ≤ _ := by rw [hte]; linarith

open private earlierLog from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched

private theorem prior_logs {e : Stage} {i : ℕ} (_hi : 1 ≤ i) (him : i ≤ e.m)
    (hT : ∀ k ≤ e.m, 4 ≤ e.t k) (hg : ∀ k < e.m, 4 * e.t k ≤ e.t (k + 1))
    (history : ℕ → ℕ) (hHistory : ∀ l ∈ Finset.Ico 1 i, e.good l (history l)) :
    (∑ l ∈ Finset.Ico 1 i, Real.log (e.left l (history l))) ≤ Real.exp (e.t i / 2) := by
  have hearlier := earlierLog (m := i) (t := e.t)
    (fun k hk => hT k (hk.trans him)) (fun k hk => hg k (hk.trans_le him))
  calc
    _ ≤ ∑ l ∈ Finset.Ico 1 i, Real.exp (e.t l + Real.sqrt (e.t l)) := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨hl₁, hl₂⟩ := Finset.mem_Ico.mp hl
      have hends : e.ends l = (StartSpec.stageLength (e.t l),
          StartSpec.stageLength (e.t l + Real.sqrt (e.t l))) := by
        unfold Stage.ends
        rw [interiorEndpoints (by omega) (by omega), Nat.add_sub_cancel]
      have hlower : 0 < (e.ends l).1 := by rw [hends]; exact Real.exp_pos _
      have hleft := stage_left_pos (k := history l) hlower
      obtain ⟨p, hp⟩ := (hHistory l hl).1
      obtain ⟨_, hp₁, hp₂, _⟩ := mem_bin.mp hp
      have hup : e.left l (history l) ≤ StartSpec.stageLength (e.t l + Real.sqrt (e.t l)) :=
        hp₁.le.trans (by simpa [hends] using hp₂)
      simpa only [StartSpec.stageLength, Real.log_exp] using Real.log_le_log hleft hup
    _ = ∑ l ∈ Finset.Ico 2 (i + 1), Real.exp (e.t (l - 1) + Real.sqrt (e.t (l - 1))) := by
      have hh := Finset.sum_Ico_add (fun l : ℕ => Real.exp
        (e.t (l - 1) + Real.sqrt (e.t (l - 1)))) 1 i 1
      rw [add_comm] at hh
      simpa only [Nat.add_sub_cancel_left] using hh
    _ ≤ _ := hearlier

private theorem stage_growth_bounds {e : Stage} {H K : ℝ}
    (hE : SchedSpec.fixedExponents e.b₁ e.B₁ e.b₂ e.B e.a) (hX : 0 < e.X)
    (hL : 1 < Real.log e.X) (hSch : StartSpec.IsSchedule e.X H e.m e.t)
    (hl : ∀ j ≤ e.m, 4 ≤ e.t j) (hg : ∀ j < e.m, 4 * e.t j ≤ e.t (j + 1))
    (ha : Real.exp (-(e.t e.m / 2)) ≤ e.a)
    {i : ℕ} (hi : 1 ≤ i) (him : i ≤ e.m) (k : ℕ) (history : ℕ → ℕ)
    (hgood : e.good i k) (hHistory : ∀ l ∈ Finset.Ico 1 i, e.good l (history l))
    (hK : |Real.log e.a| ≤ K) (hK' : |Real.log (1 / 10 : ℝ)| ≤ K) :
    let Y := e.scale i history
    let h := e.heat * Y
    let P := e.left i k
    let R := e.left (i - 1) (history (i - 1))
    let t := e.t i
    let v := e.t (i - 1)
    1 < P ∧ P ≤ Real.log e.X ^ (1 / 10 : ℝ) ∧
    |Real.log (Real.log P) - t| ≤ (1 + K) * (Real.sqrt t + 1) ∧
    e.X ≤ Y ∧ Y ≤ e.X * Real.log e.X ∧
    Real.exp v ≤ Real.log h ∧ Real.log h ≤ 3 * Real.exp (v + Real.sqrt v) ∧
    (1 < i → Real.exp v ≤ Real.log R ∧
      0 ≤ Real.log h - Real.log R ∧
      Real.log h - Real.log R ≤ 2 * Real.exp (v / 2)) := by
  classical
  dsimp only
  have hull (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ e.m) :
      1 < (e.ends j).1 ∧ (e.ends j).2 ≤ Real.log e.X ^ (1 / 10 : ℝ) :=
    stage_ends hE hL hSch (fun j hj => (by norm_num : (1 : ℝ) ≤ 4).trans (hl j hj)) hg ha hj hjm
  have hp (j k : ℕ) (hj : 1 ≤ j) (hjm : j ≤ e.m) (h : e.good j k) :
      (e.ends j).1 ≤ e.left j k ∧ e.left j k ≤ (e.ends j).2 := by
    constructor
    · exact le_mul_of_one_le_right (zero_lt_one.trans (hull j hj hjm).1).le
        (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_nonneg _)))
    · obtain ⟨p, hp⟩ := h.1
      have hh := mem_bin.mp hp
      exact hh.2.1.le.trans hh.2.2.1
  obtain ⟨hPl, hPu⟩ := hp i k hi him hgood
  have hP₁ := (hull i hi him).1.trans_le hPl
  have hP' := hPu.trans (hull i hi him).2
  have hlogmon {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
      Real.log (Real.log A) ≤ Real.log (Real.log B) :=
    Real.log_le_log (Real.log_pos hA) (Real.log_le_log (zero_lt_one.trans hA) hAB)
  have hlogP : |Real.log (Real.log (e.left i k)) - e.t i| ≤
      (1 + K) * (Real.sqrt (e.t i) + 1) := by
    have hl := hlogmon (hull i hi him).1 hPl
    have hu := hlogmon hP₁ hPu
    have ht₀ : 0 ≤ Real.sqrt (e.t i) := Real.sqrt_nonneg _
    have hK₀ : 0 ≤ K := (abs_nonneg _).trans hK
    by_cases hl' : i = e.m
    · subst i
      have he : e.ends e.m = (Real.log e.X ^ e.a, Real.log e.X ^ (1 / 10 : ℝ)) :=
        lastEndpoints hSch.1
      rw [he] at hl hu
      have hh (b : ℝ) (hb : 0 < b) :
          Real.log (Real.log (Real.log e.X ^ b)) = e.t e.m + Real.log b := by
        rw [Real.log_rpow (zero_lt_one.trans hL), Real.log_mul hb.ne' (Real.log_pos hL).ne',
          hSch.2.1, add_comm]
      rw [hh _ hE.2.2.2.2.1] at hl
      rw [hh _ (by norm_num)] at hu
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith only [hl, (abs_le.mp hK).1, ht₀, hK₀, mul_nonneg ht₀ hK₀]
      · nlinarith only [hu, (abs_le.mp hK').2, ht₀, hK₀, mul_nonneg ht₀ hK₀]
    · have he : e.ends i = (StartSpec.stageLength (e.t i),
          StartSpec.stageLength (e.t i + Real.sqrt (e.t i))) := by
        unfold Stage.ends
        rw [interiorEndpoints (by omega) (by omega), Nat.add_sub_cancel]
      rw [he] at hl hu
      simp only [StartSpec.stageLength, Real.log_exp] at hl hu
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith only [hl, ht₀, hK₀, mul_nonneg ht₀ hK₀]
      · nlinarith only [hu, ht₀, hK₀, mul_nonneg ht₀ hK₀]
  have hpast (l : ℕ) (hl' : l ∈ Finset.Ico 1 i) : 1 < e.left l (history l) := by
    have hh := Finset.mem_Ico.mp hl'
    exact (hull l hh.1 (by omega)).1.trans_le (hp l _ hh.1 (by omega) (hHistory l hl')).1
  have hprod : 0 < ∏ l ∈ Finset.Ico 1 i, e.left l (history l) :=
    Finset.prod_pos (fun l hl => zero_lt_one.trans (hpast l hl))
  have hlogprod : Real.log (∏ l ∈ Finset.Ico 1 i, e.left l (history l)) =
      ∑ l ∈ Finset.Ico 1 i, Real.log (e.left l (history l)) :=
    Real.log_prod (fun l hl => (zero_lt_one.trans (hpast l hl)).ne')
  have hpre := prior_logs hi him hl hg history hHistory
  have hℓeq : Real.exp (e.t e.m) = Real.log (Real.log e.X) := by
    rw [hSch.2.1, Real.exp_log (Real.log_pos hL)]
  have hlogY : e.scale i history ≤ e.X * Real.log e.X := by
    unfold Stage.scale
    apply mul_le_mul_of_nonneg_left _ hX.le
    apply (Real.log_le_log_iff hprod (zero_lt_one.trans hL)).mp
    rw [hlogprod, ← hℓeq]
    refine hpre.trans (Real.exp_le_exp.mpr ?_)
    have hmo := monoStages (fun j hj => (by norm_num : (1 : ℝ) ≤ 4).trans (hl j hj)) hg him le_rfl
    linarith [hl i him]
  have hY₀ : e.X ≤ e.scale i history :=
    le_mul_of_one_le_right hX.le (Finset.one_le_prod₀ (fun l hl => (hpast l hl).le))
  have hh : Real.log (e.heat * e.scale i history) =
      Real.exp (e.t 0) + ∑ l ∈ Finset.Ico 1 i, Real.log (e.left l (history l)) := by
    unfold Stage.heat Stage.scale
    rw [show StartSpec.stageLength (e.t 0) / e.X *
        (e.X * ∏ j ∈ Finset.Ico 1 i, e.left j (history j)) =
        StartSpec.stageLength (e.t 0) * ∏ j ∈ Finset.Ico 1 i, e.left j (history j) by
          field_simp]
    unfold StartSpec.stageLength
    rw [Real.log_mul (Real.exp_pos _).ne' hprod.ne', hlogprod, Real.log_exp]
  refine ⟨hP₁, hP', hlogP, hY₀, hlogY, ?_⟩
  by_cases hi' : 1 < i
  · have hpast' : e.good (i - 1) (history (i - 1)) := hHistory _
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hends : e.ends (i - 1) = (StartSpec.stageLength (e.t (i - 1)),
        StartSpec.stageLength (e.t (i - 1) + Real.sqrt (e.t (i - 1)))) := by
      unfold Stage.ends
      rw [interiorEndpoints (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨hrl, hru⟩ := hp (i - 1) _ (by omega) (by omega) hpast'
    rw [hends] at hrl hru
    have hr₁ : Real.exp (e.t (i - 1)) ≤ Real.log (e.left (i - 1) (history (i - 1))) := by
      simpa only [StartSpec.stageLength, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hrl
    have hr₂ : Real.log (e.left (i - 1) (history (i - 1))) ≤
        Real.exp (e.t (i - 1) + Real.sqrt (e.t (i - 1))) := by
      simpa only [StartSpec.stageLength, Real.log_exp] using
        Real.log_le_log ((Real.exp_pos _).trans_le hrl) hru
    have hhist' (l : ℕ) (hl : l ∈ Finset.Ico 1 (i - 1)) := hHistory l
      (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, by have := (Finset.mem_Ico.mp hl).2; omega⟩)
    have hpre' := prior_logs (show 1 ≤ i - 1 by omega) (show i - 1 ≤ e.m by omega) hl hg history hhist'
    have h₀ : Real.exp (e.t 0) ≤ Real.exp (e.t (i - 1) / 2) := by
      apply Real.exp_le_exp.mpr
      have ht := hg 0 (by omega)
      have hm := monoStages (fun j hj => (by norm_num : (1 : ℝ) ≤ 4).trans (hl j hj))
        hg (show 1 ≤ i - 1 by omega) (show i - 1 ≤ e.m by omega)
      linarith [hl 0 (by omega)]
    have hsplit : (∑ l ∈ Finset.Ico 1 i, Real.log (e.left l (history l))) =
        (∑ l ∈ Finset.Ico 1 (i - 1), Real.log (e.left l (history l))) +
          Real.log (e.left (i - 1) (history (i - 1))) := by
      conv_lhs => arg 1; rw [show i = i - 1 + 1 by omega]
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ i - 1)]
    rw [hsplit] at hh
    have hnon : 0 ≤ ∑ l ∈ Finset.Ico 1 (i - 1), Real.log (e.left l (history l)) :=
      Finset.sum_nonneg (fun l hl' => Real.log_nonneg (hpast l
        (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl').1,
          by have := (Finset.mem_Ico.mp hl').2; omega⟩)).le)
    have hb : Real.exp (e.t (i - 1) / 2) ≤ Real.exp (e.t (i - 1) + Real.sqrt (e.t (i - 1))) :=
      Real.exp_le_exp.mpr (by linarith [hl (i - 1) (by omega), Real.sqrt_nonneg (e.t (i - 1))])
    refine ⟨?_, ?_, fun _ => ⟨hr₁, ?_, ?_⟩⟩ <;>
      linarith only [hh, hr₁, hr₂, h₀, hpre', hnon, hb, Real.exp_nonneg (e.t 0)]
  · have he : i = 1 := by omega
    subst i
    have he' : Real.log (e.heat * e.scale 1 history) = Real.exp (e.t 0) := by simpa using hh
    simp only [Nat.sub_self, he']
    refine ⟨le_rfl, ?_, fun h => (lt_irrefl _ h).elim⟩
    have hle : Real.exp (e.t 0) ≤ Real.exp (e.t 0 + Real.sqrt (e.t 0)) :=
      Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (e.t 0)])
    linarith [Real.exp_nonneg (e.t 0 + Real.sqrt (e.t 0))]

private theorem ratio_exp_bound {P T K : ℝ} {S : Finset ℕ}
    (hP : 1 < P) (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hlogP : |Real.log (Real.log P) - T| ≤ (1 + K) * (Real.sqrt T + 1))
    (hRatio : P / (S.card : ℝ) ≤ T ^ 2 * Real.log P / DownSpec.bandWidth T)
    (hpow : T ^ 2 ≤ Real.exp T) (hlog : Real.log T ^ (3 : ℕ) ≤ T) :
    P / (S.card : ℝ) ≤ Real.exp ((5 + 2 * K) * T) := by
  have hbound : Real.log (Real.log P) ≤ (3 + 2 * K) * T := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show Real.sqrt T + 1 ≤ 2 * T by linarith [sqrt_le_self hT])
      (show 0 ≤ 1 + K by linarith)
    linarith [(abs_le.mp hlogP).2]
  have hlogP' := (Real.log_le_iff_le_exp (Real.log_pos hP)).mp hbound
  calc
    _ ≤ T ^ 2 * Real.log P / DownSpec.bandWidth T := hRatio
    _ ≤ Real.exp T * Real.exp ((3 + 2 * K) * T) * Real.exp T := by
      rw [DownSpec.bandWidth, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      exact mul_le_mul (mul_le_mul hpow hlogP' (Real.log_nonneg hP.le) (Real.exp_nonneg _))
        (Real.exp_le_exp.mpr hlog) (by positivity) (by positivity)
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 1000000 in
theorem scale : scaleStatement := by
  classical
  intro b₁ B₁ b₂ B a hE X H m t hSch i k history e hAd
  let T := fun j => t j (i j)
  let Y := fun j => (e j).scale (i j) (history j)
  let h := fun j => (e j).heat * Y j
  let P := fun j => (e j).left (i j) (k j)
  let S := fun j => (e j).primes (i j) (k j)
  let v := fun j => t j (i j - 1)
  let R := fun j => (e j).left (i j - 1) (history j (i j - 1))
  let S₀ := fun j => (e j).primes (i j - 1) (history j (i j - 1))
  let K := |Real.log a| + |Real.log (1 / 10 : ℝ)|
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hT : Tendsto T atTop atTop := by
    apply tendsto_atTop.mpr
    intro U
    filter_upwards [hAd, scheduleGrowth hSch U] with j hj hg
    exact (le_max_right _ _).trans (hg.1 _ hj.2.1)
  have hv : Tendsto v atTop atTop := by
    apply tendsto_atTop.mpr
    intro U
    filter_upwards [hAd, scheduleGrowth hSch U] with j hj hg
    exact (le_max_right _ _).trans (hg.1 _ (by have := hj.2.1; omega))
  have htop : Tendsto (fun j => t j (m j)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro U
    filter_upwards [scheduleGrowth hSch U] with j hj
    exact (le_max_right _ _).trans (hj.1 _ le_rfl)
  have hsmall : ∀ᶠ j in atTop, Real.exp (-(t j (m j) / 2)) ≤ a := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (htop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact hh.eventually (eventually_le_nhds hE.2.2.2.2.1)
  obtain ⟨C, hC⟩ := eventually_atTop.mp
    (eventual_log_bounds.and
      (widthTendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))))
  have hall : ∀ᶠ j in atTop, ∀ l ≤ m j, max 4 (5 + 2 * K) ≤ t j l ∧
        ((t j l) ^ 2 ≤ Real.exp (t j l) ∧ Real.log (t j l) ^ (3 : ℕ) ≤ t j l) ∧
        DownSpec.bandWidth (t j l) ≤ 1 := by
    filter_upwards [scheduleGrowth hSch (max (max 4 (5 + 2 * K)) C)] with j h l hl
    have hh := (le_max_right _ _).trans (h.1 l hl)
    exact ⟨(le_max_left _ _).trans hh, hC _ ((le_max_right _ _).trans hh)⟩
  have hLc := (Real.tendsto_log_atTop.comp hSch.1.1).eventually_gt_atTop 1
  have hdata : ∀ᶠ j in atTop,
      1 < X j ∧ 1 < Real.log (X j) ∧ 0 < (e j).heat ∧ (e j).heat ≤ 1 ∧
      ∀ l p, 1 ≤ l → l ≤ m j → (e j).good l p →
      ∀ hist, (∀ b ∈ Finset.Ico 1 l, (e j).good b (hist b)) →
      let Y := (e j).scale l hist
      let h := (e j).heat * Y
      let P := (e j).left l p
      let R := (e j).left (l - 1) (hist (l - 1))
      let Q := (e j).primes l p
      let t' := t j l
      let v' := t j (l - 1)
      1 < P ∧ P ≤ Real.log (X j) ^ (1 / 10 : ℝ) ∧
      |Real.log (Real.log P) - t'| ≤ (1 + K) * (Real.sqrt t' + 1) ∧
      DownSpec.bandLaw t' P Q (harmonicLaw Q) ∧
      P / (Q.card : ℝ) ≤ Real.exp (t' ^ (2 : ℕ)) ∧
      X j ≤ Y ∧ Y ≤ X j * Real.log (X j) ∧
      Real.exp v' ≤ Real.log h ∧ Real.log h ≤ 3 * Real.exp (v' + Real.sqrt v') ∧
      (1 < l → Real.exp v' ≤ Real.log R ∧ 0 ≤ Real.log h - Real.log R ∧
        Real.log h - Real.log R ≤ 2 * Real.exp (v' / 2)) := by
    filter_upwards [hSch.1.2.2, hSch.2.2, hLc, hsmall, hall,
      scheduleGrowth hSch 4] with j hAdm hj hL ha hjT hg
    change 1 < Real.log (X j) at hL
    have hX : 0 < X j := hAdm.1.trans_le hAdm.2
    have hX' : 1 < X j := by
      by_contra! hh
      linarith [Real.log_nonpos hX.le hh]
    have hheat₀ : 0 < (e j).heat := div_pos (Real.exp_pos _) hX
    have hheat : (e j).heat ≤ 1 := by
      apply (div_le_iff₀ hX).mpr
      rw [one_mul]
      exact hj.2.2.2.2.1.trans ((Real.sqrt_le_sqrt hAdm.2).trans (sqrt_le_self hX'.le))
    refine ⟨hX', hL, hheat₀, hheat, ?_⟩
    intro l p hl hlm hp hist hhist
    have h4 (k : ℕ) (hk : k ≤ m j) : 4 ≤ t j k := (le_max_right _ _).trans (hg.1 _ hk)
    have hb := stage_growth_bounds (e := e j) hE hX hL hj h4 hg.2 ha hl hlm p hist hp hhist
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    obtain ⟨hp₁, hp₂, hp₃, hy₁, hy₂, hh₁, hh₂, hOld⟩ := hb
    obtain ⟨ht, ⟨ht₁, ht₂⟩, hw⟩ := hjT l hlm
    have hlower := (stage_ends (e := e j) hE hL hj (fun i hi => (by norm_num : (1 : ℝ) ≤ 4).trans (h4 i hi))
      hg.2 ha hl hlm).1
    have ht₀ : 1 ≤ t j l := (by norm_num : (1 : ℝ) ≤ 4).trans ((le_max_left _ _).trans ht)
    have hlaw := harmonic_bandLaw (zero_lt_one.trans hlower) hw hp.1
    have hratio := ratio_exp_bound hp₁ ht₀ hK₀ hp₃ (bin_ratio hlower (zero_lt_one.trans_le ht₀) hp) ht₁ ht₂
    have hratio' := hratio.trans (Real.exp_le_exp.mpr (show (5 + 2 * K) * t j l ≤ (t j l) ^ 2 by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ht) (zero_le_one.trans ht₀)))
    exact ⟨hp₁, hp₂, hp₃, hlaw, hratio', hy₁, hy₂, hh₁, hh₂, hOld⟩
  have hcur := hAd.and hdata
  have hbase : ∀ᶠ j in atTop, 1 < h j ∧ 1 < P j ∧ Real.exp (v j) ≤ Real.log (h j) ∧
      Real.log (h j) ≤ 3 * Real.exp (v j + Real.sqrt (v j)) ∧ v j = Real.log (T j) ^ (2 : ℕ) := by
    filter_upwards [hcur, hSch.2.2] with j hj hs
    obtain ⟨ha, hd⟩ := hj
    have hh := hd.2.2.2.2 (i j) (k j) ha.1 ha.2.1 ha.2.2.1 (history j) ha.2.2.2
    have hv : v j = Real.log (T j) ^ (2 : ℕ) := by
      simpa only [T, v, show i j - 1 + 1 = i j by omega] using
        (hs.2.2.2.1 (i j - 1) (by omega)).1
    exact ⟨((Real.log_pos_iff (mul_nonneg hd.2.2.1.le ((zero_lt_one.trans hd.1).trans_le hh.2.2.2.2.2.1).le)).mp
        ((Real.exp_pos _).trans_le hh.2.2.2.2.2.2.2.1)),
      hh.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.1, hv⟩
  have hloglim : Tendsto (fun j => Real.log (Real.log (h j)) / (Real.log (T j)) ^ (2 : ℕ))
      atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hzero : Tendsto (fun j => (Real.sqrt (v j))⁻¹ + Real.log 3 * (v j)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hv)).add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hv) :
          Tendsto (fun j => Real.log 3 * (v j)⁻¹) atTop (𝓝 (Real.log 3 * 0)))
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hzero
    filter_upwards [hbase, hv.eventually_gt_atTop 0] with j hj hvj
    obtain ⟨hh, hp, hb₁, hb₂, he⟩ := hj
    have hl₁ : v j ≤ Real.log (Real.log (h j)) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hb₁
    have hl₂ : Real.log (Real.log (h j)) ≤ Real.log 3 + (v j + Real.sqrt (v j)) := by
      simpa only [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
        using Real.log_le_log (Real.log_pos hh) hb₂
    rw [← he, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hvj).mpr (by linarith)))]
    have hroot := Real.sqrt_pos.2 hvj
    have hrat : Real.sqrt (v j) / (v j) = (Real.sqrt (v j))⁻¹ := by
      conv_lhs => arg 2; rw [← Real.sq_sqrt hvj.le, pow_two]
      exact div_mul_cancel_left₀ hroot.ne' _
    calc
      _ ≤ (Real.sqrt (v j) + Real.log 3) / v j := by
        rw [← div_self hvj.ne', ← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hvj.le
      _ = _ := by rw [add_div, hrat, div_eq_mul_inv]
  have hreg : QuantSpec.LocalScale atTop T h P X S (fun j => harmonicLaw (S j)) := by
    refine ⟨⟨hT, hbase.mono (fun _ hj => ⟨hj.1, hj.2.1⟩), hloglim, 1 + K,
      by positivity, ?_⟩, 2, by norm_num, ?_⟩
    · filter_upwards [hcur] with j hj
      exact (hj.2.2.2.2.2 _ _ hj.1.1 hj.1.2.1 hj.1.2.2.1 _ hj.1.2.2.2).2.2.1
    · filter_upwards [hcur] with j hj
      have hc := hj.2.2.2.2.2 _ _ hj.1.1 hj.1.2.1 hj.1.2.2.1 _ hj.1.2.2.2
      refine ⟨hj.2.1, hc.2.1.trans
        (Real.rpow_le_rpow_of_exponent_le hj.2.2.1.le (by norm_num)), hc.2.2.2.1.1, ?_⟩
      have hpos : 0 < ((S j).card : ℝ) := Nat.cast_pos.mpr hj.1.2.2.1.1.card_pos
      have he := (div_le_iff₀ hpos).mp hc.2.2.2.2.1
      rw [show T j ^ (2 : ℝ) = T j ^ (2 : ℕ) by norm_cast, Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using he)
  refine ⟨hreg, ?_, ?_, ?_⟩
  · filter_upwards [hcur] with j hj
    have hc := hj.2.2.2.2.2 _ _ hj.1.1 hj.1.2.1 hj.1.2.2.1 _ hj.1.2.2.2
    exact ⟨hj.2.2.2.1, hj.2.2.2.2.1, hc.2.1, hc.2.2.2.1⟩
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [hcur] with j hj
    have hc := hj.2.2.2.2.2 _ _ hj.1.1 hj.1.2.1 hj.1.2.2.1 _ hj.1.2.2.2
    have hlow := hc.2.2.2.2.2.1
    have hup := hc.2.2.2.2.2.2.1
    refine ⟨zero_lt_one.trans (hj.2.1.trans_le hlow), ?_, by simpa using hup⟩
    exact (mul_le_of_le_one_right (zero_lt_one.trans hj.2.1).le
      (Real.rpow_le_one_of_one_le_of_nonpos hj.2.2.1.le (by norm_num))).trans hlow
  · let l := (atTop : Filter ℕ) ⊓ 𝓟 {j | 1 < i j}
    change QuantSpec.PreviousPrimeBand l T h R S₀ (fun j => harmonicLaw (S₀ j))
    have hli : ∀ᶠ j in l, 1 < i j := (show l ≤ 𝓟 {j | 1 < i j} from inf_le_right)
      (by simp)
    have hle : l ≤ atTop := inf_le_left
    have hp0 : ∀ᶠ j in l, 0 < R j ∧
        QuantSpec.PrimeBandLaw (R j) (S₀ j) (harmonicLaw (S₀ j)) ∧
        R j / ((S₀ j).card : ℝ) ≤ Real.exp (T j ^ (2 : ℕ)) := by
      filter_upwards [hle hcur, hli, hle (scheduleGrowth hSch 1)] with j hj ji hg
      have hmem : i j - 1 ∈ Finset.Ico 1 (i j) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hPrev := hj.2.2.2.2.2 (i j - 1) (history j (i j - 1))
        (by omega) (by have := hj.1.2.1; omega) (hj.1.2.2.2 _ hmem) (history j)
        (fun b hb => hj.1.2.2.2 b (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hb).1, by have := (Finset.mem_Ico.mp hb).2; omega⟩))
      refine ⟨zero_lt_one.trans hPrev.1, hPrev.2.2.2.1.1, hPrev.2.2.2.2.1.trans ?_⟩
      apply Real.exp_le_exp.mpr
      have hh := hg.2 (i j - 1) (by have := hj.1.2.1; omega)
      rw [show i j - 1 + 1 = i j by omega] at hh
      have h₀ : 0 ≤ v j := zero_le_one.trans ((le_max_left _ _).trans
        (hg.1 _ (by have := hj.1.2.1; omega)))
      exact pow_le_pow_left₀ h₀ (by change v j ≤ T j; dsimp [v, T]; linarith) _
    refine ⟨?_, ?_, ⟨2, by norm_num, ?_⟩⟩
    · filter_upwards [hle hbase, hp0] with j hj hk
      exact ⟨hj.1, hk.1, hk.2.1⟩
    · apply tendsto_iff_dist_tendsto_zero.mpr
      have hhzero : Tendsto (fun j => 2 * Real.exp (-(v j / 2))) l (𝓝 0) := by
        have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hv.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        simpa only [mul_zero, Function.comp_apply] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul (hh.mono_left hle)
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hhzero
      filter_upwards [hle hcur, hli, hle hbase] with j hj hi hb
      have hc := hj.2.2.2.2.2 _ _ hj.1.1 hj.1.2.1 hj.1.2.2.1 _ hj.1.2.2.2
      obtain ⟨hR, hdiff, hdiff'⟩ := hc.2.2.2.2.2.2.2.2.2 hi
      have hpos := Real.log_pos hb.1
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hpos).mpr (by linarith)))]
      rw [neg_sub, ← div_self hpos.ne', ← sub_div]
      calc
        _ ≤ (2 * Real.exp (v j / 2)) / Real.exp (v j) :=
          div_le_div₀ (by linarith) hdiff' (Real.exp_pos _) hb.2.2.1
        _ = _ := by rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    · filter_upwards [hp0] with j hj
      rw [abs_of_nonneg (div_nonneg hj.1.le (Nat.cast_nonneg _))]
      exact hj.2.2.trans_eq (by rw [show T j ^ (2 : ℝ) = T j ^ (2 : ℕ) by norm_cast])

/-- A bounded positive location range gives a finite quadratic norm for the
level-zero vector, even when the divisor weights vanish on some samples. -/
private theorem cutoff_finiteNorm (θ Z : ℝ) (hθ : 0 < θ) (hZ : 0 < Z)
    (r : ArithmeticSequence) (D : ℕ → ℝ) (W : ℤ → ℝ)
    (hW : ∀ n > 0, 0 ≤ W n) :
    DownSpec.finiteNorm θ W (cutoffVector Z r D) := by
  classical
  let S := QuantSpec.locationRange Z (1 / 4) 6
  let b : DownSpec.Representative := fun y _ => if y ∈ S then 1 else 0
  let r' : IntegerSequence := fun n => ((‖zeroExtend r n‖ ^ 2 : ℝ) : ℂ)
  let W' : ℤ → ℝ := fun n => W n * (D n.toNat) ^ 2
  have hb : DownSpec.measurableRepresentative b := fun _ =>
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hs : DownSpec.supportedOn θ b S := fun y hy n _ => by simp [b, hy]
  have hu (y : ℝ) (_hy : 0 < y) (n : ℤ) (_hn : n ∈ (DownSpec.window θ y).integers) :
      ‖b y n‖ ≤ 1 := by
    unfold b
    split <;> simp
  have hi := pairing_integrand_integrable θ ((1 / 4 : ℝ) * Z) (6 * Z) hθ
    (by positivity) W' r' b hb hs hu
  apply (Down.finiteNormIff θ W _ hθ hW).mpr
  refine ⟨fun n => Measurable.ite measurableSet_Icc measurable_const measurable_const, ?_⟩
  have he (y : ℝ) : DownSpec.pairingIntegrand θ W (cutoffVector Z r D) (cutoffVector Z r D) y =
      DownSpec.pairingIntegrand θ W' (fun _ => r') b y := by
    unfold DownSpec.pairingIntegrand ShortInterval.average
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hy : y ∈ S
    · change y ∈ QuantSpec.locationRange Z (1 / 4) 6 at hy
      simp only [b, S, cutoffVector, r', W', ite_eq_left hy, conjugate,
        star_mul, Complex.star_def, Complex.conj_ofReal, map_one, mul_one,
        Complex.ofReal_mul, Complex.ofReal_pow]
      have hnorm : zeroExtend r n * (starRingEnd ℂ) (zeroExtend r n) =
          (‖zeroExtend r n‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc
        _ = (W n : ℂ) * (D n.toNat : ℂ) ^ 2 *
            (zeroExtend r n * (starRingEnd ℂ) (zeroExtend r n)) := by ring
        _ = _ := by rw [hnorm]
    · change y ∉ QuantSpec.locationRange Z (1 / 4) 6 at hy
      simp only [b, S, cutoffVector, ite_eq_right hy, conjugate, star_zero, mul_zero]
  simp_rw [he]
  exact hi.re

private theorem location_integral_range {A B : ℝ} (hA : 0 < A) (f : ℝ → ℂ) :
    (∫ y in Icc A B, f y ∂QuantSpec.locationMeasure) = ∫ y in Icc A B, y⁻¹ • f y := by
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal y⁻¹
  have hw : Measurable w := by dsimp [w]; fun_prop
  unfold QuantSpec.locationMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hw
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  change (ENNReal.ofReal y⁻¹).toReal • f y = _
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hA.le.trans hy.1))]

/-- A location integral of bounded samples is controlled by a long sum
over the integer samples in the union of the windows. -/
private theorem pairing_long_bound {θ A B : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (W : ℤ → ℝ) (a b : DownSpec.Representative)
    (ha : DownSpec.measurableRepresentative a) (hb : DownSpec.measurableRepresentative b)
    (hs : DownSpec.supportedOn θ b (Icc A B)) (D : ℤ → ℝ)
    (hD : ∀ n, 0 ≤ D n)
    (hdom : ∀ y ∈ Icc A B, ∀ n ∈ (DownSpec.window θ y).integers,
      ‖(W n : ℂ) * (a y n * conjugate (b y n))‖ ≤ D n) :
    let J : ShortInterval := ⟨A, B + θ * B - A⟩
    ‖DownSpec.pairing θ W a b‖ ≤ B / A ^ 2 * ∑ n ∈ J.integers, D n := by
  classical
  dsimp only
  let J : ShortInterval := ⟨A, B + θ * B - A⟩
  let S := Icc A B
  have hS : S ⊆ Ioi 0 := fun _ hy => hA.trans_le hy.1
  let U (n : ℤ) := S ∩ (Ici ((n : ℝ) / (1 + θ)) ∩ Iio (n : ℝ))
  let f (n : ℤ) (y : ℝ) : ℂ :=
    (U n).indicator (fun y => y⁻¹ • (((W n : ℂ) * (a y n * conjugate (b y n))) /
      ((θ * y : ℝ) : ℂ))) y
  have hU (n : ℤ) : MeasurableSet (U n) :=
    measurableSet_Icc.inter (measurableSet_Ici.inter measurableSet_Iio)
  have hsample (y : ℝ) (hy : y ∈ S) (n : ℤ) :
      y ∈ U n ↔ n ∈ (DownSpec.window θ y).integers := by
    rw [mem_integers]
    change (y ∈ S ∧ (n : ℝ) / (1 + θ) ≤ y ∧ y < (n : ℝ)) ↔
      y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ * y
    rw [div_le_iff₀ (by positivity : 0 < 1 + θ), show y * (1 + θ) = y + θ * y by ring]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hy, h.2, h.1⟩⟩
  have hsub (y : ℝ) (hy : y ∈ S) : (DownSpec.window θ y).integers ⊆ J.integers := by
    intro n hn
    have hh := (mem_integers _ _).mp hn
    change y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ * y at hh
    refine (mem_integers _ _).mpr ⟨hy.1.trans_lt hh.1, ?_⟩
    change (n : ℝ) ≤ A + (B + θ * B - A)
    linarith [hh.2, hy.2, mul_le_mul_of_nonneg_left hy.2 hθ.le]
  have hnorm (n : ℤ) (y : ℝ) (hy : y ∈ U n) : ‖f n y‖ ≤ D n / (θ * A ^ 2) := by
    have hy₀ := hS hy.1
    have hden := mul_pos hθ hy₀
    simp only [f, indicator_of_mem hy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy₀.le),
      norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le]
    calc
      _ ≤ y⁻¹ * (D n / (θ * y)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hdom _ hy.1 _ ((hsample y hy.1 n).mp hy)) hden.le)
        (inv_nonneg.mpr hy₀.le)
      _ = D n / (θ * y ^ 2) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (hD n) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hy.1.1 _) hθ.le)
  have hf (n : ℤ) : IntegrableOn (f n) S := by
    have hm : Measurable (f n) := by
      apply Measurable.indicator _ (hU n)
      have hc : Measurable (fun y => conjugate (b y n)) :=
        Complex.continuous_conj.measurable.comp (hb n)
      have ham := ha n
      fun_prop
    apply IntegrableOn.of_bound (C := D n / (θ * A ^ 2)) measure_Icc_lt_top hm.aestronglyMeasurable
    exact (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun y _ => by
      by_cases hy : y ∈ U n
      · exact hnorm n y hy
      · simp only [f, indicator_of_notMem hy, norm_zero]
        exact div_nonneg (hD n) (by positivity)))
  have he : DownSpec.pairing θ W a b = ∑ n ∈ J.integers, ∫ y in S, f n y := by
    rw [Down.pairingRestrict θ W a b S measurableSet_Icc hS, location_integral_range hA,
      ← integral_finsetSum J.integers (fun n _ => hf n)]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      calc
        _ = ∑ n ∈ (DownSpec.window θ y).integers, f n y := by
          rw [Finset.sum_congr rfl (fun n hn => indicator_of_mem ((hsample y hy n).mpr hn) _)]
          unfold DownSpec.pairingIntegrand ShortInterval.average
          rw [← Finset.smul_sum, ← Finset.sum_div]
          rfl
        _ = _ := Finset.sum_subset (hsub y hy)
          (fun n _ hn => indicator_of_notMem (mt ((hsample y hy n).mp) hn) _)
    · intro y _ hy
      unfold DownSpec.pairingIntegrand ShortInterval.average
      rw [Finset.sum_eq_zero (fun n hn => by simp [hs y hy n hn, conjugate]), zero_div]
  rw [he, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  let T := Icc ((n : ℝ) - θ * B) (n : ℝ)
  have hUT : U n ⊆ T := by
    intro y hy
    have hh := (mem_integers _ _).mp ((hsample y hy.1 n).mp hy)
    change y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ * y at hh
    exact ⟨by linarith [hh.2, mul_le_mul_of_nonneg_left hy.1.2 hθ.le], hh.1.le⟩
  have hzero (y : ℝ) (hy : y ∉ U n) : f n y = 0 := indicator_of_notMem hy _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := f n) measurableSet_Icc
      (show U n ⊆ S from inter_subset_left) (fun y hy => hzero y hy.2),
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := f n) measurableSet_Icc hUT
      (fun y hy => hzero y hy.2)]
  have hB : 0 ≤ B := by
    have hh := (mem_integers J n).mp hn
    by_contra! hh'
    have hm : (n : ℝ) ≤ B + θ * B := by
      have := hh.2
      change (n : ℝ) ≤ A + (B + θ * B - A) at this
      linarith
    nlinarith [mul_neg_of_pos_of_neg hθ hh', hh.1]
  have hvol : volume.real T = θ * B := by
    rw [measureReal_def, Real.volume_Icc, show (n : ℝ) - ((n : ℝ) - θ * B) = θ * B by ring,
      ENNReal.toReal_ofReal (mul_nonneg hθ.le hB)]
  calc
    _ ≤ (D n / (θ * A ^ 2)) * volume.real T := by
      apply norm_setIntegral_le_of_norm_le_const (μ := volume) (s := T) measure_Icc_lt_top
      intro y _
      by_cases hy : y ∈ U n
      · exact hnorm n y hy
      · rw [hzero y hy, norm_zero]
        exact div_nonneg (hD n) (by positivity)
    _ = _ := by rw [hvol]; field_simp

private structure DivisorExpansion where
  Label : Type
  labels : Finset Label
  divisor : Label → ℕ
  coefficient : Label → ℝ
  divisor_pos : ∀ q ∈ labels, 0 < divisor q
  coefficient_nonneg : ∀ q ∈ labels, 0 ≤ coefficient q

private def DivisorExpansion.eval (E : DivisorExpansion) (n : ℕ) : ℝ :=
  ∑ q ∈ E.labels, E.coefficient q * divisorIndicator (E.divisor q) n

private def DivisorExpansion.mean (E : DivisorExpansion) : ℝ :=
  ∑ q ∈ E.labels, E.coefficient q

private def DivisorExpansion.size (E : DivisorExpansion) : ℝ :=
  ∑ q ∈ E.labels, E.coefficient q * E.divisor q

private def DivisorExpansion.primeSupport (E : DivisorExpansion) (S : Finset ℕ) : Prop :=
  ∀ q ∈ E.labels, ∀ p : ℕ, p.Prime → p ∣ E.divisor q → p ∈ S

private theorem DivisorExpansion.longMean (E : DivisorExpansion) (J : ShortInterval)
    (hv : 0 ≤ J.v) (hJ : 0 < J.length) :
    |WeightMomSpec.longMean J E.eval - E.mean| ≤ E.size / J.length := by
  unfold WeightMomSpec.longMean DivisorExpansion.eval DivisorExpansion.mean DivisorExpansion.size
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_div, mul_div_assoc, ← Finset.sum_sub_distrib, ← mul_sub_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [abs_mul, abs_of_nonneg (E.coefficient_nonneg q hq)]
  apply mul_le_mul_of_nonneg_left _ (E.coefficient_nonneg q hq)
  simpa only [WeightMomSpec.longMean, Finset.sum_div] using
    longMean_single_divisor J hJ hv (E.divisor q) (E.divisor_pos q hq)

private def DivisorExpansion.mul (E F : DivisorExpansion) : DivisorExpansion where
  Label := E.Label × F.Label
  labels := E.labels ×ˢ F.labels
  divisor q := E.divisor q.1 * F.divisor q.2
  coefficient q := E.coefficient q.1 * F.coefficient q.2
  divisor_pos _q hq := Nat.mul_pos (E.divisor_pos _ (Finset.mem_product.mp hq).1)
    (F.divisor_pos _ (Finset.mem_product.mp hq).2)
  coefficient_nonneg _q hq := mul_nonneg (E.coefficient_nonneg _ (Finset.mem_product.mp hq).1)
    (F.coefficient_nonneg _ (Finset.mem_product.mp hq).2)

private theorem DivisorExpansion.eval_mul (E F : DivisorExpansion) (S T : Finset ℕ)
    (he : E.primeSupport S) (hf : F.primeSupport T) (hst : Disjoint S T) (n : ℕ) :
    (E.mul F).eval n = E.eval n * F.eval n := by
  simp only [DivisorExpansion.eval, DivisorExpansion.mul, Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  have hc : (E.divisor q).Coprime (F.divisor r) := by
    by_contra hh
    obtain ⟨p, hp, hpe, hpf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact Finset.disjoint_left.mp hst (he q hq p hp hpe) (hf r hr p hp hpf)
  have hh : E.divisor q * F.divisor r ∣ n ↔ E.divisor q ∣ n ∧ F.divisor r ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [divisorIndicator, hh]
  by_cases h₁ : E.divisor q ∣ n <;> by_cases h₂ : F.divisor r ∣ n <;>
    simp only [h₁, h₂, and_self, false_and, and_false, ite_true, ite_false, mul_zero, zero_mul,
      Nat.cast_mul]
  ring

private theorem DivisorExpansion.mean_mul (E F : DivisorExpansion) :
    (E.mul F).mean = E.mean * F.mean := by
  simp [DivisorExpansion.mean, DivisorExpansion.mul, Finset.sum_product, ← Finset.mul_sum,
    ← Finset.sum_mul]

private theorem DivisorExpansion.size_mul (E F : DivisorExpansion) :
    (E.mul F).size = E.size * F.size := by
  simp only [DivisorExpansion.size, DivisorExpansion.mul, Finset.sum_product,
    Finset.sum_mul_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  ring

private theorem DivisorExpansion.support_mul (E F : DivisorExpansion) (S T : Finset ℕ)
    (he : E.primeSupport S) (hf : F.primeSupport T) : (E.mul F).primeSupport (S ∪ T) := by
  classical
  intro q hq p hp hd
  obtain ⟨hq, hr⟩ := Finset.mem_product.mp hq
  change p ∣ (E.divisor q.1) * (F.divisor q.2) at hd
  exact Finset.mem_union.mpr ((hp.dvd_mul.mp hd).imp (he q.1 hq p hp) (hf q.2 hr p hp))

private def DivisorExpansion.one : DivisorExpansion where
  Label := Unit
  labels := {()}
  divisor _ := 1
  coefficient _ := 1
  divisor_pos _ _ := one_pos
  coefficient_nonneg _ _ := zero_le_one

private theorem DivisorExpansion.product (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hdis : (I : Set ℕ).PairwiseDisjoint B) (E : ℕ → DivisorExpansion)
    (hE : ∀ i ∈ I, (E i).primeSupport (B i)) :
    ∃ F : DivisorExpansion,
      F.primeSupport (I.biUnion B) ∧
      (∀ n, F.eval n = ∏ i ∈ I, (E i).eval n) ∧
      F.mean = ∏ i ∈ I, (E i).mean ∧ F.size = ∏ i ∈ I, (E i).size := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨DivisorExpansion.one, ?_, ?_, ?_, ?_⟩
    · intro q _ p hp hd
      exact (hp.not_dvd_one hd).elim
    · simp [DivisorExpansion.one, DivisorExpansion.eval, divisorIndicator]
    · simp [DivisorExpansion.one, DivisorExpansion.mean]
    · simp [DivisorExpansion.one, DivisorExpansion.size]
  | insert i I hi ih =>
    obtain ⟨F, hs, he, hm, hz⟩ := ih (hdis.subset (fun _ hj => Finset.mem_insert_of_mem hj))
      (fun j hj => hE j (Finset.mem_insert_of_mem hj))
    have hEs := hE i (Finset.mem_insert_self i I)
    have hne : Disjoint (B i) (I.biUnion B) := by
      apply Finset.disjoint_left.mpr
      intro p hp hpu
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hpu
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact Finset.disjoint_left.mp
        (hdis (Finset.mem_insert_self i I) (Finset.mem_insert_of_mem hj) hne) hp hpj
    refine ⟨(E i).mul F, ?_, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert]
      exact DivisorExpansion.support_mul _ _ _ _ hEs hs
    · intro n
      rw [DivisorExpansion.eval_mul _ _ _ _ hEs hs hne, he n, Finset.prod_insert hi]
    · rw [DivisorExpansion.mean_mul, hm, Finset.prod_insert hi]
    · rw [DivisorExpansion.size_mul, hz, Finset.prod_insert hi]

private def drawExpansion (S : Finset ℕ) (ν : ℕ → ℝ) (s : ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hν : ∀ p ∈ S, 0 ≤ ν p) : DivisorExpansion where
  Label := Fin s → ℕ
  labels := Fintype.piFinset fun _ => S
  divisor q := ∏ j, q j
  coefficient q := ∏ j, ν (q j)
  divisor_pos _q hq := Finset.prod_pos fun j _ => (hp _ (Fintype.mem_piFinset.mp hq j)).pos
  coefficient_nonneg _q hq := Finset.prod_nonneg fun j _ => hν _ (Fintype.mem_piFinset.mp hq j)

private theorem drawExpansion_support (S : Finset ℕ) (ν : ℕ → ℝ) (s : ℕ) (hp hν) :
    (drawExpansion S ν s hp hν).primeSupport S := by
  intro q hq p hprime hd
  change (Fin s → ℕ) at q
  change p ∣ ∏ j, q j at hd
  obtain ⟨j, _, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  exact (Nat.prime_dvd_prime_iff_eq hprime (hp _ (Fintype.mem_piFinset.mp hq j))).mp hdiv ▸
    Fintype.mem_piFinset.mp hq j

private theorem drawExpansion_eval (S : Finset ℕ) (ν : ℕ → ℝ) (s : ℕ) (hp hν) :
    (drawExpansion S ν s hp hν).eval = primeDrawWeight S ν s := rfl

private theorem drawExpansion_mean (S : Finset ℕ) (ν : ℕ → ℝ) (s : ℕ) (hp hν)
    (hprob : IsProbabilityWeight S ν) :
    (drawExpansion S ν s hp hν).mean = 1 := by
  unfold DivisorExpansion.mean drawExpansion
  rw [← Finset.prod_univ_sum]
  simp only [hprob.2, Finset.prod_const_one]

private theorem drawExpansion_size (S : Finset ℕ) (ν : ℕ → ℝ) (s : ℕ) (hp hν)
    (U : ℝ) (_hu : 0 ≤ U) (hU : ∀ p ∈ S, (p : ℝ) ≤ U)
    (hprob : IsProbabilityWeight S ν) :
    (drawExpansion S ν s hp hν).size ≤ U ^ s := by
  let E := drawExpansion S ν s hp hν
  calc
    _ ≤ ∑ q ∈ E.labels, E.coefficient q * U ^ s := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (E.coefficient_nonneg _ hq)
      change (Fin s → ℕ) at q
      change ((∏ j, q j : ℕ) : ℝ) ≤ U ^ s
      rw [Nat.cast_prod, show U ^ s = ∏ _ : Fin s, U by simp]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ =>
        hU _ (Fintype.mem_piFinset.mp hq j))
    _ = _ := by rw [← Finset.sum_mul, ← DivisorExpansion.mean, drawExpansion_mean S ν s hp hν hprob, one_mul]

private def DivisorExpansion.square (E : DivisorExpansion) : DivisorExpansion where
  Label := E.Label × E.Label
  labels := E.labels ×ˢ E.labels
  divisor q := (E.divisor q.1).lcm (E.divisor q.2)
  coefficient q := E.coefficient q.1 * E.coefficient q.2 *
    ((E.divisor q.1).gcd (E.divisor q.2) : ℝ)
  divisor_pos _q hq := Nat.lcm_pos (E.divisor_pos _ (Finset.mem_product.mp hq).1)
    (E.divisor_pos _ (Finset.mem_product.mp hq).2)
  coefficient_nonneg _q hq := mul_nonneg
    (mul_nonneg (E.coefficient_nonneg _ (Finset.mem_product.mp hq).1)
      (E.coefficient_nonneg _ (Finset.mem_product.mp hq).2)) (Nat.cast_nonneg _)

private theorem DivisorExpansion.eval_square (E : DivisorExpansion) (n : ℕ) :
    E.square.eval n = E.eval n ^ 2 := by
  simp only [DivisorExpansion.eval, DivisorExpansion.square, Finset.sum_product,
    pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hh : (E.divisor p).lcm (E.divisor q) ∣ n ↔ E.divisor p ∣ n ∧ E.divisor q ∣ n :=
    Nat.lcm_dvd_iff
  simp only [divisorIndicator, hh]
  by_cases h₁ : E.divisor p ∣ n <;> by_cases h₂ : E.divisor q ∣ n <;>
    simp only [h₁, h₂, and_self, false_and, and_false, ite_true, ite_false, mul_zero, zero_mul]
  have hG : ((E.divisor p).gcd (E.divisor q) : ℝ) * ((E.divisor p).lcm (E.divisor q) : ℝ) =
      (E.divisor p : ℝ) * E.divisor q := by exact_mod_cast Nat.gcd_mul_lcm (E.divisor p) (E.divisor q)
  linear_combination E.coefficient p * E.coefficient q * hG

private theorem DivisorExpansion.size_square (E : DivisorExpansion) :
    E.square.size = E.size ^ 2 := by
  simp only [DivisorExpansion.size, DivisorExpansion.square, Finset.sum_product, pow_two,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hG : ((E.divisor p).gcd (E.divisor q) : ℝ) * ((E.divisor p).lcm (E.divisor q) : ℝ) =
      (E.divisor p : ℝ) * E.divisor q := by exact_mod_cast Nat.gcd_mul_lcm (E.divisor p) (E.divisor q)
  linear_combination E.coefficient p * E.coefficient q * hG

private theorem DivisorExpansion.support_square (E : DivisorExpansion) (S : Finset ℕ)
    (he : E.primeSupport S) : E.square.primeSupport S := by
  intro q hq p hp hd
  have hq' := Finset.mem_product.mp hq
  rcases hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul _ _)) with h | h
  · exact he _ hq'.1 _ hp h
  · exact he _ hq'.2 _ hp h

private theorem drawExpansion_square_mean (S : Finset ℕ) (ν : ℕ → ℝ) (hp hν) :
    (drawExpansion S ν 2 hp hν).square.mean = secondMain S ν := by
  simp only [DivisorExpansion.mean, DivisorExpansion.square, drawExpansion, secondMain,
    Finset.sum_product]

private def bandExpansion (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) : DivisorExpansion where
  Label := ℕ
  labels := S
  divisor p := p
  coefficient := harmonicLaw S
  divisor_pos p hp' := (hp p hp').pos
  coefficient_nonneg p hp' := by
    have hm : 0 < harmonicMass S := harmonicMass_pos S ⟨p, hp'⟩ hp
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hm.le)

private theorem bandExpansion_support (S : Finset ℕ) (hp) :
    (bandExpansion S hp).primeSupport S := by
  intro q hq p hprime hd
  rwa [(Nat.prime_dvd_prime_iff_eq hprime (hp q hq)).mp hd]

private theorem bandExpansion_eval (S : Finset ℕ) (hp) :
    (bandExpansion S hp).eval = bandWeight S := by
  funext n
  by_cases hS : S.Nonempty
  · rw [bandWeight_eq_primeDrawWeight S n hS hp, primeDrawWeight_one]
    rfl
  · have h := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [DivisorExpansion.eval, bandExpansion, bandWeight, h]

private theorem bandExpansion_mean (S : Finset ℕ) (hp) (hS : S.Nonempty) :
    (bandExpansion S hp).mean = 1 :=
  (harmonicLaw_isProbabilityWeight S hS hp).2

private theorem bandExpansion_size (S : Finset ℕ) (hp) (hS : S.Nonempty) (U : ℝ)
    (hU : ∀ p ∈ S, (p : ℝ) ≤ U) : (bandExpansion S hp).size ≤ U := by
  let E := bandExpansion S hp
  calc
    _ ≤ ∑ q ∈ E.labels, E.coefficient q * U :=
      Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hU q hq) (E.coefficient_nonneg _ hq))
    _ = _ := by rw [← Finset.sum_mul, ← DivisorExpansion.mean, bandExpansion_mean S hp hS, one_mul]

open private pairMain from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched

private theorem bandExpansion_square_mean (S : Finset ℕ) (hp) (hS : S.Nonempty) :
    (bandExpansion S hp).square.mean =
      1 + (harmonicMass S)⁻¹ - (∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2) / harmonicMass S ^ 2 := by
  rw [← pairMain S hp hS]
  apply Finset.sum_congr rfl
  intro z hz
  change ℕ × ℕ at z
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
  have hl : 0 < z.1.lcm z.2 := Nat.lcm_pos (hp _ h₁).pos (hp _ h₂).pos
  have hh : ((z.1.gcd z.2 : ℕ) : ℝ) * (z.1.lcm z.2 : ℝ) = ((z.1 * z.2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm z.1 z.2
  change harmonicLaw S z.1 * harmonicLaw S z.2 * (z.1.gcd z.2 : ℝ) = _
  rw [← hh, ← mul_assoc, mul_div_cancel_right₀ _ (by exact_mod_cast hl.ne')]

private theorem DivisorExpansion.size_nonneg (E : DivisorExpansion) : 0 ≤ E.size :=
  Finset.sum_nonneg fun q hq => mul_nonneg (E.coefficient_nonneg q hq) (Nat.cast_nonneg _)

private def futureIndices (e : Stage) (i : ℕ) : Finset ℕ :=
  insert 0 (insert 1 (Finset.Icc (i + 2) (e.m + 1)))

private theorem futureIndices_mem {e : Stage} {i j : ℕ} :
    j ∈ futureIndices e i ↔ j = 0 ∨ j = 1 ∨ i + 2 ≤ j ∧ j ≤ e.m + 1 := by
  simp [futureIndices]

private theorem futureIndices_subset (e : Stage) (i : ℕ) :
    futureIndices e i ⊆ Finset.range (e.m + 2) := by
  intro j hj
  rw [Finset.mem_range]
  rcases futureIndices_mem.mp hj with rfl | rfl | h <;> omega

private theorem futureExpansion (e : Stage) (i : ℕ) (hB : ∀ j ∈ futureIndices e i, (e.band j).Nonempty)
    (hdis : ((Finset.range (e.m + 2) : Set ℕ).PairwiseDisjoint e.band))
    (U : ℕ → ℝ) (hU : ∀ j ∈ futureIndices e i, ∀ p ∈ e.band j, (p : ℝ) ≤ U j)
    (sq : Bool) :
    ∃ E : DivisorExpansion,
      E.primeSupport ((futureIndices e i).biUnion e.band) ∧
      (∀ n, E.eval n = if sq then (e.future i n) ^ 2 else e.future i n) ∧
      E.mean = (if sq then SchedSpec.secondMain e.band (futureIndices e i) else 1) ∧
      E.size ≤ (∏ j ∈ futureIndices e i, U j) ^ (if sq then 2 else 1 : ℕ) := by
  classical
  let I := futureIndices e i
  let F (j : ℕ) := bandExpansion (e.band j) fun _ => band_primes
  let G (j : ℕ) := if sq then (F j).square else F j
  have hG (j) (_hj : j ∈ I) : (G j).primeSupport (e.band j) := by
    unfold G
    split_ifs
    · exact DivisorExpansion.support_square _ _ (bandExpansion_support _ _)
    · exact bandExpansion_support _ _
  obtain ⟨E, hs, he, hm, hz⟩ := DivisorExpansion.product I e.band
    (hdis.subset (futureIndices_subset e i)) G hG
  refine ⟨E, hs, ?_, ?_, ?_⟩
  · intro n
    have hprod : (∏ j ∈ I, bandWeight (e.band j) n) = e.future i n := by
      unfold I futureIndices Stage.future SchedSpec.productWeight
      rw [Finset.prod_insert (by simp [Finset.mem_Icc]),
        Finset.prod_insert (by simp [Finset.mem_Icc])]
      ring
    rw [he]
    cases sq
    · simpa only [G, Bool.false_eq_true, ite_false, F, bandExpansion_eval] using hprod
    · simp only [G, ite_true, DivisorExpansion.eval_square, F, bandExpansion_eval]
      simpa only [Finset.prod_pow] using congrArg (· ^ (2 : ℕ)) hprod
  · rw [hm]
    cases sq
    · simp only [G, Bool.false_eq_true, ite_false]
      exact Finset.prod_eq_one (fun j hj => bandExpansion_mean _ _ (hB j hj))
    · simp only [G, ite_true, SchedSpec.secondMain]
      exact Finset.prod_congr rfl (fun j hj => bandExpansion_square_mean _ _ (hB j hj))
  · rw [hz, ← Finset.prod_pow]
    apply Finset.prod_le_prod₀ (fun j _ => (G j).size_nonneg)
    intro j hj
    have hh := bandExpansion_size _ (fun _ => band_primes) (hB j hj) (U j) (hU j hj)
    cases sq
    · simpa only [G, F, Bool.false_eq_true, ite_false, pow_one] using hh
    · simp only [G, ite_true, DivisorExpansion.size_square]
      exact pow_le_pow_left₀ (F j).size_nonneg hh 2

private theorem pastExpansion (e : Stage) (i : ℕ) (hi : 1 ≤ i) (him : i ≤ e.m)
    (history : ℕ → ℕ) (hHistory : ∀ j ∈ Finset.Ico 1 i, (e.primes j (history j)).Nonempty)
    (hlo : ∀ j ∈ Finset.Ico 1 i, 0 ≤ (e.ends j).1)
    (hdis : ((Finset.range (e.m + 2) : Set ℕ).PairwiseDisjoint e.band))
    (U : ℕ → ℝ) (hU : ∀ j ∈ Finset.Ico 1 i, ∀ p ∈ e.primes j (history j), (p : ℝ) ≤ U j)
    (sq : Bool) :
    ∃ E : DivisorExpansion,
      E.primeSupport ((Finset.Ico 1 i).biUnion (fun j => e.band (j + 1))) ∧
      (∀ n, E.eval n = if sq then QuantSpec.previousWeight (e.old i history) n *
        (e.past (i - 1) history n) ^ 2 else e.past i history n) ∧
      E.mean = (if sq then ∏ j ∈ Finset.Ico 1 (i - 1),
        secondMain (e.primes j (history j)) (harmonicLaw (e.primes j (history j))) else 1) ∧
      E.size ≤ ∏ j ∈ Finset.Ico 1 i, (U j) ^ (if sq ∧ j < i - 1 then 4 else 2 : ℕ) := by
  classical
  let I := Finset.Ico 1 i
  let S := fun j => e.primes j (history j)
  have hp : ∀ j p, p ∈ S j → p.Prime := fun j p hp => (mem_bin.mp hp).1
  have hν : ∀ j p, p ∈ S j → 0 ≤ harmonicLaw (S j) p :=
    fun j p hp' => (harmonicLaw_isProbabilityWeight _ ⟨p, hp'⟩ (hp j)).1 _ hp'
  let F (j : ℕ) := drawExpansion (S j) (harmonicLaw (S j)) 2 (hp j) (hν j)
  let G (j : ℕ) := if sq ∧ j < i - 1 then (F j).square else F j
  have hprobs (j) (hj : j ∈ I) : IsProbabilityWeight (S j) (harmonicLaw (S j)) :=
    harmonicLaw_isProbabilityWeight _ (hHistory j hj) (hp j)
  have hG (j) (hj : j ∈ I) : (G j).primeSupport (e.band (j + 1)) := by
    have hs := drawExpansion_support (S j) (harmonicLaw (S j)) 2 (hp j) (hν j)
    have hs' : (F j).primeSupport (e.band (j + 1)) :=
      fun q hq p hp hd => stage_primes_subset (hlo j hj) (hs q hq p hp hd)
    unfold G
    split_ifs
    · exact DivisorExpansion.support_square _ _ hs'
    · exact hs'
  have hd : (I : Set ℕ).PairwiseDisjoint (fun j => e.band (j + 1)) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Ico.mp ha
    have hb' := Finset.mem_Ico.mp hb
    exact hdis (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega)
  obtain ⟨E, hs, he, hm, hz⟩ := DivisorExpansion.product I _ hd G hG
  refine ⟨E, hs, ?_, ?_, ?_⟩
  · intro n
    rw [he]
    by_cases hi' : 1 < i
    · have hsplit (f : ℕ → ℝ) : (∏ j ∈ I, f j) = (∏ j ∈ Finset.Ico 1 (i - 1), f j) * f (i - 1) := by
        unfold I
        conv_lhs => arg 1; rw [show i = i - 1 + 1 by omega]
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ i - 1)]
      cases sq
      · simp [G, F, I, S, Stage.past, drawExpansion_eval]
      · rw [hsplit]
        simp only [ite_true]
        have hprev : (G (i - 1)).eval n = QuantSpec.previousWeight (e.old i history) n := by
          simp [G, F, Stage.old, hi', S, QuantSpec.previousWeight, drawExpansion_eval]
        rw [hprev, mul_comm]
        congr 1
        unfold Stage.past
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j hj
        simp [G, (Finset.mem_Ico.mp hj).2, F, drawExpansion_eval, S, DivisorExpansion.eval_square]
    · have hh : i = 1 := by omega
      subst i
      simp [I, Stage.past, Stage.old, QuantSpec.previousWeight]
  · rw [hm]
    cases sq
    · simp only [G, Bool.false_eq_true, false_and, ite_false]
      exact Finset.prod_eq_one (fun j hj => drawExpansion_mean _ _ _ _ _ (hprobs j hj))
    · by_cases hi' : 1 < i
      · have hsplit : (∏ j ∈ I, (G j).mean) =
            (∏ j ∈ Finset.Ico 1 (i - 1), (G j).mean) * (G (i - 1)).mean := by
          unfold I
          conv_lhs => arg 1; rw [show i = i - 1 + 1 by omega]
          rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ i - 1)]
        rw [hsplit]
        have hh : (G (i - 1)).mean = 1 := by
          simp only [G, lt_irrefl, and_false, ite_false, F]
          exact drawExpansion_mean _ _ _ _ _ (hprobs _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        rw [hh, mul_one]
        apply Finset.prod_congr rfl
        intro j hj
        simp [G, (Finset.mem_Ico.mp hj).2, F, drawExpansion_square_mean, S]
      · have hh : i = 1 := by omega
        subst i
        simp [I]
  · rw [hz]
    apply Finset.prod_le_prod₀ (fun j _ => (G j).size_nonneg)
    intro j hj
    obtain ⟨p, hp'⟩ := hHistory j hj
    have hu : 0 ≤ U j := (Nat.cast_nonneg p).trans (hU j hj p hp')
    have hsize := drawExpansion_size (S j) (harmonicLaw (S j)) 2 (hp j) (hν j) (U j) hu (hU j hj) (hprobs j hj)
    by_cases hh : sq ∧ j < i - 1
    · simpa [G, hh, DivisorExpansion.size_square, ← pow_mul] using
        pow_le_pow_left₀ (F j).size_nonneg hsize 2
    · simpa only [G, hh, ite_false] using hsize

open private fullProduct fullSum endpoint_ge_one secondMain_le_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched

private def stageUpper (e : Stage) (j : ℕ) : ℝ :=
  (SchedSpec.endpoints e.b₁ e.B₁ e.b₂ e.B e.a e.X e.m e.t j).2

private theorem stage_band_upper {e : Stage} {j p : ℕ} (hp : p ∈ e.band j) :
    (p : ℝ) ≤ stageUpper e j := (mem_completePrimeBand _ _ _).mp hp |>.2.2

private theorem scheduled_upper_product {b₁ B₁ b₂ B a : ℝ}
    (hE : SchedSpec.fixedExponents b₁ B₁ b₂ B a) {X H m t}
    (hSch : SchedSpec.scheduledAlong X H m t) (s₀ : ℕ) :
    let C := B₁ + B + 1 + 1 / 10
    ∀ᶠ j in atTop, let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
      1 < Real.log (X j) ∧
      (∀ k ∈ Finset.range (m j + 2), 1 ≤ stageUpper e k) ∧
      ∏ k ∈ Finset.range (m j + 2), stageUpper e k ≤ Real.log (X j) ^ C := by
  dsimp only
  have hb := Sched.bandAsymptotics b₁ B₁ b₂ B a hE X H m t hSch
  have he := hb.2.1.2.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hSch.2.2, hb.2.1.1, he] with j hSch hpos he
  let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
  have hL := hpos.2
  have hprev : ∏ k ∈ Finset.Ico 2 (m j + 1), stageUpper e k ≤ Real.log (X j) :=
    (Real.log_le_log_iff hpos.1 (zero_lt_one.trans hL)).mp
      (by simpa only [one_mul] using ((div_lt_iff₀ (Real.log_pos hL)).mp he).le)
  refine ⟨hL, fun k hk => endpoint_ge_one hE hL hSch.1 (Finset.mem_range.mp hk), ?_⟩
  change ∏ k ∈ Finset.range (m j + 2), stageUpper e k ≤ _
  rw [fullProduct _ hSch.1]
  have hlast : stageUpper e (m j + 1) = Real.log (X j) ^ (1 / 10 : ℝ) :=
    congrArg Prod.snd (lastEndpoints hSch.1)
  rw [hlast]
  change Real.log (X j) ^ B₁ * Real.log (X j) ^ B *
    (∏ k ∈ Finset.Ico 2 (m j + 1), stageUpper e k) * Real.log (X j) ^ (1 / 10 : ℝ) ≤ _
  calc
    _ ≤ Real.log (X j) ^ B₁ * Real.log (X j) ^ B * Real.log (X j) *
        Real.log (X j) ^ (1 / 10 : ℝ) := by gcongr
    _ = _ := by
      have hL' := zero_lt_one.trans hL
      rw [← Real.rpow_add hL' B₁ B]
      rw [show Real.log (X j) ^ (B₁ + B) * Real.log (X j) =
        Real.log (X j) ^ (B₁ + B + 1) by
          rw [Real.rpow_add hL' (B₁ + B) 1, Real.rpow_one]]
      rw [← Real.rpow_add hL' (B₁ + B + 1) (1 / 10)]

private theorem stage_futureMeanBound {b₁ B₁ b₂ B a : ℝ}
    (hE : SchedSpec.fixedExponents b₁ B₁ b₂ B a) {X H m t}
    (hSch : SchedSpec.scheduledAlong X H m t) :
    ∃ K > (0 : ℝ), ∀ᶠ j in atTop, let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
      ∀ i, SchedSpec.secondMain e.band (futureIndices e i) ≤ K := by
  let D₁ := Real.log (B₁ / b₁)
  let D₂ := Real.log (B / b₂)
  let D₃ := Real.log (1 / (10 * a))
  rcases hE with ⟨hb₁, hB₁, hb₂, hB, ha, ha'⟩
  have hE : SchedSpec.fixedExponents b₁ B₁ b₂ B a := ⟨hb₁, hB₁, hb₂, hB, ha, ha'⟩
  have h₁ : 0 < D₁ := Real.log_pos ((lt_div_iff₀ (by linarith)).mpr (by linarith))
  have h₂ : 0 < D₂ := Real.log_pos ((lt_div_iff₀ (by linarith)).mpr (by linarith))
  have h₃ : 0 < D₃ := Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨Real.exp (2 / D₁ + 2 / D₂ + 1 + 2 / D₃), Real.exp_pos _, ?_⟩
  obtain ⟨hbands, _, hM₁, hM₂, hM₃, _, hSum⟩ := Sched.bandAsymptotics b₁ B₁ b₂ B a hE X H m t hSch
  filter_upwards [hSch.2.2, hbands, hM₁.eventually (eventually_ge_nhds (by linarith : D₁ / 2 < D₁)),
    hM₂.eventually (eventually_ge_nhds (by linarith : D₂ / 2 < D₂)),
    hM₃.eventually (eventually_ge_nhds (by linarith : D₃ / 2 < D₃)),
    hSum.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with j hj hbands hM₁ hM₂ hM₃ hSum
  let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
  dsimp only
  intro i
  refine (secondMain_le_exp e.band (futureIndices e i) (fun v hv =>
    ⟨hbands.2 v (Finset.mem_range.mp (futureIndices_subset e i hv)), fun _ => band_primes⟩)).trans ?_
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ v ∈ Finset.range (m j + 2), (harmonicMass (e.band v))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (futureIndices_subset e i) (fun l _ _ => inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => by positivity))
    _ ≤ _ := by
      rw [fullSum _ hj.1]
      have aux (D M : ℝ) (hD : 0 < D) (hM : D / 2 ≤ M) : M⁻¹ ≤ 2 / D := by
        calc
          _ ≤ (D / 2)⁻¹ := (inv_le_inv₀ ((div_pos hD (by norm_num)).trans_le hM) (div_pos hD (by norm_num))).mpr hM
          _ = _ := by ring
      change D₁ / 2 ≤ harmonicMass (e.band 0) at hM₁
      change D₂ / 2 ≤ harmonicMass (e.band 1) at hM₂
      change D₃ / 2 ≤ harmonicMass (e.band (m j + 1)) at hM₃
      change (∑ k ∈ Finset.Ico 2 (m j + 1), (harmonicMass (e.band k))⁻¹) ≤ 1 at hSum
      linarith [aux D₁ _ h₁ hM₁, aux D₂ _ h₂ hM₂, aux D₃ _ h₃ hM₃]

private theorem eventually_log_rpow_le {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (C : ℝ) :
    ∀ᶠ j in atTop, Real.log (X j) ^ C ≤ X j := by
  have hl := Real.tendsto_log_atTop.comp hX
  have hh := (tendsto_exp_div_rpow_atTop C).comp hl
  filter_upwards [hh.eventually_ge_atTop 1, hl.eventually_gt_atTop 0,
    hX.eventually_gt_atTop 0] with j hi hj hX
  change 1 ≤ Real.exp (Real.log (X j)) / Real.log (X j) ^ C at hi
  have hg := (le_div_iff₀ (Real.rpow_pos_of_pos hj _)).mp hi
  simpa [Real.exp_log hX] using hg

private theorem quant_size_combination {e : Stage} {i : ℕ} (hi : i ≤ e.m)
    (hL : 1 < Real.log e.X) {C : ℝ} (_hC : 0 ≤ C)
    (hU : ∀ j ∈ Finset.range (e.m + 2), 1 ≤ stageUpper e j)
    (hprod : ∏ j ∈ Finset.range (e.m + 2), stageUpper e j ≤ Real.log e.X ^ C)
    (sq : Bool) :
    (∏ j ∈ Finset.Ico 1 i, (stageUpper e (j + 1)) ^ (if sq ∧ j < i - 1 then 4 else 2 : ℕ)) *
      (∏ j ∈ futureIndices e i, stageUpper e j) ^ (if sq then 2 else 1 : ℕ) ≤
        Real.log e.X ^ (6 * C) := by
  classical
  have hN : 0 ≤ Real.log e.X ^ C := Real.rpow_nonneg (zero_lt_one.trans hL).le _
  have hs : (∏ j ∈ futureIndices e i, stageUpper e j) ≤ Real.log e.X ^ C :=
    (Finset.prod_le_prod_of_subset_of_one_le₀ (futureIndices_subset e i)
      (fun j hj => zero_le_one.trans (hU j (futureIndices_subset e i hj))) (fun j hj _ => hU j hj)).trans hprod
  have hs₀ : 1 ≤ ∏ j ∈ futureIndices e i, stageUpper e j :=
    Finset.one_le_prod₀ (fun j hj => hU j (futureIndices_subset e i hj))
  have hp : (∏ j ∈ Finset.Ico 1 i, stageUpper e (j + 1)) ≤ Real.log e.X ^ C := by
    have hEq := Finset.prod_Ico_add (stageUpper e) 1 i 1
    rw [show (1 : ℕ) + 1 = 2 by decide] at hEq
    calc
      _ = ∏ j ∈ Finset.Ico 2 (i + 1), stageUpper e j := by simpa only [Nat.add_comm 1] using hEq
      _ ≤ ∏ j ∈ Finset.range (e.m + 2), stageUpper e j := by
        have hsub : Finset.Ico 2 (i + 1) ⊆ Finset.range (e.m + 2) := by
          intro k hk
          have := Finset.mem_Ico.mp hk
          exact Finset.mem_range.mpr (by omega)
        exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
          (fun j hj => zero_le_one.trans (hU j (hsub hj))) (fun j hj _ => hU j hj)
      _ ≤ _ := hprod
  have hp₀ (j) (hj : j ∈ Finset.Ico 1 i) : 1 ≤ stageUpper e (j + 1) := by
    have := Finset.mem_Ico.mp hj
    exact hU _ (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ (∏ j ∈ Finset.Ico 1 i, (stageUpper e (j + 1)) ^ (4 : ℕ)) *
        (∏ j ∈ futureIndices e i, stageUpper e j) ^ (2 : ℕ) := by
      refine mul_le_mul (Finset.prod_le_prod₀ (fun j hj => pow_nonneg (zero_le_one.trans (hp₀ j hj)) _)
        (fun j hj => pow_le_pow_right₀ (hp₀ j hj) (by split <;> decide))) ?_ (by positivity)
        (Finset.prod_nonneg fun j hj => pow_nonneg (zero_le_one.trans (hp₀ j hj)) _)
      exact pow_le_pow_right₀ hs₀ (by split <;> decide)
    _ ≤ (Real.log e.X ^ C) ^ (4 : ℕ) * (Real.log e.X ^ C) ^ (2 : ℕ) := by
      rw [Finset.prod_pow]
      exact mul_le_mul (pow_le_pow_left₀ (Finset.prod_nonneg (fun j hj =>
        zero_le_one.trans (hp₀ j hj))) hp _) (pow_le_pow_left₀ (zero_le_one.trans hs₀) hs _)
        (sq_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hL).le];
                congr 1; norm_num; ring

private theorem past_future_disjoint {e : Stage} {i : ℕ} (hi : i ≤ e.m)
    (hdis : ((Finset.range (e.m + 2) : Set ℕ).PairwiseDisjoint e.band)) :
    Disjoint ((Finset.Ico 1 i).biUnion (fun j => e.band (j + 1)))
      ((futureIndices e i).biUnion e.band) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hf
  obtain ⟨j, hj, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨k, hk, hf⟩ := Finset.mem_biUnion.mp hf
  have hj' := Finset.mem_Ico.mp hj
  have hk' := futureIndices_mem.mp hk
  have hn : j + 1 ≠ k := by rcases hk' with rfl | rfl | h <;> omega
  exact Finset.disjoint_left.mp (hdis (Finset.mem_range.mpr (by omega))
    (futureIndices_subset e i hk) hn) hp hf

private theorem secondMain_positive {S : Finset ℕ} {ν : ℕ → ℝ}
    (hp : ∀ p ∈ S, p.Prime) (hν : IsProbabilityWeight S ν) : 0 < secondMain S ν := by
  let E := drawExpansion S ν 2 hp hν.1
  have he : 1 = E.mean * E.mean := by rw [drawExpansion_mean S ν 2 hp hν.1 hν, one_mul]
  rw [← drawExpansion_square_mean S ν hp hν.1]
  apply zero_lt_one.trans_le
  change 1 ≤ E.square.mean
  conv_lhs => rw [he]
  simp only [DivisorExpansion.mean, DivisorExpansion.square, Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro p hp'
  apply Finset.sum_le_sum
  intro q hq
  exact le_mul_of_one_le_right (mul_nonneg (E.coefficient_nonneg p hp') (E.coefficient_nonneg q hq))
    (by exact_mod_cast Nat.gcd_pos_of_pos_left _ (E.divisor_pos p hp'))

private theorem previousWeight_nonneg (S : Option (Finset ℕ × (ℕ → ℝ)))
    (h : ∀ Q ν, S = some (Q, ν) → ∀ p ∈ Q, 0 ≤ ν p) (n : ℕ) :
    0 ≤ QuantSpec.previousWeight S n := by
  cases S with
  | none => exact zero_le_one
  | some S =>
    rcases S with ⟨Q, ν⟩
    unfold QuantSpec.previousWeight primeDrawWeight weightedAverage
    apply Finset.sum_nonneg
    intro q hq
    have hh : 0 ≤ ∏ j, ν (q j) :=
      Finset.prod_nonneg fun j _ => h Q ν rfl _ (Fintype.mem_piFinset.mp hq j)
    exact mul_nonneg hh (by dsimp only; split <;> positivity)

open private extend_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Start

set_option maxHeartbeats 2000000 in
theorem norm : normStatement := by
  classical
  intro b₁ B₁ b₂ B a hE X H m t hSch
  let C : ℝ := B₁ + B + 1 + 1 / 10
  have hC : 0 ≤ C := by unfold C; linarith [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1]
  obtain ⟨K, hK, hfuture⟩ := stage_futureMeanBound hE hSch
  have hearly := earlyCost b₁ B₁ b₂ B a hE X H m t hSch (1 / 100) (by norm_num)
  have hThresh : ∀ᶠ x : ℝ in atTop,
      1152 * K + 96 ≤ x ^ (1 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.mp hThresh
  have htop : Tendsto (fun j => t j (m j)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro U
    filter_upwards [scheduleGrowth hSch U] with j hj
    exact (le_max_right _ _).trans (hj.1 _ le_rfl)
  have ha : ∀ᶠ j in atTop, Real.exp (-(t j (m j) / 2)) ≤ a :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (htop.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually
      (eventually_le_nhds hE.2.2.2.2.1)
  have hbands := (Sched.bandAsymptotics b₁ B₁ b₂ B a hE X H m t hSch).1
  filter_upwards [hSch.1.2.2, hSch.2.2, scheduleGrowth hSch (max 4 T), ha, hbands,
    scheduled_upper_product hE hSch 2, hfuture, hearly, eventually_log_rpow_le hSch.1.1 (6 * C + 1)]
    with j had hj hg ha hbands hsize hfuture hearly hEerr
  intro i hi him k history
  let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
  change e.good i k → (∀ l ∈ Finset.Ico 1 i, e.good l (history l)) → _
  intro hgood hHist r hr
  let Y := e.scale i history
  let P := e.left i k
  let Z := Y / P
  let θ := e.heat
  let W := QuantSpec.previousWeight (e.old i history)
  let D := fun n => e.past (i - 1) history n * e.future i n
  let f := e.vector i k history r
  have hX := had.1.trans_le had.2
  have hL := hsize.1
  have h₄ (l) (hl : l ≤ m j) : 4 ≤ t j l :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hg.1 l hl))
  obtain ⟨hp₁, hp₂, _, hY₁, hY₂, _, _, _⟩ := stage_growth_bounds (e := e) hE hX hL hj h₄ hg.2 ha
    hi him k history hgood hHist (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  have hP : 0 < P := zero_lt_one.trans hp₁
  have hY := hX.trans_le hY₁
  have hZ := div_pos hY hP
  have hθ : 0 < θ := div_pos (Real.exp_pos _) hX
  have hX' : 1 < X j := by by_contra! hh; linarith [Real.log_nonpos hX.le hh]
  have hθ₁ : θ ≤ 1 := by
    apply (div_le_iff₀ hX).mpr
    change StartSpec.stageLength (t j 0) ≤ 1 * X j
    rw [one_mul]
    exact hj.2.2.2.2.1.trans ((Real.sqrt_le_sqrt had.2).trans (sqrt_le_self hX'.le))
  have hLo (l : ℕ) (hl : l ∈ Finset.Ico 1 i) : 0 ≤ (e.ends l).1 := by
    have hh := Finset.mem_Ico.mp hl
    exact zero_le_one.trans (stage_ends hE hL hj (fun l hl => (by norm_num : (1 : ℝ) ≤ 4).trans (h₄ l hl))
      hg.2 ha hh.1 (by change l ≤ m j; omega)).1.le
  obtain ⟨E, hEs, hEe, hEm, hEz⟩ := pastExpansion e i hi him history (fun l hl => (hHist l hl).1) hLo
    hbands.1 (fun l => stageUpper e (l + 1)) (fun l hl p hp => stage_band_upper (stage_primes_subset (hLo l hl) hp)) true
  obtain ⟨F, hFs, hFe, hFm, hFz⟩ := futureExpansion e i
    (fun l hl => hbands.2 l (Finset.mem_range.mp (futureIndices_subset e i hl)))
    hbands.1 (stageUpper e) (fun l hl p hp => stage_band_upper hp) true
  let G := E.mul F
  have hGe (n : ℕ) : G.eval n = W n * D n ^ 2 := by
    rw [DivisorExpansion.eval_mul _ _ _ _ hEs hFs (past_future_disjoint him hbands.1), hEe n, hFe n]
    simp only [ite_true, D, W]
    ring
  have hGz : G.size ≤ Real.log (X j) ^ (6 * C) := by
    rw [DivisorExpansion.size_mul]
    refine (mul_le_mul hEz hFz F.size_nonneg ?_).trans
      (quant_size_combination him hL hC hsize.2.1 hsize.2.2 true)
    exact Finset.prod_nonneg (fun l hl =>
      pow_nonneg (zero_le_one.trans (hsize.2.1 _ (Finset.mem_range.mpr
        (by have := Finset.mem_Ico.mp hl; omega)))) _)
  have hNF (n : ℕ) : 0 ≤ W n := by
    apply previousWeight_nonneg
    intro Q ν hQ p hp
    dsimp only [W, Stage.old] at hQ
    split_ifs at hQ
    · cases Option.some.inj hQ
      have hprime (p) (hp : p ∈ e.primes (i - 1) (history (i - 1))) := (mem_bin.mp hp).1
      exact (harmonicLaw_isProbabilityWeight _ ⟨p, hp⟩ hprime).1 _ hp
  have hf : DownSpec.finiteNorm θ (fun n => W n.toNat) f :=
    cutoff_finiteNorm θ Z hθ hZ r D _ (fun n _ => hNF n.toNat)
  refine ⟨hf, ?_⟩
  have hprod :
      (∏ l ∈ Finset.Ico 1 (i - 1),
        secondMain (e.primes l (history l)) (harmonicLaw (e.primes l (history l)))) ≤
        (t j i) ^ (1 / 100 : ℝ) := by
    have hpos (l) (hl : l ∈ Finset.Ico 1 (i - 1)) :
        0 < secondMain (e.primes l (history l)) (harmonicLaw (e.primes l (history l))) := by
      have hhl := Finset.mem_Ico.mp hl
      have hne := (hHist l (Finset.mem_Ico.mpr ⟨hhl.1, by omega⟩)).1
      exact secondMain_positive (fun p hp => (mem_bin.mp hp).1)
        (harmonicLaw_isProbabilityWeight _ hne (fun p hp => (mem_bin.mp hp).1))
    apply (Real.log_le_log_iff (Finset.prod_pos hpos) (Real.rpow_pos_of_pos (by linarith [h₄ i him]) _)).mp
    rw [Real.log_prod (fun l hl => (hpos l hl).ne'), Real.log_rpow (by linarith [h₄ i him])]
    exact hearly i hi him history hHist
  have hGm : G.mean ≤ (t j i) ^ (1 / 100 : ℝ) * K := by
    rw [DivisorExpansion.mean_mul, hEm, hFm]
    simp only [ite_true]
    have hfpos : 0 ≤ F.mean := Finset.sum_nonneg (fun _ hq => F.coefficient_nonneg _ hq)
    simp only [hFm, ite_true] at hfpos
    exact mul_le_mul hprod (hfuture i) hfpos
      (Real.rpow_nonneg (show 0 ≤ t j i by linarith [h₄ i him]) _)
  let A : ℝ := Z / 4
  let B' : ℝ := 6 * Z
  let J : ShortInterval := ⟨A, B' + θ * B' - A⟩
  have hA : 0 < A := by unfold A; positivity
  have hJ : 0 < J.length := by
    change 0 < B' + θ * B' - A
    have hpos : 0 < θ * B' := by unfold B'; positivity
    dsimp [B', A] at *; linarith
  have hWsum : ∑ n ∈ J.integers, G.eval n.toNat ≤ J.length * G.mean + G.size := by
    have hh := (abs_le.mp (G.longMean J hA.le hJ)).2
    have he : (∑ n ∈ J.integers, G.eval n.toNat) / J.length ≤ G.mean + G.size / J.length := by
      dsimp [WeightMomSpec.longMean] at hh; linarith
    have hb := (div_le_iff₀ hJ).mp he
    rwa [add_mul, div_mul_cancel₀ _ hJ.ne', mul_comm G.mean] at hb
  have hs : DownSpec.supportedOn θ f (Icc A B') := by
    intro y hy n hn
    unfold f Stage.vector cutoffVector
    apply ite_eq_right
    simpa [QuantSpec.locationRange, A, Z, B', div_eq_mul_inv, mul_comm] using hy
  have hpair := pairing_long_bound hθ hA (fun n => W n.toNat) f f hf.1 hf.1 hs
    (fun n => G.eval n.toNat) (fun _ => by
      rw [hGe]; exact mul_nonneg (hNF _) (sq_nonneg _)) (fun y hy n hn => by
        have hy' : y ∈ QuantSpec.locationRange Z (1 / 4) 6 := by
          simpa [QuantSpec.locationRange, A, Z, B', div_eq_mul_inv, mul_comm] using hy
        rw [hGe]
        have hfval : f y n = zeroExtend r n * (D n.toNat : ℂ) := by
          change (if y ∈ QuantSpec.locationRange Z (1 / 4) 6 then
            zeroExtend r n * (D n.toNat : ℂ) else 0) = _
          exact ite_eq_left hy'
        have hfn : ‖f y n‖ ≤ |D n.toNat| := by
          rw [hfval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (extend_bound r hr n) (abs_nonneg _)
        rw [norm_mul, norm_mul, conjugate, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hNF _), ← pow_two]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hfn 2).trans_eq
          (sq_abs _)) (hNF _))
  have hJmax : J.length ≤ 12 * Z := by
    change B' + θ * B' - A ≤ _
    linarith [mul_le_mul_of_nonneg_right hθ₁ (show 0 ≤ B' by unfold B'; positivity),
      show B' = 6 * Z from rfl]
  change P ≤ Real.log (X j) ^ (1 / 10 : ℝ) at hp₂
  have hPlog : P ≤ Real.log (X j) := hp₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num : (1 / 10 : ℝ) ≤ 1))
  have hsizeZ : G.size ≤ Z := by
    refine hGz.trans ((le_div_iff₀ hP).mpr ?_)
    calc
      _ ≤ Real.log (X j) ^ (6 * C) * Real.log (X j) :=
        mul_le_mul_of_nonneg_left hPlog (by positivity)
      _ = Real.log (X j) ^ (6 * C + 1) := by
        rw [Real.rpow_add (zero_lt_one.trans hL), Real.rpow_one]
      _ ≤ _ := hEerr.trans hY₁
  have hg₀ : 0 ≤ G.mean := Finset.sum_nonneg (fun _ hq => G.coefficient_nonneg _ hq)
  have hCnorm : B' / A ^ 2 = 96 / Z := by unfold A B'; field_simp; ring
  have hlim := hT (t j i) ((le_max_right _ _).trans ((le_max_right _ _).trans (hg.1 i him)))
  let T' := (t j i) ^ (1 / 100 : ℝ)
  have hT' : 1 ≤ T' := Real.one_le_rpow (by linarith [h₄ i him]) (by norm_num)
  have hbound : (DownSpec.pairing θ (fun n => W n.toNat) f f).re ≤ T' ^ 2 := by
    calc
      _ ≤ ‖DownSpec.pairing θ (fun n => W n.toNat) f f‖ := Complex.re_le_norm _
      _ ≤ B' / A ^ 2 * ∑ n ∈ J.integers, G.eval n.toNat := hpair
      _ ≤ B' / A ^ 2 * (J.length * G.mean + G.size) :=
        mul_le_mul_of_nonneg_left hWsum (by unfold B'; positivity)
      _ ≤ 96 / Z * (12 * Z * (T' * K) + Z) := by
        rw [hCnorm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul hJmax hGm hg₀ (by positivity)) hsizeZ
      _ = 1152 * K * T' + 96 := by
        rw [show 12 * Z * (T' * K) + Z = Z * (12 * (T' * K) + 1) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (show Z ≠ 0 from hZ.ne')]
        ring
      _ ≤ (1152 * K + 96) * T' := by nlinarith
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hlim (zero_le_one.trans hT')
  change Real.sqrt ((DownSpec.pairing θ (fun n => W n.toNat) f f).re) ≤ T'
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq (zero_le_one.trans hT'))

private theorem finite_bin_partition (lower upper t : ℝ) (hl : 0 < lower) :
    ∃ N, ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint (bin lower upper t) ∧
      (Finset.range N).biUnion (bin lower upper t) = completePrimeBand lower upper := by
  classical
  let P := binLeft lower t
  let u := DownSpec.bandWidth t
  have hq : 1 < 1 + u := lt_add_of_pos_right _ (Real.exp_pos _)
  have hmono : Monotone P := fun _ _ hh =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hh) hl.le
  have hP₀ : P 0 = lower := by simp [P, binLeft]
  have hPstep (k) : P (k + 1) = P k * (1 + u) := by simp [P, binLeft, u, pow_succ, mul_assoc]
  have hbig (x : ℝ) : ∃ k, x ≤ P k :=
    (((tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop hl).eventually_ge_atTop x).exists
  let N := Nat.find (hbig upper)
  refine ⟨N, ?_, ?_⟩
  · have hd (a b : ℕ) (h : a < b) : Disjoint (bin lower upper t a) (bin lower upper t b) := by
      apply Finset.disjoint_left.mpr
      intro p ha hb
      have hh := (mem_bin.mp ha).2.2.2
      change (p : ℝ) ≤ P a * (1 + u) at hh
      rw [← hPstep] at hh
      exact (not_le_of_gt (mem_bin.mp hb).2.1) (hh.trans (hmono h))
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hd _ _ h
    · exact (hd _ _ h).symm
  · apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hp
      exact bin_subset hl.le k hp
    · intro p hp
      obtain ⟨hprime, hp₁, hp₂⟩ := (mem_completePrimeBand _ _ _).mp hp
      let n := Nat.find (hbig p)
      have hn : (p : ℝ) ≤ P n := Nat.find_spec (hbig p)
      have hnN : n ≤ N := Nat.find_min' (hbig p) (hp₂.trans (Nat.find_spec (hbig upper)))
      have hn₀ : 0 < n := by
        by_contra! h
        rw [show n = 0 by omega, hP₀] at hn
        exact (not_le_of_gt hp₁) hn
      have hlf : P (n - 1) < (p : ℝ) := lt_of_not_ge
        (Nat.find_min (hbig p) (by omega))
      refine Finset.mem_biUnion.mpr ⟨n - 1, Finset.mem_range.mpr (by omega),
        mem_bin.mpr ⟨hprime, hlf, hp₂, ?_⟩⟩
      change (p : ℝ) ≤ P (n - 1) * (1 + u)
      rwa [← hPstep, show n - 1 + 1 = n by omega]

private def badPrimes (lower upper t : ℝ) : Finset ℕ := by
  classical
  exact (completePrimeBand lower upper).filter fun p =>
    ¬ ∃ k, retained lower upper t k ∧ p ∈ bin lower upper t k

private theorem bin_weight_partition {lower upper t : ℝ} (hl : 0 < lower)
    (hS : (completePrimeBand lower upper).Nonempty) :
    ∃ K : Finset ℕ, (∀ k ∈ K, retained lower upper t k) ∧
      (∑ k ∈ K, harmonicMass (bin lower upper t k) / harmonicMass (completePrimeBand lower upper)) ≤ 1 ∧
      ∀ n,
        bandWeight (completePrimeBand lower upper) n =
          (harmonicMass (completePrimeBand lower upper))⁻¹ *
            (∑ p ∈ badPrimes lower upper t, if p ∣ n then 1 else 0) +
          ∑ k ∈ K, (harmonicMass (bin lower upper t k) / harmonicMass (completePrimeBand lower upper)) *
            bandWeight (bin lower upper t k) n := by
  classical
  obtain ⟨N, hdis, hcover⟩ := finite_bin_partition lower upper t hl
  let K := (Finset.range N).filter fun k => retained lower upper t k
  let S := completePrimeBand lower upper
  let B := bin lower upper t
  let Z := badPrimes lower upper t
  have hK (k) (hk : k ∈ K) := (Finset.mem_filter.mp hk).2
  have hKS : K.biUnion B ⊆ S := Finset.biUnion_subset.mpr (fun k _ => bin_subset hl.le k)
  have hZ : Z = S \ K.biUnion B := by
    ext p
    unfold Z badPrimes
    rw [Finset.mem_filter, Finset.mem_sdiff]
    apply and_congr_right
    intro hp
    apply not_congr
    constructor
    · rintro ⟨k, hk, hpk⟩
      have hp' : p ∈ (Finset.range N).biUnion B := hcover.symm ▸ hp
      obtain ⟨l, hl', hpl⟩ := Finset.mem_biUnion.mp hp'
      have he : k = l := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hh := (mem_bin.mp hpk).2.2.2
          have hh' := (mem_bin.mp hpl).2.1
          have hP : Monotone (binLeft lower t) := fun a b hab =>
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.exp_nonneg _)) hab) hl.le
          have hstep : binLeft lower t (k + 1) = binLeft lower t k * (1 + DownSpec.bandWidth t) := by
            simp [binLeft, pow_succ, mul_assoc]
          exact (not_le_of_gt hh') (hh.trans (hstep ▸ hP h))
        · have hh := (mem_bin.mp hpl).2.2.2
          have hh' := (mem_bin.mp hpk).2.1
          have hP : Monotone (binLeft lower t) := fun a b hab =>
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.exp_nonneg _)) hab) hl.le
          have hstep : binLeft lower t (l + 1) = binLeft lower t l * (1 + DownSpec.bandWidth t) := by
            simp [binLeft, pow_succ, mul_assoc]
          exact (not_le_of_gt hh') (hh.trans (hstep ▸ hP h))
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hl', he ▸ hk⟩, hpl⟩
    · intro h
      obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp h
      exact ⟨k, hK k hk, hpk⟩
  have hM : 0 < harmonicMass S := harmonicMass_pos S hS
    (fun p hp => ((mem_completePrimeBand _ _ _).mp hp).1)
  have hd : (K : Set ℕ).PairwiseDisjoint B :=
    hdis.subset (fun k hk => (Finset.mem_filter.mp hk).1)
  have hmass : (∑ k ∈ K, harmonicMass (B k)) ≤ harmonicMass S := by
    unfold harmonicMass
    rw [← Finset.sum_biUnion hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg hKS (fun p _ _ => by positivity)
  refine ⟨K, hK, by rw [← Finset.sum_div]; exact (div_le_one hM).mpr hmass, ?_⟩
  intro n
  change bandWeight S n = (harmonicMass S)⁻¹ * (∑ p ∈ Z, if p ∣ n then 1 else 0) +
    ∑ k ∈ K, harmonicMass (B k) / harmonicMass S * bandWeight (B k) n
  have hbin (k) (hk : k ∈ K) :
      harmonicMass (B k) / harmonicMass S * bandWeight (B k) n =
        (harmonicMass S)⁻¹ * ∑ p ∈ B k, if p ∣ n then 1 else 0 := by
    have hmk : 0 < harmonicMass (B k) :=
      harmonicMass_pos _ (hK k hk).1 (fun p hp => (mem_bin.mp hp).1)
    unfold bandWeight
    field_simp
  rw [Finset.sum_congr rfl hbin, ← Finset.mul_sum, ← mul_add, ← Finset.sum_biUnion hd, hZ]
  unfold bandWeight
  rw [Finset.sum_sdiff hKS]

private def omittedExpansion (S Z : Finset ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, Nat.Prime p) (hZ : Z ⊆ S) : DivisorExpansion where
  Label := ℕ
  labels := Z
  divisor p := p
  coefficient p := harmonicLaw S p
  divisor_pos p h := (hp p (hZ h)).pos
  coefficient_nonneg p h := (harmonicLaw_isProbabilityWeight S hS hp).1 p (hZ h)

private theorem omittedExpansion_props (S Z : Finset ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, Nat.Prime p) (hZ : Z ⊆ S) :
    let E := omittedExpansion S Z hS hp hZ
    E.primeSupport S ∧
    (∀ n, E.eval n = (harmonicMass S)⁻¹ * ∑ p ∈ Z, if p ∣ n then 1 else 0) ∧
    E.mean = harmonicMass Z / harmonicMass S := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro q hq p hprime hdiv
    rw [(Nat.prime_dvd_prime_iff_eq hprime (hp q (hZ hq))).mp hdiv]
    exact hZ hq
  · intro n
    simp only [DivisorExpansion.eval, omittedExpansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp'
    have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast (hp _ (hZ hp')).ne_zero
    have hM := harmonicMass_pos S hS hp
    by_cases hn : p ∣ n
    · simp only [divisorIndicator, ite_eq_left hn, harmonicLaw, mul_one]
      field_simp
    · simp [divisorIndicator, hn]
  · unfold DivisorExpansion.mean harmonicMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    change ℕ at p
    change 1 / ((p : ℝ) * harmonicMass S) = (1 / (p : ℝ)) / harmonicMass S
    ring

private theorem correlation_mix (θ A B : ℝ) (hθ : 0 < θ) (hA : 0 < A)
    (r : ArithmeticSequence) (b : DownSpec.Representative)
    (hb : DownSpec.measurableRepresentative b) (hs : DownSpec.supportedOn θ b (Icc A B))
    (hu : ∀ y > 0, ∀ n ∈ (DownSpec.window θ y).integers, ‖b y n‖ ≤ 1)
    (K : Finset ℕ) (D₀ : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (c : ℕ → ℝ) :
    correlation θ (fun n => D₀ n + ∑ k ∈ K, c k * D k n) r b =
      correlation θ D₀ r b + ∑ k ∈ K, (c k : ℂ) * correlation θ (D k) r b := by
  classical
  let g (W : ℕ → ℝ) (y : ℝ) :=
    DownSpec.pairingIntegrand θ (fun n => W n.toNat) (fun _ => zeroExtend r) b y
  have he (y : ℝ) : g (fun n => D₀ n + ∑ k ∈ K, c k * D k n) y =
      g D₀ y + ∑ k ∈ K, (c k : ℂ) * g (D k) y := by
    simp only [g, DownSpec.pairingIntegrand, ShortInterval.average, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
      div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    congr 1
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hg (W) : IntegrableOn (g W) (Ioi 0) QuantSpec.locationMeasure :=
    pairing_integrand_integrable θ A B hθ hA _ _ b hb hs hu
  unfold correlation DownSpec.pairing
  change (∫ y in Ioi 0, g (fun n => D₀ n + ∑ k ∈ K, c k * D k n) y ∂QuantSpec.locationMeasure) = _
  simp_rw [he]
  rw [integral_add (hg D₀) (integrable_finsetSum _ (fun k hk => (hg (D k)).const_mul _)),
    integral_finsetSum K (fun k hk => (hg (D k)).const_mul _)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_const_mul]

set_option maxHeartbeats 2250000 in
theorem select : selectStatement.{u,v} := by
  classical
  intro b₁ B₁ b₂ B a hE N k d M basis F hF X H m t hSch
  obtain ⟨C₁, hC₁, hLoss⟩ := loss b₁ B₁ b₂ B a hE
  let C := B₁ + B + 1 + 1 / 10
  have hC : 0 ≤ C := by unfold C; linarith [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).eventually_ge_atTop (2 * (128 * C₁ + 16)))
  have htop : Tendsto (fun j => t j (m j)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro U
    filter_upwards [scheduleGrowth hSch U] with j hj
    exact (le_max_right _ _).trans (hj.1 _ le_rfl)
  have ha : ∀ᶠ j in atTop, Real.exp (-(t j (m j) / 2)) ≤ a :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (htop.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually
      (eventually_le_nhds hE.2.2.2.2.1)
  have hbands := (Sched.bandAsymptotics b₁ B₁ b₂ B a hE X H m t hSch).1
  filter_upwards [hSch.1.2.2, hSch.2.2, scheduleGrowth hSch (max 4 T), ha, hbands,
    scheduled_upper_product hE hSch 2, hLoss X H m t hSch, eventually_log_rpow_le hSch.1.1 (7 * C + 1)]
    with j had hj hg ha hbands hsize hLoss hEerr
  intro i hi him history
  let e := sequenceStage b₁ B₁ b₂ B a 2 X m t j
  change (∀ l ∈ Finset.Ico 1 i, e.good l (history l)) → _
  intro hHist r b hr hb hIn
  let Y := e.scale i history
  let θ := e.heat
  let τ := t j i
  let S := e.band (i + 1)
  let Z := badPrimes (e.ends i).1 (e.ends i).2 τ
  let D₀ := fun n => (harmonicMass S)⁻¹ * ∑ p ∈ Z, if p ∣ n then (1 : ℝ) else 0
  let D := fun n => e.past i history n * e.future i n
  have hX := had.1.trans_le had.2
  have hL := hsize.1
  have h₄ (l) (hl : l ≤ m j) : 4 ≤ t j l :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hg.1 l hl))
  have hτ : 0 < τ := by dsimp [τ]; linarith [h₄ i him]
  have hθ : 0 < θ := div_pos (Real.exp_pos _) hX
  have hX' : 1 < X j := by by_contra! hh; linarith [Real.log_nonpos hX.le hh]
  have hθ₁ : θ ≤ 1 := by
    apply (div_le_iff₀ hX).mpr
    change StartSpec.stageLength (t j 0) ≤ 1 * X j
    rw [one_mul]
    exact hj.2.2.2.2.1.trans ((Real.sqrt_le_sqrt had.2).trans (sqrt_le_self hX'.le))
  have hLo (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ m j) : 0 < (e.ends l).1 := by
    exact zero_lt_one.trans (stage_ends (e := e) hE hL hj
      (fun l hl => (by norm_num : (1 : ℝ) ≤ 4).trans (h₄ l hl)) hg.2 ha hl hl').1
  have hLo' (l : ℕ) (hl : l ∈ Finset.Ico 1 i) : 0 ≤ (e.ends l).1 :=
    (hLo l (Finset.mem_Ico.mp hl).1 (by have := (Finset.mem_Ico.mp hl).2; omega)).le
  have hY : X j ≤ Y := by
    apply le_mul_of_one_le_right hX.le
    apply Finset.one_le_prod₀
    intro l hl
    have hh := Finset.mem_Ico.mp hl
    refine (stage_ends (e := e) hE hL hj (fun l hl => (by norm_num : (1 : ℝ) ≤ 4).trans (h₄ l hl))
      hg.2 ha hh.1 (by change l ≤ m j; omega)).1.le.trans ?_
    exact le_mul_of_one_le_right (hLo' _ hl)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_nonneg _)))
  have hY₀ := hX.trans_le hY
  have hS : S.Nonempty := hbands.2 _ (by omega)
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime := band_primes hp
  have hM := harmonicMass_pos S hS hp
  have hZ : Z ⊆ S := Finset.filter_subset _ _
  let E₀ := omittedExpansion S Z hS hp hZ
  obtain ⟨hE₀s, hE₀e, hE₀m⟩ := omittedExpansion_props S Z hS hp hZ
  have hE₀z : E₀.size ≤ stageUpper e (i + 1) := by
    have hm : E₀.mean ≤ 1 := by
      rw [hE₀m]
      apply (div_le_one hM).mpr
      exact Finset.sum_le_sum_of_subset_of_nonneg hZ (fun p _ _ => by positivity)
    have hb : 1 ≤ stageUpper e (i + 1) := hsize.2.1 _ (Finset.mem_range.mpr (by omega))
    calc
      _ ≤ E₀.mean * stageUpper e (i + 1) := by
        unfold DivisorExpansion.size DivisorExpansion.mean
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left
          (stage_band_upper (hZ hq)) (E₀.coefficient_nonneg _ hq))
      _ ≤ _ := mul_le_of_le_one_left (zero_le_one.trans hb) hm
  obtain ⟨E, hEs, hEe, hEm, hEz⟩ := pastExpansion e i hi him history (fun l hl => (hHist l hl).1) hLo'
    hbands.1 (fun l => stageUpper e (l + 1))
    (fun l hl p hp => stage_band_upper (stage_primes_subset (hLo' l hl) hp)) false
  obtain ⟨F', hFs, hFe, hFm, hFz⟩ := futureExpansion e i
    (fun l hl => hbands.2 l (Finset.mem_range.mp (futureIndices_subset e i hl)))
    hbands.1 (stageUpper e) (fun l hl p hp => stage_band_upper hp) false
  let G := (E.mul F').mul E₀
  have hDis : Disjoint (((Finset.Ico 1 i).biUnion (fun l => e.band (l + 1))) ∪
      (futureIndices e i).biUnion e.band) S := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨l, hl, hp⟩ := Finset.mem_biUnion.mp h
      have hh := Finset.mem_Ico.mp hl
      exact Finset.disjoint_left.mp (hbands.1 (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)) (by omega)) hp hp'
    · obtain ⟨l, hl, hp⟩ := Finset.mem_biUnion.mp h
      have hh := futureIndices_mem.mp hl
      have hne : l ≠ i + 1 := by rcases hh with rfl | rfl | h <;> omega
      exact Finset.disjoint_left.mp (hbands.1 (futureIndices_subset e i hl)
        (Finset.mem_range.mpr (by omega)) hne) hp hp'
  have hGe (n : ℕ) : G.eval n = D n * D₀ n := by
    rw [DivisorExpansion.eval_mul _ _ _ _
      (DivisorExpansion.support_mul _ _ _ _ hEs hFs) hE₀s hDis,
      DivisorExpansion.eval_mul _ _ _ _ hEs hFs (past_future_disjoint him hbands.1), hE₀e, hEe, hFe]
    rfl
  have hGm : G.mean ≤ C₁ / τ ^ 2 := by
    change ((E.mul F').mul E₀).mean ≤ _
    rw [DivisorExpansion.mean_mul, DivisorExpansion.mean_mul, hEm, hFm, hE₀m]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    exact (div_le_iff₀ hM).mpr (hLoss i hi him)
  have hGz : G.size ≤ Real.log (X j) ^ (7 * C) := by
    have hE₀pow : E₀.size ≤ Real.log (X j) ^ C := by
      refine hE₀z.trans ((le_trans ?_ hsize.2.2))
      have he := Finset.prod_le_prod_of_subset_of_one_le₀ (f := stageUpper e)
        (show {i + 1} ⊆ Finset.range (m j + 2) by simp [Finset.mem_range]; omega)
        (fun l hl => le_trans zero_le_one (hsize.2.1 l (by have := Finset.mem_singleton.mp hl; subst l; exact Finset.mem_range.mpr (by omega))))
        (fun l hl _ => hsize.2.1 l hl)
      simpa only [Finset.prod_singleton] using he
    change ((E.mul F').mul E₀).size ≤ _
    rw [DivisorExpansion.size_mul, DivisorExpansion.size_mul]
    have hb := (mul_le_mul hEz hFz F'.size_nonneg
      (Finset.prod_nonneg fun l hl => pow_nonneg (zero_le_one.trans (hsize.2.1 _
        (Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega)))) _)).trans
      (quant_size_combination him hL hC hsize.2.1 hsize.2.2 false)
    calc
      _ ≤ Real.log (X j) ^ (6 * C) * Real.log (X j) ^ C :=
        mul_le_mul hb hE₀pow E₀.size_nonneg (by positivity)
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans hL)]; congr 1; ring
  let A := Y / 2
  let B' := 4 * Y
  let J : ShortInterval := ⟨A, B' + θ * B' - A⟩
  have hA : 0 < A := by unfold A; positivity
  have hJ : 0 < J.length := by
    change 0 < B' + θ * B' - A
    have hpos : 0 < θ * B' := by unfold B'; positivity
    dsimp [B', A] at *; linarith
  have hu (y) (hy : 0 < y) (n : ℤ) (hn : n ∈ (DownSpec.window θ y).integers) : ‖b y n‖ ≤ 1 :=
    Atoms.closedAtomHullUnitBound basis F (DownSpec.window θ y) hF
      (sampleOn (DownSpec.window θ y) (b y)) (hb.2.2 y hy) ⟨n, hn⟩
  have hs : DownSpec.supportedOn θ b (Icc A B') := by
    simpa only [A, B', DownSpec.levelScale, pow_zero, mul_one, one_mul, QuantSpec.locationRange,
      div_eq_mul_inv, mul_comm] using hb.2.1
  have hbnd := pairing_long_bound hθ hA (fun n => D n.toNat * D₀ n.toNat) (fun _ => zeroExtend r)
    b (fun _ => measurable_const) hb.1 hs (fun n => G.eval n.toNat)
    (fun _ => Finset.sum_nonneg (fun q hq =>
      mul_nonneg (G.coefficient_nonneg _ hq) (by unfold divisorIndicator; split <;> positivity)))
    (fun y hy n hn => by
      have hGn : 0 ≤ G.eval n.toNat := Finset.sum_nonneg (fun q hq =>
        mul_nonneg (G.coefficient_nonneg _ hq) (by unfold divisorIndicator; split <;> positivity))
      rw [← hGe, norm_mul, norm_mul, conjugate, norm_star, Complex.norm_real, Real.norm_of_nonneg hGn]
      exact mul_le_of_le_one_right hGn ((mul_le_of_le_one_left (norm_nonneg _) (extend_bound r hr n)).trans
        (hu y (hA.trans_le hy.1) n hn)))
  have hsum : ∑ n ∈ J.integers, G.eval n.toNat ≤ J.length * G.mean + G.size := by
    have hh := (abs_le.mp (G.longMean J hA.le hJ)).2
    have he : (∑ n ∈ J.integers, G.eval n.toNat) / J.length ≤ G.mean + G.size / J.length := by
      dsimp [WeightMomSpec.longMean] at hh; linarith
    have hh' := (div_le_iff₀ hJ).mp he
    rwa [add_mul, div_mul_cancel₀ _ hJ.ne', mul_comm G.mean] at hh'
  have hτL : τ ≤ Real.log (X j) := by
    have he : Real.exp (t j (m j)) = Real.log (Real.log (X j)) := by
      rw [hj.2.1, Real.exp_log (Real.log_pos hL)]
    have ht := monoStages (fun l hl => (by norm_num : (1 : ℝ) ≤ 4).trans (h₄ l hl)) hg.2 him le_rfl
    linarith [Real.add_one_le_exp (t j (m j)), Real.log_le_sub_one_of_pos (zero_lt_one.trans hL)]
  have herr : G.size ≤ Y / τ := by
    apply (le_div_iff₀ hτ).mpr
    calc
      _ ≤ Real.log (X j) ^ (7 * C) * Real.log (X j) :=
        mul_le_mul hGz hτL hτ.le (by positivity)
      _ = Real.log (X j) ^ (7 * C + 1) := by rw [Real.rpow_add (zero_lt_one.trans hL), Real.rpow_one]
      _ ≤ _ := hEerr.trans hY
  have hJmax : J.length ≤ 8 * Y := by
    change B' + θ * B' - A ≤ _
    linarith [mul_le_mul_of_nonneg_right hθ₁ (show 0 ≤ B' by unfold B'; positivity),
      show B' = 4 * Y from rfl]
  have hg₀ : 0 ≤ G.mean := Finset.sum_nonneg (fun _ hq => G.coefficient_nonneg _ hq)
  have hbnd' : ‖correlation θ (fun n => D n * D₀ n) r b‖ ≤ τ ^ (-1 / 100 : ℝ) / 2 := by
    have hc₀ : B' / A ^ 2 = 16 / Y := by unfold A B'; field_simp; ring
    calc
      _ ≤ B' / A ^ 2 * ∑ n ∈ J.integers, G.eval n.toNat := hbnd
      _ ≤ B' / A ^ 2 * (J.length * G.mean + G.size) :=
        mul_le_mul_of_nonneg_left hsum (by unfold B'; positivity)
      _ ≤ 16 / Y * (8 * Y * (C₁ / τ ^ 2) + Y / τ) := by
        rw [hc₀]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hJmax hGm hg₀ (by positivity)) herr) (by positivity)
      _ = 128 * C₁ / τ ^ 2 + 16 / τ := by field_simp; ring
      _ ≤ (128 * C₁ + 16) / τ := by
        rw [add_div]
        gcongr
        nlinarith [h₄ i him]
      _ ≤ _ := by
        apply (div_le_iff₀ hτ).mpr
        have hh := hT τ ((le_max_right _ _).trans ((le_max_right _ _).trans (hg.1 i him)))
        have he : τ ^ (-1 / 100 : ℝ) * τ = τ ^ (99 / 100 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one τ]
          rw [← Real.rpow_add hτ]
          congr 1
          norm_num
        rw [show τ ^ (-1 / 100 : ℝ) / 2 * τ = (τ ^ (-1 / 100 : ℝ) * τ) / 2 by ring, he]
        linarith
  obtain ⟨K, hgood, hMass, hpart⟩ := bin_weight_partition (hLo i hi him) hS
  let mix (k : ℕ) := harmonicMass (e.primes i k) / harmonicMass S
  let CTest (k : ℕ) := correlation θ (fun n => D n * bandWeight (e.primes i k) n) r b
  have hm (k) : 0 ≤ mix k := by unfold mix; exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hM.le
  have heq : correlation θ (fun n => e.past i history n * bandWeight S n * e.future i n) r b =
      correlation θ (fun n => D n * D₀ n) r b + ∑ k ∈ K, (mix k : ℂ) * CTest k := by
    rw [← correlation_mix θ A B' hθ hA r b hb.1 hs hu K (fun n => D n * D₀ n)
      (fun k n => D n * bandWeight (e.primes i k) n) mix]
    apply congrArg (fun D' => correlation θ D' r b)
    funext n
    rw [show bandWeight S n = D₀ n + ∑ k ∈ K, mix k * bandWeight (e.primes i k) n from hpart n]
    calc
      _ = D n * (D₀ n + ∑ k ∈ K, mix k * bandWeight (e.primes i k) n) := by unfold D; ring
      _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
  change τ ^ (-1 / 100 : ℝ) ≤
    ‖correlation θ (fun n => e.past i history n * bandWeight S n * e.future i n) r b‖ at hIn
  rw [heq] at hIn
  have htarget : 0 < τ ^ (-1 / 100 : ℝ) := Real.rpow_pos_of_pos hτ _
  have hKn : K.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, add_zero] at hIn
    linarith
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image K (fun k => ‖CTest k‖) hKn
  have hCorr : τ ^ (-1 / 100 : ℝ) / 2 ≤ ‖CTest k‖ := by
    have hsum : ‖∑ l ∈ K, (mix l : ℂ) * CTest l‖ ≤ ‖CTest k‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ l ∈ K, mix l * ‖CTest k‖ := by
          apply Finset.sum_le_sum
          intro l hl
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm l)]
          exact mul_le_mul_of_nonneg_left (hmax l hl) (hm l)
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hMass
    linarith [norm_add_le (correlation θ (fun n => D n * D₀ n) r b)
      (∑ l ∈ K, (mix l : ℂ) * CTest l)]
  refine ⟨k, hgood k hk, hCorr.trans_eq ?_⟩
  congr 1
  unfold CTest
  apply congrArg (fun D' => correlation θ D' r b)
  funext n
  change D n * bandWeight (e.primes i k) n = e.past i history n *
    primeDrawWeight (e.primes i k) (harmonicLaw (e.primes i k)) 1 n * e.future i n
  have he := bandWeight_eq_primeDrawWeight (e.primes i k) n (hgood k hk).1
    (fun p hp => (mem_bin.mp hp).1)
  rw [← he]
  unfold D
  ring

end

end LocalUniformity.BinStep
