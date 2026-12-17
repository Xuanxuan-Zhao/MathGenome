import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace ComplexShiftLimits.RadialComparison

open ResidueSpec RadialSpec RadialComparisonSpec
open OrdinaryV89 (PrimeIntegers)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

noncomputable section

open private large_sum_eventually from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries
open private prime_residue_eq_of_coordinate_eq live_translate_iff live_iff_mask_one
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.HaarDisplacement

private def logRadius {B : Set Nat.Primes} (a : RadialLogWeights B) (z : ProfiniteInt) : ℝ :=
  centredSeries (smallRadialWeight B a) z + largeRadialSeries B a z

private def logCutoff {B : Set Nat.Primes} (a : RadialLogWeights B)
    (N : ℕ) (z : ProfiniteInt) : ℝ :=
  ∑ p ∈ primesThrough N,
    ((smallRadialWeight B a p + largeRadialWeight B a p) * (valuation p z : ℝ) -
      smallRadialWeight B a p * valuationMean p)

private theorem logCutoff_sub {B : Set Nat.Primes} (a : RadialLogWeights B)
    (N : ℕ) (z w : ProfiniteInt) :
    logCutoff a N z - logCutoff a N w =
      ∑ p ∈ primesThrough N, (smallRadialWeight B a p + largeRadialWeight B a p) *
        ((valuation p z : ℝ) - valuation p w) := by
  rw [logCutoff, logCutoff, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

/-- The large-prime terms stabilize almost surely along the same subsequence
    on which the centred small-prime terms converge. -/
private theorem logCutoff_subsequence {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ z ∂residueHaar, Tendsto (fun i => logCutoff a (ns i) z) atTop (𝓝 (logRadius a z)) := by
  have hLp := (RadialSeries.smallSeriesL2 B a ha 0).2.2
  have hTranslate (z : ProfiniteInt) : translate 0 z = z := by
    change z + (0 : ℤ) = z
    rw [Int.cast_zero, add_zero]
  simp only [hTranslate] at hLp
  have hs : TendstoInMeasure residueHaar
      (fun N z => centredPrimeSum (smallRadialWeight B a) N z) atTop
      (centredSeries (smallRadialWeight B a)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hLp
  obtain ⟨ns, hns, hlim⟩ := hs.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hlim, large_sum_eventually ha 0] with z hz hlarge
  simp only [hTranslate] at hlarge
  have he : (fun i => ∑ p ∈ primesThrough (ns i),
      largeRadialWeight B a p * (valuation p z : ℝ)) =ᶠ[atTop]
      (fun _ => largeRadialSeries B a z) := hns.tendsto_atTop.eventually hlarge
  have hL := tendsto_const_nhds.congr' he.symm
  apply (hz.add hL).congr
  intro i
  simp only [logCutoff, ResidueSpec.centredPrimeSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

open Classical in
private theorem weight_sum {B : Set Nat.Primes} (a : RadialLogWeights B) (p : Nat.Primes) :
    smallRadialWeight B a p + largeRadialWeight B a p =
      if hp : p ∉ B then a ⟨p, hp⟩ else 0 := by
  classical
  by_cases hp : p ∈ B
  · simp [RadialSpec.smallRadialWeight, RadialSpec.largeRadialWeight, hp]
  · by_cases hw : |a ⟨p, hp⟩| ≤ 1
    · simp [RadialSpec.smallRadialWeight, RadialSpec.largeRadialWeight, hp, hw, not_lt_of_ge hw]
    · simp [RadialSpec.smallRadialWeight, RadialSpec.largeRadialWeight, hp, hw, lt_of_not_ge hw]

private theorem logRadius_sub_single {B : Set Nat.Primes} {a : RadialLogWeights B}
    (p : Nat.Primes) (hp : p ∉ B) {z w : ProfiniteInt}
    (hzw : ∀ q ≠ p, z q = w q) {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hz : Tendsto (fun i => logCutoff a (ns i) z) atTop (𝓝 (logRadius a z)))
    (hw : Tendsto (fun i => logCutoff a (ns i) w) atTop (𝓝 (logRadius a w))) :
    logRadius a z - logRadius a w = a ⟨p, hp⟩ *
      ((valuation p z : ℝ) - valuation p w) := by
  classical
  refine tendsto_nhds_unique ((hz.sub hw).congr' ?_) tendsto_const_nhds
  filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop p.val)] with i hi
  rw [logCutoff_sub, Finset.sum_eq_single p, weight_sum, dite_eq_left hp]
  · intro q _ hq
    simp [ResidueSpec.valuation, hzw q hq]
  · intro hp'
    exact (hp' (by simpa [primesThrough] using hi)).elim

private theorem logRadius_translate_eq {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) (d : ProfiniteInt)
    (hd : ∀ p : {p : Nat.Primes // p ∉ B}, a p ≠ 0 → d p.val = 0) :
    ∀ᵐ z ∂residueHaar, logRadius a (d + z) = logRadius a z := by
  classical
  obtain ⟨ns, _, hns⟩ := logCutoff_subsequence ha
  filter_upwards [hns, (ResidueHaar.translationInvariant d).quasiMeasurePreserving.ae hns]
    with z hz hdZ
  apply tendsto_nhds_unique hdZ
  apply hz.congr
  intro i
  rw [← sub_eq_zero, logCutoff_sub]
  apply Finset.sum_eq_zero
  intro p _
  rw [weight_sum]
  split
  next hp =>
    by_cases h : a ⟨p, hp⟩ = 0
    · rw [h, zero_mul]
    · simp [ResidueSpec.valuation, Pi.add_apply, hd ⟨p, hp⟩ h]
  next => simp

private theorem valuation_eq_of_norm_eq (p : Nat.Primes) {x y : PrimeIntegers p}
    (hy : y ≠ 0) (h : ‖x‖ = ‖y‖) : x.valuation = y.valuation := by
  have hx : x ≠ 0 := fun hx => hy (norm_eq_zero.mp (by simpa [hx] using h.symm))
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  rw [PadicInt.norm_eq_zpow_neg_valuation hx, PadicInt.norm_eq_zpow_neg_valuation hy,
    zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne', neg_inj, Nat.cast_inj] at h
  exact h

private theorem valuation_add_of_norm_lt (p : Nat.Primes) {x y : PrimeIntegers p}
    (hy : y ≠ 0) (h : ‖x‖ < ‖y‖) : (x + y).valuation = y.valuation :=
  valuation_eq_of_norm_eq p hy
    ((PadicInt.norm_add_eq_max_of_ne h.ne).trans (max_eq_right h.le))

private theorem compareLocal (p : Nat.Primes) (d : PrimeIntegers p) (A C K : ℝ)
    (h : ∀ y : PrimeIntegers p, y ≠ 0 → d + y ≠ 0 →
      A * (y.valuation : ℝ) - C * ((d + y).valuation : ℝ) = K) :
    A = C ∧ (A ≠ 0 → d = 0) := by
  by_cases hd : d = 0
  · subst d
    have h₀ := h 1 one_ne_zero (by simp)
    have h₁ := h (p.val : PrimeIntegers p) (NeZero.ne _) (by rw [zero_add]; exact NeZero.ne _)
    simp at h₀ h₁
    exact ⟨by linarith, fun _ => rfl⟩
  · have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    let u (n : ℕ) : PrimeIntegers p := (p.val : PrimeIntegers p) ^ n
    have hu (n : ℕ) : u n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    have hv (n : ℕ) : (u n).valuation = n := by simp [u]
    have hlt (n : ℕ) (hn : d.valuation < n) : ‖u n‖ < ‖d‖ := by
      rw [PadicInt.norm_eq_zpow_neg_valuation (hu n), PadicInt.norm_eq_zpow_neg_valuation hd, hv]
      apply zpow_lt_zpow_right₀ hp
      exact neg_lt_neg (by exact_mod_cast hn)
    -- Use successive valuation shells about zero and about the translated zero.
    have hx (n : ℕ) (hn : d.valuation < n) :
        A * (n : ℝ) - C * (d.valuation : ℝ) = K := by
      have hne : d + u n ≠ 0 := by
        rw [← norm_ne_zero_iff, add_comm, PadicInt.norm_add_eq_max_of_ne (hlt n hn).ne,
          max_eq_right (hlt n hn).le]
        exact norm_ne_zero_iff.mpr hd
      simpa only [hv, add_comm d, valuation_add_of_norm_lt p hd (hlt n hn)] using h _ (hu n) hne
    have hy (n : ℕ) (hn : d.valuation < n) :
        A * ((-d).valuation : ℝ) - C * (n : ℝ) = K := by
      have hsmall : ‖u n‖ < ‖-d‖ := by simpa using hlt n hn
      have hne : u n + -d ≠ 0 := by
        rw [← norm_ne_zero_iff, PadicInt.norm_add_eq_max_of_ne hsmall.ne,
          max_eq_right hsmall.le, norm_neg]
        exact norm_ne_zero_iff.mpr hd
      have he : d + (u n + -d) = u n := by abel
      simpa only [he, hv, valuation_add_of_norm_lt p (neg_ne_zero.mpr hd) hsmall]
        using h _ hne (by rw [he]; exact hu n)
    let n := d.valuation + 1
    have hx₁ := hx n (by dsimp [n]; omega)
    have hx₂ := hx (n + 1) (by dsimp [n]; omega)
    have hy₁ := hy n (by dsimp [n]; omega)
    have hy₂ := hy (n + 1) (by dsimp [n]; omega)
    push_cast at hx₂ hy₂
    exact ⟨by linarith, fun hA => (hA (by linarith)).elim⟩

private theorem local_constant_of_dense (p : Nat.Primes) (d : PrimeIntegers p)
    (A C K : ℝ) (f : ℤ → PrimeIntegers p) (hf : DenseRange f)
    (h : ∀ k : ℤ, A * ((f k).valuation : ℝ) -
      C * ((d + f k).valuation : ℝ) = K) :
    ∀ y : PrimeIntegers p, y ≠ 0 → d + y ≠ 0 →
      A * (y.valuation : ℝ) - C * ((d + y).valuation : ℝ) = K := by
  intro y hy hdy
  let V : Set (PrimeIntegers p) := {x | ‖x - y‖ < ‖y‖ ∧ ‖x - y‖ < ‖d + y‖}
  have hV : IsOpen V :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hyV : y ∈ V := by simp [V, hy, hdy]
  obtain ⟨_, hk, ⟨k, rfl⟩⟩ := hf.inter_open_nonempty V hV ⟨y, hyV⟩
  have hk₁ : ‖f k - y‖ < ‖y‖ := hk.1
  have hk₂ : ‖(d + f k) - (d + y)‖ < ‖d + y‖ := by
    rw [add_sub_add_left_eq_sub]
    exact hk.2
  have hv₁ := valuation_add_of_norm_lt p hy hk₁
  have hv₂ := valuation_add_of_norm_lt p hdy hk₂
  rw [sub_add_cancel] at hv₁ hv₂
  simpa only [hv₁, hv₂] using h k

private theorem radialPositive {B : Set Nat.Primes} (a : RadialLogWeights B)
    (ℓ : ℝ) (z : ProfiniteInt) :
    0 < Real.exp ℓ * radialRadius B a z ↔ z ∈ radialLiveSet B := by
  rw [mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact ComplexShiftLimits.radialRadiusPosIff B a z

private theorem log_eq_on_live {B : Set Nat.Primes} {a b : RadialLogWeights B}
    {ℓ m : ℝ} {z w : ProfiniteInt}
    (h : Real.exp ℓ * radialRadius B a z = Real.exp m * radialRadius B b w)
    (hz : z ∈ radialLiveSet B) :
    ℓ + logRadius a z = m + logRadius b w := by
  have hw := (radialPositive b m w).mp (h ▸ (radialPositive a ℓ z).mpr hz)
  have h₁ := (live_iff_mask_one B z).mp hz
  have h₂ := (live_iff_mask_one B w).mp hw
  apply Real.exp_injective
  rw [Real.exp_add, Real.exp_add]
  simpa only [RadialSpec.radialRadius, h₁, h₂, one_mul, RadialSpec.unmaskedRadius, logRadius] using h

private theorem compareAtFixedDisplacement {B : Set Nat.Primes} {a b : RadialLogWeights B}
    {ℓ m : ℝ} (ha : AdmissibleRadial B a) (hb : AdmissibleRadial B b)
    (hB : 0 < residueHaar (radialLiveSet B)) (d : ProfiniteInt)
    (he : ∀ᵐ z ∂residueHaar,
      Real.exp ℓ * radialRadius B a z = Real.exp m * radialRadius B b (d + z)) :
    a = b ∧ ℓ = m ∧ ∀ p : {p : Nat.Primes // p ∉ B}, a p ≠ 0 → d p.val = 0 := by
  classical
  -- Translating a single good coordinate preserves both Haar measure and liveness.
  -- Use a countable dense orbit so both limits hold simultaneously at its points.
  have hlocal (p : {p : Nat.Primes // p ∉ B}) :
      a p = b p ∧ (a p ≠ 0 → d p.val = 0) := by
    let t (k : ℤ) : ProfiniteInt := Function.update 0 p.val (diagonal k p.val)
    have ht (k : ℤ) (q : B) : residue q.val.val (t k) = 0 := by
      have hqp : q.val ≠ p.val := fun h => p.property (h ▸ q.property)
      rw [prime_residue_eq_of_coordinate_eq q.val (b := 0) (by simp [t, hqp]), map_zero]
    obtain ⟨ns, hns, hlim₁⟩ := logCutoff_subsequence ha
    obtain ⟨ms, hms, hlim₂⟩ := logCutoff_subsequence hb
    have hAll : ∀ᵐ z ∂residueHaar, ∀ k : ℤ,
        (Real.exp ℓ * radialRadius B a (t k + z) = Real.exp m * radialRadius B b (d + (t k + z))) ∧
        Tendsto (fun i => logCutoff a (ns i) (t k + z)) atTop (𝓝 (logRadius a (t k + z))) ∧
        Tendsto (fun i => logCutoff b (ms i) (d + (t k + z))) atTop
          (𝓝 (logRadius b (d + (t k + z)))) := by
      apply ae_all_iff.2
      intro k
      have hh := he.and (hlim₁.and
        ((ResidueHaar.translationInvariant d).quasiMeasurePreserving.ae hlim₂))
      exact (ResidueHaar.translationInvariant (t k)).quasiMeasurePreserving.ae hh
    obtain ⟨z, hzLive, hz⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hB.ne' (ae_restrict_of_ae hAll)
    let f (k : ℤ) : PrimeIntegers p.val := (t k + z) p.val
    have hf : DenseRange f := by
      let g (w : ProfiniteInt) : PrimeIntegers p.val := w p.val + z p.val
      have hg : Function.Surjective g := by
        intro y
        exact ⟨Function.update 0 p.val (y - z p.val), by simp [g]⟩
      simpa [g, f, t, Function.comp_def] using
        hg.denseRange.comp ResidueHaar.integerDense.2 ((continuous_apply _).add continuous_const)
    let K := a p * ((f 0).valuation : ℝ) - b p * ((d p.val + f 0).valuation : ℝ)
    apply compareLocal p.val (d p.val) (a p) (b p) K
    apply local_constant_of_dense p.val (d p.val) (a p) (b p) K f hf
    intro k
    have hlog (j : ℤ) := log_eq_on_live (hz j).1
      ((live_translate_iff B (t j) z (ht j)).mpr hzLive)
    have hdiff₁ := logRadius_sub_single p.val p.property
      (z := t k + z) (w := t 0 + z) (fun q hq => by simp [t, hq])
      hns (hz k).2.1 (hz 0).2.1
    have hdiff₂ := logRadius_sub_single p.val p.property
      (z := d + (t k + z)) (w := d + (t 0 + z)) (fun q hq => by simp [t, hq])
      hms (hz k).2.2 (hz 0).2.2
    change _ = a p * (((f k).valuation : ℝ) - (f 0).valuation) at hdiff₁
    change _ = b p * (((d p.val + f k).valuation : ℝ) - (d p.val + f 0).valuation) at hdiff₂
    dsimp [K]
    linarith [hlog k, hlog 0]
  have hab : a = b := funext fun p => (hlocal p).1
  have hd (p : {p : Nat.Primes // p ∉ B}) : a p ≠ 0 → d p.val = 0 := (hlocal p).2
  subst b
  have hc : ∀ᵐ z ∂residueHaar, _ := (logRadius_translate_eq ha d hd).and he
  obtain ⟨z, hz, hlog, hzEq⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hB.ne' (ae_restrict_of_ae hc)
  have := log_eq_on_live hzEq hz
  exact ⟨rfl, by linarith, hd⟩

private theorem live_positive {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) : 0 < residueHaar (radialLiveSet B) := by
  have ⟨hreal, hpos⟩ := RadialSeries.liveDensity B ha.1
  by_contra! h
  simp [Measure.real, nonpos_iff_eq_zero.mp h] at hreal
  linarith

private theorem mask_eq_of_radius_eq {B C : Set Nat.Primes} {a : RadialLogWeights B}
    {b : RadialLogWeights C} {ℓ m : ℝ} {z w : ProfiniteInt}
    (h : Real.exp ℓ * radialRadius B a z = Real.exp m * radialRadius C b w) :
    radialMask B z = radialMask C w := by
  have he : z ∈ radialLiveSet B ↔ w ∈ radialLiveSet C := by
    rw [← radialPositive a ℓ z, ← radialPositive b m w, h]
  by_cases hz : z ∈ radialLiveSet B
  · simp [RadialSpec.radialMask, hz, he.mp hz]
  · simp [RadialSpec.radialMask, hz, mt he.mpr hz]

theorem compareRadii : compareRadiiStatement := by
  intro Ω _ μ hμ T Z₁ Z₂ B₁ B₂ a₁ a₂ ℓ₁ ℓ₂ ha₁ ha₂ hT hZ₁ hZ₂ hstep₁ hstep₂ he
  have he₀ : ∀ᵐ x ∂μ,
      Real.exp ℓ₁ * radialRadius B₁ a₁ (Z₁ x) = Real.exp ℓ₂ * radialRadius B₂ a₂ (Z₂ x) := by
    filter_upwards [he] with x hx
    have hz (z : ProfiniteInt) : translate 0 z = z := by
      change z + (0 : ℤ) = z
      rw [Int.cast_zero, add_zero]
    simpa only [RadialSpec.radialRadiusPath, hz] using hx 0
  obtain ⟨hB, hbad⟩ := HaarDisplacement.maskAtOrigin μ T Z₁ Z₂ B₁ B₂ hT hZ₁ hZ₂
    hstep₁ hstep₂ (live_positive ha₁) (live_positive ha₂)
    (he₀.mono fun _ hx => mask_eq_of_radius_eq hx)
  subst B₂
  let D := fun x => Z₂ x - Z₁ x
  have hD : AEMeasurable D μ := hZ₂.sub hZ₁
  have hH := HaarDisplacement.conditionalHaar μ T Z₁ D hT hZ₁ hD hstep₁
    (HaarDisplacement.displacementInvariant μ T Z₁ Z₂ hstep₁ hstep₂)
  unfold Disintegrates at hH
  let good (y : ProfiniteInt × ProfiniteInt) :=
    Real.exp ℓ₁ * radialRadius B₁ a₁ y.2 = Real.exp ℓ₂ * radialRadius B₁ a₂ (y.1 + y.2)
  have hg : MeasurableSet {y | good y} :=
    measurableSet_eq_fun
      (measurable_const.mul ((ComplexShiftLimits.measurableRadialRadius _ _).comp measurable_snd))
      (measurable_const.mul
        ((ComplexShiftLimits.measurableRadialRadius _ _).comp (measurable_fst.add measurable_snd)))
  have hjoin : ∀ᵐ y ∂((μ.map D) ⊗ₘ Kernel.const ProfiniteInt residueHaar), good y := by
    rw [hH]
    apply (ae_map_iff (hD.prodMk hZ₁) hg).2
    filter_upwards [he₀] with x hx
    simpa only [good, D, sub_add_cancel] using hx
  have hlocal : ∀ᵐ d ∂μ.map D,
      a₁ = a₂ ∧ ℓ₁ = ℓ₂ ∧
        ∀ p : {p : Nat.Primes // p ∉ B₁}, a₁ p ≠ 0 → d p.val = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hjoin] with d hd
    exact compareAtFixedDisplacement ha₁ ha₂ (live_positive ha₁) d hd
  have hresult := ae_of_ae_map hD hlocal
  obtain ⟨_, hab, hℓ, _⟩ := hresult.exists
  refine ⟨rfl, hab, hℓ, ?_⟩
  filter_upwards [hbad, hresult] with x hx hy using ⟨hx, hy.2.2⟩

theorem haarLawOfEqualRadialData : haarLawOfEqualRadialDataStatement := by
  intro B₁ B₂ a₁ a₂ ℓ₁ ℓ₂ hB ha hℓ
  subst B₂
  subst a₂
  subst ℓ₂
  rfl

end
end ComplexShiftLimits.RadialComparison
