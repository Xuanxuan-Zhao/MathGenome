import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSingle
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCoupling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessageBound
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRiskCopies
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology ProbabilityTheory

namespace OrdinaryV89.CodingSingle

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRecenterSpec
  CodingRiskCopiesSpec CodingSingleSpec
open CodingCoupling.Specs (errorBound)

noncomputable section

set_option linter.style.haveILetI false

private theorem logHeight_tendsto : Tendsto logHeight atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem pool_mem_bounds {H : ℕ} {C : ℝ} {p : Nat.Primes} (hp : p ∈ pool H C) :
    logHeight H ^ C < (p.val : ℝ) ∧ (p.val : ℝ) ≤ logHeight H ^ (2 * C) := by
  obtain ⟨i, hi, hip⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hl, hu⟩ := (CodingDraws.memBins H C i).mp hi
  obtain ⟨hpl, hpu⟩ := (CodingDraws.memBinPrimes i p).mp hip
  exact ⟨hl.trans_lt (by exact_mod_cast hpl), (by exact_mod_cast hpu : (p.val : ℝ) ≤
    (2 : ℝ) ^ (i + 1)).trans hu⟩

private theorem eventual_prime_bounds (C F : ℝ) (hC : 0 < C) (n : ℕ) :
    ∀ᶠ H : ℕ in atTop, 0 < H ∧ F ≤ H ∧
      (∀ p ∈ pool H C, F < (p.val : ℝ) ∧ n ≤ p.val ∧ (p.val : ℝ) ≤ H) ∧
      ∀ p ∈ auxiliaryPrimes H, (p.val : ℝ) ≤ H := by
  have hpow := (tendsto_rpow_atTop hC).comp logHeight_tendsto
  have hsmall := (tendsto_exp_div_rpow_atTop (2 * C)).comp logHeight_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop F,
    hpow.eventually_gt_atTop (max F (n : ℝ)),
    logHeight_tendsto.eventually_gt_atTop 1,
    hsmall.eventually_gt_atTop 1] with H hH hF hlo hL hhi
  have hLpos : 0 < logHeight H := by linarith
  have hexp : Real.exp (logHeight H) = (H : ℝ) :=
    Real.exp_log (by exact_mod_cast hH)
  have hupper : logHeight H ^ (2 * C) ≤ (H : ℝ) := by
    have hh := (lt_div_iff₀ (Real.rpow_pos_of_pos hLpos (2 * C))).mp hhi
    simpa only [one_mul, hexp] using hh.le
  refine ⟨hH, hF, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨hl, hu⟩ := pool_mem_bounds hp
    change max F (n : ℝ) < logHeight H ^ C at hlo
    have hn : (n : ℝ) ≤ p.val := ((le_max_right F (n : ℝ)).trans (hlo.trans hl).le)
    exact ⟨(le_max_left F (n : ℝ)).trans_lt (hlo.trans hl), by exact_mod_cast hn,
      hu.trans hupper⟩
  · have hl := ((CodingDraws.memAuxiliaryPrimes H p).mp hp).2
    have hle : logHeight H ^ (1 / 3 : ℝ) ≤ logHeight H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL.le (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    exact (Real.log_le_log_iff (by exact_mod_cast p.property.pos)
      (by exact_mod_cast hH)).mp (hl.trans hle)

private theorem multiplier_prime_bound {H : ℕ} {C : ℝ} {b d : ℕ+}
    (hb : AdmissibleMultiplier H C b.val) (hd : d.val ∈ auxiliaryFactors H)
    (hp : ∀ p ∈ pool H C, (p.val : ℝ) ≤ H)
    (hq : ∀ p ∈ auxiliaryPrimes H, (p.val : ℝ) ≤ H)
    (p : Nat.Primes) (h : p.val ∣ (b * d).val) : (p.val : ℝ) ≤ H := by
  change p.val ∣ b.val * d.val at h
  rcases p.property.dvd_mul.mp h with h | h
  · obtain ⟨j, -, f, hf⟩ := hb
    rw [← hf] at h
    obtain ⟨i, -, hi⟩ := (p.property.prime.dvd_finsetProd_iff _).mp h
    have he : p = (f i).val := Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.property (f i).val.property).mp hi)
    rw [he]
    exact hp (f i).val (f i).property
  · obtain ⟨T, hT, hprod⟩ := Finset.mem_image.mp hd
    rw [← hprod] at h
    obtain ⟨q, hqT, hdiv⟩ := (p.property.prime.dvd_finsetProd_iff _).mp h
    have he : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hdiv)
    rw [he]
    exact hq q ((Finset.mem_powersetCard.mp hT).1 hqT)

private theorem optimized_bound {η M K N : ℝ} (hη : 0 < η) (hM : 0 < M)
    (hN : 0 < N) (hrate : M * (K + 1) / N ≤ η) :
    ∃ t : ℝ, 0 < t ∧
      (Real.log 2 + 2 * K + 2 * t ^ 2 * (N * M)) / t / N ≤ 4 * Real.sqrt η := by
  let t := Real.sqrt η / M
  have hlog : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  refine ⟨t, div_pos hs hM, ?_⟩
  have hr := (div_le_iff₀ hN).mp hrate
  rw [div_div]
  apply (div_le_iff₀ (mul_pos (div_pos hs hM) hN)).2
  dsimp [t]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg M),
    mul_le_mul_of_nonneg_right hr hM.le]

private theorem entropy_pullback {X Y A : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] {ν : Measure X} {μ : Measure Y} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {p : X → Y} (hp : MeasurePreserving p ν μ)
    {G : MeasurableSpace Y} (hG : G ≤ mY) {B : Y → A} (hB : Measurable[mY] B) :
    @ApEntropyDefsSpec.conditionalEntropyReal A X mX ν (G.comap p) (B ∘ p) =
      @ApEntropyDefsSpec.conditionalEntropyReal A Y mY μ G B := by
  letI : MeasurableSpace Y := mY
  classical
  have hm : mY.comap p ≤ mX :=
    @Measurable.comap_le X Y mX mY p hp.measurable
  have hpre : G.comap p ≤ mX := (MeasurableSpace.comap_mono (g := p) hG).trans hm
  have hcond (a : A) :
      (fun x => @ApEntropyDefsSpec.conditionalLaw A Y mY μ G B (p x) a) =ᵐ[ν]
        fun x => @ApEntropyDefsSpec.conditionalLaw A X mX ν (G.comap p) (B ∘ p) x a := by
    let f : Y → ℝ≥0∞ := (B ⁻¹' {a}).indicator (fun _ => 1)
    have hf : Measurable[mY] f := measurable_const.indicator (hB (measurableSet_singleton a))
    let g : Y → ℝ≥0∞ := @condLExp Y mY G μ f
    have hgG : Measurable[G] g := @measurable_condLExp Y mY G μ f
    have he : (fun x => g (p x)) =ᵐ[ν] ν⁻[f ∘ p|G.comap p] := by
      apply ae_eq_condLExp hpre
      · exact hgG.comp (comap_measurable p)
      rintro _ ⟨E, hE, rfl⟩
      have hEm : MeasurableSet[mY] E := hG _ hE
      have hg : Measurable[mY] g := hgG.mono hG le_rfl
      calc
        _ = ∫⁻ y in E, g y ∂μ := hp.setLIntegral_comp_preimage hEm hg
        _ = ∫⁻ y in E, f y ∂μ := setLIntegral_condLExp hG μ f hE
        _ = _ := (hp.setLIntegral_comp_preimage hEm hf).symm
    filter_upwards [he] with x hx
    exact congrArg ENNReal.toReal hx
  have he : (fun x => @ApEntropyDefsSpec.conditionalLaw A Y mY μ G B (p x)) =ᵐ[ν]
      @ApEntropyDefsSpec.conditionalLaw A X mX ν (G.comap p) (B ∘ p) := by
    filter_upwards [ae_all_iff.2 hcond] with x hx
    exact funext hx
  unfold ApEntropyDefsSpec.conditionalEntropyReal ApEntropyDefsSpec.conditionalEntropy
  congr 1
  trans ∫⁻ x, ApEntropyDefsSpec.entropy
    (@ApEntropyDefsSpec.conditionalLaw A Y mY μ G B (p x)) ∂ν
  · apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [← hx]
  refine hp.lintegral_comp (f := fun y => ApEntropyDefsSpec.entropy
    (@ApEntropyDefsSpec.conditionalLaw A Y mY μ G B y)) ?_
  unfold ApEntropyDefsSpec.entropy
  exact Measurable.tsum fun a =>
    (ENNReal.measurable_ofReal.comp (Real.continuous_negMulLog.measurable.comp
      (((@measurable_condLExp Y mY G μ _).mono hG le_rfl).ennreal_toReal)))

private theorem bounded_message_version {X A : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace A] {ν : Measure X} {G : MeasurableSpace X} {B : X → A} {g : X → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M)
    (hv : ∃ v, Measurable[G ⊔ MeasurableSpace.comap B inferInstance] v ∧ g =ᵐ[ν] v) :
    ∃ f : A → X → ℝ, (∀ a, Measurable[G] (f a)) ∧
      (∀ a x, |f a x| ≤ M) ∧ (g =ᵐ[ν] fun x => f (B x) x) := by
  obtain ⟨v, hv, hev⟩ := hv
  have hv' : Measurable[(G.prod (inferInstance : MeasurableSpace A)).comap
      (fun x => (x, B x))] v := by
    rw [MeasurableSpace.comap_prodMk]
    change Measurable[G.comap id ⊔ MeasurableSpace.comap B inferInstance] v
    rwa [MeasurableSpace.comap_id]
  obtain ⟨f, hf, hfv⟩ := hv'.exists_eq_measurable_comp
  let clip (r : ℝ) := max (-M) (min M r)
  have hc : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  refine ⟨fun a x => clip (f (x, a)), fun a =>
    hc.comp (hf.comp (measurable_id.prodMk measurable_const)), ?_, ?_⟩
  · intro a x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hev] with x hx
    rw [← show v x = f (x, B x) from congrFun hfv x, ← hx]
    have hb := abs_le.mp (hg x)
    simp [clip, min_eq_right hb.2, max_eq_right hb.1]

private theorem pool_inverse_square_tendsto (C : ℝ) (hC : 0 < C) :
    Tendsto (fun H : ℕ => ∑ p ∈ pool H C, ((p.val : ℝ)⁻¹)^2) atTop (𝓝 0) := by
  classical
  let f : ℕ → ℝ := fun j => ((j : ℝ)⁻¹)^2
  have hf : Summable f := by
    simpa only [f, inv_pow] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  apply tendsto_order.mpr
  refine ⟨fun x hx => Eventually.of_forall fun H => hx.trans_le (Finset.sum_nonneg fun _ _ =>
    sq_nonneg _), fun ε hε => ?_⟩
  have hl := hf.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually
    (Ioi_mem_nhds (sub_lt_self (∑' j, f j) hε)))
  filter_upwards [((tendsto_rpow_atTop hC).comp logHeight_tendsto).eventually_ge_atTop
    (N : ℝ)] with H hH
  let A := (pool H C).map e
  have hd : Disjoint (Finset.range N) A := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hj'
    have h := hH.trans (pool_mem_bounds hp).1.le
    exact (not_lt_of_ge (show N ≤ p.val by exact_mod_cast h)) (Finset.mem_range.mp hj)
  have hsum : ∑ j ∈ Finset.range N, f j + ∑ j ∈ A, f j ≤ ∑' j, f j := by
    rw [← Finset.sum_union hd]
    exact hf.sum_le_tsum _ (fun j _ => sq_nonneg _)
  rw [show (∑ p ∈ pool H C, ((p.val : ℝ)⁻¹)^2) = ∑ j ∈ A, f j by
    rw [Finset.sum_map]; rfl]
  have hn : (∑' j, f j) - ε < ∑ j ∈ Finset.range N, f j := hN N le_rfl
  linarith

open private extendCoords measurable_extendCoords from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds

private theorem translated_weight_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : PrefixModel Ω} {O : Observable P} {η : ℝ} (seed : WindowSeed O η) (i : ℕ) :
    Measurable[P.toPrefixData.lowPrimeInformation seed.F₀]
      (fun x => seed.rho (P.z x + (i : ProfiniteInt))) := by
  let r (x : Ω) (p : seed.primes) : PrimeIntegers p.val :=
    P.z x p.val + (i : PrimeIntegers p.val)
  have hr : Measurable[P.toPrefixData.lowPrimeInformation seed.F₀] r := by
    refine @Measurable.of_eval _ _ _ (P.toPrefixData.lowPrimeInformation seed.F₀) _ r ?_
    intro p
    let q : {p : Nat.Primes // (p.val : ℝ) ≤ seed.F₀} :=
      ⟨p.val, seed.primes_le p.val p.property⟩
    have hq : Measurable[P.toPrefixData.lowPrimeInformation seed.F₀]
        (fun x => P.z x q.val) := (comap_measurable (fun x => P.z x q.val)).mono
        (le_sup_of_le_right (le_iSup
          (fun q : {p : Nat.Primes // (p.val : ℝ) ≤ seed.F₀} =>
            MeasurableSpace.comap (fun x => P.z x q.val) inferInstance) q)) le_rfl
    exact hq.add (measurable_const (a := (i : PrimeIntegers p.val)))
  have hWeight := (CodingWeight.measurable_weight seed.π₀ seed.wIn).comp
    ((measurable_extendCoords seed.primes).comp hr)
  convert hWeight using 1
  funext x
  let z := P.z x + (i : ProfiniteInt)
  let z' := extendCoords seed.primes (r x)
  have he (p : Nat.Primes) (hp : p ∈ seed.primes) : z p = z' p := by
    simp [z, z', r, extendCoords, hp]
  change seed.rho z = seed.rho z'
  unfold WindowSeed.rho CodingWeightSpec.weight
  apply Finset.sum_congr rfl
  intro a ha
  have hd {t : ProfiniteInt} : ProfiniteInt.Divides a.val t ↔
      ∀ p : Nat.Primes, ((a : ℕ) : PrimeIntegers p) ∣ t p := by
    rw [CodingWeight.divides_iff a t]
    constructor
    · rintro ⟨u, hu⟩ p
      exact ⟨u p, (congrFun hu p).symm⟩
    · intro h
      choose u hu using h
      exact ⟨u, funext fun p => (hu p).symm⟩
  have hh : ProfiniteInt.Divides a.val z ↔ ProfiniteInt.Divides a.val z' := by
    rw [hd, hd]
    have hu (p : Nat.Primes) (hp : p ∉ seed.primes) :
        IsUnit ((a : ℕ) : PrimeIntegers p) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        (p.property.coprime_iff_not_dvd.mpr (fun h => hp (seed.divisor_primes a ha p h))))
    constructor <;> intro h p
    · by_cases hp : p ∈ seed.primes
      · exact he p hp ▸ h p
      · exact (hu p hp).dvd
    · by_cases hp : p ∈ seed.primes
      · exact (he p hp).symm ▸ h p
      · exact (hu p hp).dvd
  by_cases h : ProfiniteInt.Divides a.val z
  · rw [ite_eq_left h, ite_eq_left (hh.mp h)]
    congr 1
    apply seed.wIn.dependsOn
    intro p hp
    unfold CodingWeightSpec.valuation
    congr 1
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr a.ne_zero : ((a : ℕ) : PrimeIntegers p) ≠ 0)
    calc
      _ = z p := congrFun (CodingWeight.mul_quotient a z h) p
      _ = z' p := he p hp
      _ = _ := (congrFun (CodingWeight.mul_quotient a z' (hh.mp h)) p).symm
  · rw [ite_eq_right h, ite_eq_right (fun hz => h (hh.mpr hz))]

private theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hb x)

private theorem coupled_integral_bound {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ T R g : ι → X → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hρ : ∀ i, Measurable (ρ i)) (hT : ∀ i, Measurable (T i))
    (hR : ∀ i, Measurable (R i)) (hg : ∀ i, Measurable (g i))
    (hρb : ∀ i x, |ρ i x| ≤ M) (hTb : ∀ i x, |T i x| ≤ 1)
    (hRb : ∀ i x, |R i x| ≤ 1) (hgb : ∀ i x, |g i x| ≤ 2)
    (hTRb : ∀ i x, |T i x - R i x| ≤ 1)
    (E : Set X) (hE : MeasurableSet E)
    (heq : ∀ x ∉ E, ∀ i, T i x = R i x) (hι : 0 < Fintype.card ι) :
    |(∑ i, ∫ x, ρ i x * T i x * g i x ∂μ) / (Fintype.card ι : ℝ) -
      (∫ x, ∑ i, ρ i x * R i x * g i x ∂μ) / (Fintype.card ι : ℝ)| ≤
        2 * M * (μ E).toReal := by
  classical
  let t i x := ρ i x * T i x * g i x
  let r i x := ρ i x * R i x * g i x
  have ht (i : ι) : Integrable (t i) μ := bounded_integrable
    (((hρ i).mul (hT i)).mul (hg i)) (fun x => by
      simp only [t, abs_mul]
      calc
        _ ≤ (M * 1) * 2 := by gcongr <;> solve_by_elim
        _ = 2 * M := by ring)
  have hr (i : ι) : Integrable (r i) μ := bounded_integrable
    (((hρ i).mul (hR i)).mul (hg i)) (fun x => by
      simp only [r, abs_mul]
      calc
        _ ≤ (M * 1) * 2 := by gcongr <;> solve_by_elim
        _ = 2 * M := by ring)
  have hdiff (i : ι) (x : X) : |t i x - r i x| ≤
      E.indicator (fun _ : X => 2 * M) x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, show t i x - r i x =
        ρ i x * (T i x - R i x) * g i x by dsimp [t, r]; ring]
      simp only [abs_mul]
      calc
        _ ≤ (M * 1) * 2 := by gcongr <;> solve_by_elim
        _ = 2 * M := by ring
    · simp [t, r, indicator_of_notMem hx, heq x hx i]
  have hbnd (i : ι) : |∫ x, t i x - r i x ∂μ| ≤ 2 * M * (μ E).toReal := by
    calc
      _ ≤ ∫ x, |t i x - r i x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, E.indicator (fun _ : X => 2 * M) x ∂μ :=
        integral_mono (ht i |>.sub (hr i) |>.abs) ((integrable_const _).indicator hE) (hdiff i)
      _ = _ := by rw [integral_indicator hE, setIntegral_const]; simp [smul_eq_mul, mul_comm, Measure.real]
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  change |(∑ i, ∫ x, t i x ∂μ) / _ - (∫ x, ∑ i, r i x ∂μ) / _| ≤ _
  rw [integral_finsetSum _ (fun i _ => hr i), ← sub_div, abs_div,
    abs_of_pos hpos, ← Finset.sum_sub_distrib]
  simp_rw [← integral_sub (ht _) (hr _)]
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ ∑ i, |∫ x, t i x - r i x ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, 2 * M * (μ E).toReal := Finset.sum_le_sum fun i _ => hbnd i
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

open ApDisintegration.Specs (Disintegrates UniformDomain uniform)
open LocalUniformity.Compatible (haar valuation)
open CodingCoupling.Specs (valuationLaw rowValuations)

private theorem disintegrates_const_iff {X A K : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace K] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X → A) (Z : X → K) (law : Measure K) [IsProbabilityMeasure law]
    (hp : Measurable p) (hZ : Measurable Z) :
    Disintegrates μ p Z (Kernel.const A law) ↔
      ∀ E : Set A, MeasurableSet E → ∀ D : Set K, MeasurableSet D →
        μ (p ⁻¹' E ∩ Z ⁻¹' D) = μ (p ⁻¹' E) * law D := by
  rw [Disintegrates, Measure.compProd_const]
  letI : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hpair : Measurable (fun x => (p x, Z x)) := hp.prodMk hZ
  have hrect (E : Set A) (D : Set K) (hE : MeasurableSet E) (hD : MeasurableSet D) :
      (μ.map p).prod law (E ×ˢ D) = μ (p ⁻¹' E) * law D ∧
      μ.map (fun x => (p x, Z x)) (E ×ˢ D) =
        μ (p ⁻¹' E ∩ Z ⁻¹' D) := by
    rw [Measure.prod_prod, Measure.map_apply hp hE, Measure.map_apply hpair (hE.prod hD)]
    exact ⟨rfl, rfl⟩
  constructor
  · intro h E hE D hD
    obtain ⟨hl, hr⟩ := hrect E D hE hD
    rw [← hr, ← h, hl]
  · intro h
    apply Measure.ext_prod
    intro E D hE hD
    obtain ⟨hl, hr⟩ := hrect E D hE hD
    rw [hl, hr, h E hE D hD]

private theorem pool_coordinate_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : PrefixData Ω) (F : Finset Nat.Primes) (R : ℝ)
    (hR : ∀ p : F, R < (p.val.val : ℝ)) :
    @Disintegrates Ω Ω _ P.completedSpace (P.lowPrimeInformation R) _
      (CodingSeedSpec.completedPrefix P unitCutoff) id
      (fun x : Ω => fun p : F => P.z x p.val)
      (@Kernel.const Ω _ (P.lowPrimeInformation R) _ (Measure.pi fun p : F => haar p.val.val)) := by
  classical
  let G := P.lowPrimeInformation R
  letI : MeasurableSpace Ω := mΩ
  let μ := CodingSeedSpec.completedPrefix P unitCutoff
  let Z : Ω → ((p : F) → PrimeIntegers p.val) := fun x p => P.z x p.val
  let g : F → {p : Nat.Primes // R < (p.val : ℝ)} := fun p => ⟨p.val, hR p⟩
  have hg : Function.Injective g := fun p q h => Subtype.ext (congrArg (fun p : {p : Nat.Primes // R < (p.val : ℝ)} => p.val) h)
  have hcoord : ∀ p : Nat.Primes, IsProbabilityMeasure (haar p.val) :=
    fun p => ApPadic.haarProbability p.val
  letI (p : F) : IsProbabilityMeasure (haar p.val.val) := hcoord p.val
  letI (p : {p : Nat.Primes // R < (p.val : ℝ)}) :
      IsProbabilityMeasure (haar p.val.val) := hcoord p.val
  have hId : Measurable[P.completedSpace, G] (id : Ω → Ω) :=
    measurable_id'' (CodingModel.information_le_completed P R)
  have hZ : Measurable[mΩ] Z := Measurable.of_eval fun p =>
    (measurable_pi_apply p.val).comp P.measurable_z
  have hc : mΩ ≤ P.completedSpace := fun _ h => h.nullMeasurableSet
  letI : @IsProbabilityMeasure Ω P.completedSpace μ :=
    CodingSeed.completedPrefix_probability P unitCutoff
  apply (@disintegrates_const_iff Ω Ω _ P.completedSpace G _ μ _ id Z _ _ hId
    (hZ.mono hc le_rfl)).2
  intro E hE D hD
  let L := fun z : (p : {p : Nat.Primes // R < (p.val : ℝ)}) → PrimeIntegers p.val =>
    fun p : F => z (g p)
  have hL : Measurable L := Measurable.of_eval fun p => measurable_pi_apply (g p)
  have hLaw := CodingInvariant.remainingCoordinates P unitCutoff R E hE
  have hmap := congrArg (Measure.map L) hLaw
  rw [Measure.map_smul ((P.M unitCutoff) E) hL.aemeasurable, ApResidueLawsSpec.retainedHaar, Measure.map_infinitePi_infinitePi_of_inj hg,
    Measure.infinitePi_eq_pi] at hmap
  have hX : Measurable[mΩ] (fun x : Ω => fun p : {p : Nat.Primes // R < (p.val : ℝ)} =>
      P.z x p.val) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.val).comp P.measurable_z
  have hmap' : ((P.M unitCutoff).restrict E).map Z =
      (P.M unitCutoff) E • Measure.pi (fun p : F => haar p.val.val) :=
    (Measure.map_map hL hX).symm.trans hmap
  have htest := congrArg (fun m : Measure ((p : F) → PrimeIntegers p.val) => m D) hmap' 
  change ((P.M unitCutoff).restrict E).map Z D =
      ((P.M unitCutoff) E • Measure.pi (fun p : F => haar p.val.val)) D at htest
  rw [Measure.map_apply hZ hD, Measure.restrict_apply (hZ hD), Measure.smul_apply,
    smul_eq_mul] at htest
  rw [Set.preimage_id, CodingSeed.completedPrefix_apply P unitCutoff,
    CodingSeed.completedPrefix_apply P unitCutoff]
  · simpa only [inter_comm] using htest
  · exact CodingModel.information_le_completed P R _ hE
  · exact (CodingModel.information_le_completed P R _ hE).inter (hc _ (hZ hD))

open private measurable_valuation rowValuations_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCoupling

private theorem valuationLaw_probability (p : Nat.Primes) :
    IsProbabilityMeasure (valuationLaw p) := by
  letI := ApPadic.haarProbability p.val
  exact (Measure.isProbabilityMeasure_map_iff (measurable_valuation p).aemeasurable).2
    inferInstance

private theorem valuation_table_transpose (F : Finset Nat.Primes) (n : ℕ) :
    (Measure.pi fun p : F => Measure.pi fun _ : Fin n => valuationLaw p.val).map
      (fun z i (p : F) => z p i) =
      Measure.pi fun _ : Fin n => Measure.pi fun p : F => valuationLaw p.val := by
  letI (p : F) : IsProbabilityMeasure (valuationLaw p.val) := valuationLaw_probability p.val
  let l (p : F) (_ : Fin n) := valuationLaw p.val
  let e : F × Fin n ≃ Fin n × F := Equiv.prodComm _ _
  let u := MeasurableEquiv.curry F (Fin n) (WithTop ℤ)
  let v := MeasurableEquiv.piCongrLeft (fun _ : Fin n × F => WithTop ℤ) e
  let w := MeasurableEquiv.curry (Fin n) F (WithTop ℤ)
  have heq : (fun z i (p : F) => z p i) = w ∘ v ∘ u.symm := rfl
  rw [heq, ← Measure.map_map w.measurable (v.measurable.comp u.symm.measurable),
    ← Measure.map_map v.measurable u.symm.measurable]
  simp_rw [← Measure.infinitePi_eq_pi]
  rw [show (Measure.infinitePi fun p : F => Measure.infinitePi fun i : Fin n => valuationLaw p.val) =
      (Measure.infinitePi fun p : F => Measure.infinitePi (l p)) by rfl,
    Measure.infinitePi_map_curry_symm l]
  change (((Measure.infinitePi fun p : F × Fin n => valuationLaw p.1.val).map v).map w) = _
  rw [show (Measure.infinitePi fun p : F × Fin n => valuationLaw p.1.val) =
    (Measure.infinitePi fun p : F × Fin n => valuationLaw (e p).2.val) by rfl]
  rw [Measure.infinitePi_map_piCongrLeft (fun p : Fin n × F => valuationLaw p.2.val) e]
  exact Measure.infinitePi_map_curry (fun (_ : Fin n) (p : F) => valuationLaw p.val)

private theorem valuation_test_mean (F : Finset Nat.Primes)
    (q : (F → WithTop ℤ) → Set.Icc (0 : ℝ) 1) :
    let Q : ProfiniteInt → ℝ := fun z => q (fun p : F => CodingWeightSpec.valuation p.val z)
    (∫ z, Q z ∂ProfiniteInt.haar) =
      ∫ x, (q x : ℝ) ∂Measure.pi (fun p : F => valuationLaw p.val) := by
  let L (z : ProfiniteInt) (p : F) := CodingWeightSpec.valuation p.val z
  have hm (p : F) : Measurable (fun z : ProfiniteInt => L z p) :=
    (measurable_valuation p.val).comp (measurable_pi_apply p.val)
  have hL : Measurable L := Measurable.of_eval hm
  have hq : Measurable (fun x => (q x : ℝ)) := measurable_of_countable _
  have hi : iIndepFun (fun p : F => fun z => L z p) ProfiniteInt.haar :=
    (ApResidueLaws.coordinateLaws.1.precomp (show Function.Injective (fun p : F => p.val)
      from Subtype.val_injective)).comp (fun p => valuation p.val.val)
        (fun p => measurable_valuation p.val)
  have hlaw : ProfiniteInt.haar.map L = Measure.pi (fun p : F => valuationLaw p.val) := by
    rw [hi.map_fun_eq_pi_map (fun p => (hm p).aemeasurable)]
    congr 1
    funext p
    change ProfiniteInt.haar.map (valuation p.val.val ∘ fun z => z p.val) = _
    rw [← Measure.map_map (measurable_valuation p.val) (measurable_pi_apply p.val),
      ApResidueLaws.coordinateLaws.2 p.val]
    rfl
  change ∫ z, (q (L z) : ℝ) ∂ProfiniteInt.haar = _
  rw [← hlaw, integral_map hL.aemeasurable hq.aestronglyMeasurable]

private theorem residual_product (F : Finset Nat.Primes) (n : ℕ)
    (q : (F → WithTop ℤ) → Set.Icc (0 : ℝ) 1) :
    let μ := Measure.pi fun p : F => Measure.pi fun _ : Fin n => valuationLaw p.val
    let μ₀ := Measure.pi fun p : F => valuationLaw p.val
    let Q₀ := ∫ x, (q x : ℝ) ∂μ₀
    let r (v : F → Fin n → WithTop ℤ) (i : Fin n) := (q (fun p => v p i) : ℝ) - Q₀
    iIndepFun (fun i (x : Fin n → ℝ) => x i) (μ.map r) ∧
      ∀ i, (∀ᵐ x ∂μ.map r, |x i| ≤ 1) ∧ (∫ x, x i ∂μ.map r) = 0 := by
  letI (p : F) : IsProbabilityMeasure (valuationLaw p.val) := valuationLaw_probability p.val
  let μ := Measure.pi fun p : F => Measure.pi fun _ : Fin n => valuationLaw p.val
  let μ₀ := Measure.pi fun p : F => valuationLaw p.val
  let Q₀ := ∫ x, (q x : ℝ) ∂μ₀
  let r₀ (v : F → WithTop ℤ) := (q v : ℝ) - Q₀
  have hq : Measurable (fun x => (q x : ℝ)) := measurable_of_countable _
  have hr₀ : Measurable r₀ := hq.sub measurable_const
  have hqint : Integrable (fun x => (q x : ℝ)) μ₀ := bounded_integrable hq
    (fun x => by rw [abs_of_nonneg (q x).property.1]; exact (q x).property.2)
  have hQ₀ : Q₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun x => (q x).property.1, ?_⟩
    simpa using integral_mono hqint (integrable_const 1) (fun x => (q x).property.2)
  have hrb (x) : |r₀ x| ≤ 1 := by
    have := (q x).property
    exact abs_le.mpr ⟨by dsimp [r₀]; linarith [this.1, hQ₀.2],
      by dsimp [r₀]; linarith [this.2, hQ₀.1]⟩
  let r (v : F → Fin n → WithTop ℤ) (i : Fin n) := r₀ (fun p => v p i)
  have hr : Measurable r := measurable_of_countable _
  have hmap : μ.map r = Measure.pi (fun _ : Fin n => μ₀.map r₀) := by
    let transpose (z : F → Fin n → WithTop ℤ) (i : Fin n) (p : F) := z p i
    have htr : Measurable transpose := measurable_of_countable _
    let col (z : Fin n → (F → WithTop ℤ)) (i : Fin n) := r₀ (z i)
    have hcol : Measurable col := Measurable.of_eval fun i => hr₀.comp (measurable_pi_apply i)
    change μ.map (col ∘ transpose) = _
    rw [← Measure.map_map hcol htr, valuation_table_transpose]
    exact (measurePreserving_pi _ _ (fun _ => ⟨hr₀, rfl⟩)).map_eq
  change iIndepFun _ (μ.map r) ∧ _
  rw [hmap]
  letI : IsProbabilityMeasure (μ₀.map r₀) :=
    (Measure.isProbabilityMeasure_map_iff hr₀.aemeasurable).2 inferInstance
  refine ⟨iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id), fun i => ⟨?_, ?_⟩⟩
  all_goals
    let hi := measurePreserving_eval (fun _ : Fin n => μ₀.map r₀) i
  · apply hi.quasiMeasurePreserving.ae (p := fun y : ℝ => |y| ≤ 1)
    exact (ae_map_iff hr₀.aemeasurable (measurableSet_le (continuous_abs.measurable : Measurable (abs : ℝ → ℝ)) measurable_const)).2
      (ae_of_all _ hrb)
  · change (∫ x, id (Function.eval i x) ∂Measure.pi (fun _ : Fin n => μ₀.map r₀)) = 0
    rw [← integral_map hi.measurable.aemeasurable (f := id) measurable_id.aestronglyMeasurable,
      hi.map_eq,
      integral_map hr₀.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x, (q x : ℝ) - Q₀ ∂μ₀) = 0
    rw [integral_sub hqint (integrable_const Q₀), integral_const]
    simp [Q₀]

private theorem errorBound_finite (n : ℕ) (p : Nat.Primes) :
    errorBound n p ≠ ∞ := by
  have hp : (p.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast p.property.ne_zero
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hp))

private theorem coupled_message_bound {X A : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    (ν : Measure X) [IsProbabilityMeasure ν] (B : X → A) (hB : Measurable B)
    (F : Finset Nat.Primes) (n : ℕ) (hn : 0 < n) (hp : ∀ p : F, n ≤ p.val.val)
    (z : X → ((p : F) → PrimeIntegers p.val)) (hz : Measurable z)
    (G : MeasurableSpace X) (hG : G ≤ mX)
    (hlaw : @Disintegrates X X _ mX G _ ν id
      z (@Kernel.const X _ G _ (Measure.pi fun p : F => haar p.val.val)))
    (q : (F → WithTop ℤ) → Set.Icc (0 : ℝ) 1)
    (ρ : Fin n → X → ℝ) (hρ : ∀ i, Measurable[G] (ρ i))
    (f : Fin n → A → X → ℝ) (hf : ∀ i a, Measurable[G] (f i a))
    (M K η : ℝ) (hM : 0 < M) (hη : 0 < η)
    (hρb : ∀ i x, 0 ≤ ρ i x ∧ ρ i x ≤ M) (hfb : ∀ i a x, |f i a x| ≤ 2)
    (hrate : M * (K + 1) / (n : ℝ) ≤ η)
    (hK : @ApEntropyDefsSpec.conditionalEntropyReal A X mX ν G B ≤ 2 * K)
    (hmoment : (∫ x, ∑ i, (ρ i x) ^ 2 ∂ν) ≤ (n : ℝ) * M) :
    let Q₀ := ∫ u, (q u : ℝ) ∂Measure.pi (fun p : F => valuationLaw p.val)
    |(∑ i : Fin n, ∫ x, ρ i x *
      ((q (fun p : F => rowValuations p.val (fun j => (j.val : ℤ)) (z x p) i) : ℝ) - Q₀) *
      f i (B x) x ∂ν) / (n : ℝ)| ≤
      4 * Real.sqrt η + 2 * M * (∑ p : F, errorBound n p.val).toReal := by
  classical
  letI : MeasurableSpace X := mX
  letI : IsProbabilityMeasure uniform := CodingCoupling.primeSampling.1
  let I := Fin n
  let U := F → UniformDomain
  let μU : Measure U := Measure.pi fun _ => uniform
  let W := X × U
  let P : Measure W := ν.prod μU
  let L := F → I → WithTop ℤ
  let N : Measure L := Measure.pi fun p : F => Measure.pi fun _ : I => valuationLaw p.val
  let N₀ := Measure.pi fun p : F => valuationLaw p.val
  let Q₀ := ∫ v, (q v : ℝ) ∂N₀
  let a : I → ℤ := fun i => i.val
  have ha (p : F) : CodingCoupling.Specs.DistinctResidues p.val a := by
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    convert CodingCoupling.affineDistinct p.val n 0 1 (hp p) (by simp) using 1
    funext i
    simp [a]
  have hj : Measurable[mX, G] (id : X → X) := measurable_id'' hG
  obtain ⟨Y, hY, _, hYlaw, hbad⟩ := @CodingCoupling.conditionalSampling
    X X mX G ν _ id F n z (fun _ => a) hj hz measurable_const hlaw
      (ae_of_all _ fun _ p => ha p)
  change @Disintegrates W X L _ G _ P Prod.fst Y (@Kernel.const X L G _ N) at hYlaw
  letI (p : F) : IsProbabilityMeasure (valuationLaw p.val) := valuationLaw_probability p.val
  let G' := G.comap (Prod.fst : W → X)
  letI : MeasurableSpace W := mX.prod (inferInstance : MeasurableSpace U)
  have hfst : MeasurePreserving (Prod.fst : W → X) P ν := measurePreserving_fst
  have hG' : G' ≤ (inferInstance : MeasurableSpace W) :=
    (MeasurableSpace.comap_mono (g := Prod.fst) hG).trans measurable_fst.comap_le
  let r (v : L) (i : I) := (q (fun p => v p i) : ℝ) - Q₀
  let T (i : I) (x : X) := (q (fun p => rowValuations p.val a (z x p) i) : ℝ) - Q₀
  let E : Set W := {w | ∃ p : F, Y w p ≠ rowValuations p.val a (z w.1 p)}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ p : F, {w | Y w p = rowValuations p.val a (z w.1 p)}ᶜ by
      ext w
      simp only [E, mem_iUnion, mem_compl_iff]
      rfl]
    exact MeasurableSet.iUnion fun p => (measurableSet_eq_fun
      ((measurable_pi_apply p).comp hY)
      ((rowValuations_measurable p.val a).comp ((measurable_pi_apply p).comp
        (hz.comp measurable_fst)))).compl
  have hErr : P E ≤ ∑ p : F, errorBound n p.val := by
    have := hbad univ MeasurableSet.univ
    simpa only [E, mem_univ, true_and, measure_univ, one_mul] using this
  let N' := N.map r
  have hr : Measurable r := measurable_of_countable _
  letI : IsProbabilityMeasure N' :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have hYr : @Disintegrates W W _ _ G' _ P id (r ∘ Y) (@Kernel.const W _ G' _ N') := by
    apply (@disintegrates_const_iff W W _ _ G' _ P _ id (r ∘ Y) N' _
      (measurable_id'' hG') (hr.comp hY)).2
    rintro _ ⟨D, hD, rfl⟩ S hS
    rw [Measure.map_apply hr hS, Set.preimage_id, Set.preimage_comp]
    exact (@disintegrates_const_iff W X _ _ G _ P _ Prod.fst Y N _
      (hj.comp measurable_fst) hY).1 hYlaw D hD _ (hr hS)
  let f' (i : I) (b : A) (w : W) := f i b w.1
  let ρ' (i : I) (w : W) := ρ i w.1
  have hρ' (i : I) : Measurable[G'] (ρ' i) := (hρ i).comp (comap_measurable Prod.fst)
  have hf' (i : I) (b : A) : Measurable[G'] (f' i b) := (hf i b).comp (comap_measurable Prod.fst)
  let C : W → A := B ∘ Prod.fst
  let g (i : I) (x : X) := f i (B x) x
  have hg (i : I) : Measurable (g i) := by
    let F' : A × X → ℝ := fun w => f i w.1 w.2
    have hh : Measurable F' := measurable_from_prod_countable_right fun b =>
      (hf i b).mono hG le_rfl
    exact hh.comp (hB.prodMk measurable_id)
  obtain ⟨t, ht, htbound⟩ := optimized_bound hη hM (by exact_mod_cast hn) hrate
  have hR := residual_product F n q
  let κ : @Kernel W _ G' _ := @Kernel.const W _ G' _ N'
  letI : IsMarkovKernel κ := Kernel.const.instIsMarkovKernel
  have hres := @CodingMessageBound.boundedResiduals W A I _ _ _ _ _
    P _ G' hG' C (hB.comp measurable_fst) (r ∘ Y) (hr.comp hY).aemeasurable κ _
    hYr (ae_of_all _ fun w => by simpa only [κ, Kernel.const_apply] using hR)
    ρ' f' hρ' hf' ⟨M, ae_of_all _ fun w i => hρb i w.1⟩
    (ae_of_all _ fun w i b => hfb i b w.1) t ht
  have hent := entropy_pullback hfst hG hB
  have hsm : (∫ w, ∑ i, (ρ' i w) ^ 2 ∂P) = ∫ x, ∑ i, (ρ i x) ^ 2 ∂ν := by
    rw [← integral_map hfst.measurable.aemeasurable
      (f := fun x => ∑ i, (ρ i x)^2) (Finset.measurable_sum _ fun i _ =>
        ((hρ i).mono hG le_rfl).pow_const 2).aestronglyMeasurable, hfst.map_eq]
  have hsecond :
      |(∫ w, ∑ i, ρ' i w * r (Y w) i * g i w.1 ∂P) / (n : ℝ)| ≤
        4 * Real.sqrt η := by
    rw [abs_div, abs_of_pos (show 0 < (n : ℝ) by exact_mod_cast hn)]
    calc
      _ ≤ (∫ w, |∑ i, ρ' i w * r (Y w) i * g i w.1| ∂P) / (n : ℝ) := by
        gcongr
        exact abs_integral_le_integral_abs
      _ ≤ _ := by
        apply le_trans ?_ htbound
        gcongr
        apply hres.trans
        rw [hent, hsm]
        gcongr
  have hqint : Integrable (fun x => (q x : ℝ)) N₀ := bounded_integrable
    (measurable_of_countable _) (fun x => by
      rw [abs_of_nonneg (q x).property.1]
      exact (q x).property.2)
  have hQ₀ : Q₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun x => (q x).property.1, ?_⟩
    simpa using integral_mono hqint (integrable_const 1) (fun x => (q x).property.2)
  have hsub (x y : Set.Icc (0 : ℝ) 1) : |(x : ℝ) - y| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [x.property.1, y.property.2],
      by linarith [x.property.2, y.property.1]⟩
  have hT (i : I) : Measurable (T i) :=
    ((measurable_of_countable (fun v : F → WithTop ℤ => (q v : ℝ))).comp
      (Measurable.of_eval fun p => (measurable_pi_apply i).comp
        ((rowValuations_measurable p.val a).comp ((measurable_pi_apply p).comp hz)))).sub
      measurable_const
  have hdiff := coupled_integral_bound P ρ' (fun i w => T i w.1)
    (fun i w => r (Y w) i) (fun i w => g i w.1) M hM.le
    (fun i => (hρ' i).mono hG' le_rfl)
    (fun i => (hT i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp (hr.comp hY))
    (fun i => (hg i).comp measurable_fst)
    (fun i w => abs_le.2 ⟨by linarith [(hρb i w.1).1], (hρb i w.1).2⟩)
    (fun i w => hsub _ ⟨Q₀, hQ₀⟩) (fun i w => hsub _ ⟨Q₀, hQ₀⟩)
    (fun i w => hfb i (B w.1) w.1)
    (fun i w => by dsimp [T, r]; rw [sub_sub_sub_cancel_right]; exact hsub _ _)
    E hE (fun w hw i => by
      have hne (p : F) := not_not.mp (fun h => hw ⟨p, h⟩)
      simp only [T, r, hne]) (by simpa [I] using hn)
  have hInt (i : I) :
      (∫ w, ρ' i w * T i w.1 * g i w.1 ∂P) =
        ∫ x, ρ i x * T i x * g i x ∂ν := by
    rw [← integral_map hfst.measurable.aemeasurable
      (f := fun x => ρ i x * T i x * g i x)
      ((((hρ i).mono hG le_rfl).mul (hT i)).mul (hg i)).aestronglyMeasurable, hfst.map_eq]
  simp only [I, Fintype.card_fin, hInt] at hdiff
  have hfinite : ∑ p : F, errorBound n p.val ≠ ∞ := by
    apply ENNReal.sum_ne_top.2
    intro p _
    exact errorBound_finite n p.val
  have hErr' := ENNReal.toReal_mono hfinite hErr
  change |(∑ i, ∫ x, ρ i x * T i x * g i x ∂ν) / (n : ℝ)| ≤ _
  have htri := abs_sub_le ((∑ i, ∫ x, ρ i x * T i x * g i x ∂ν) / (n : ℝ))
    ((∫ w, ∑ i, ρ' i w * r (Y w) i * g i w.1 ∂P) / (n : ℝ)) 0
  simp only [sub_zero] at htri
  linarith [htri.trans (add_le_add hdiff hsecond),
    mul_le_mul_of_nonneg_left hErr' (show 0 ≤ 2 * M by positivity)]

private theorem disintegrates_const_pullback {X Y K : Type*}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [MeasurableSpace K]
    {ν : Measure X} {μ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {p : X → Y} (hp : MeasurePreserving p ν μ) {z : Y → K} (hz : Measurable z)
    (N : Measure K) [IsProbabilityMeasure N] (G : MeasurableSpace Y) (hG : G ≤ mY)
    (h : @Disintegrates Y Y K mY G _ μ id z (@Kernel.const Y K G _ N)) :
    @Disintegrates X X K mX (G.comap p) _ ν id (z ∘ p)
      (@Kernel.const X K (G.comap p) _ N) := by
  letI : MeasurableSpace Y := mY
  let H := G.comap p
  letI : MeasurableSpace X := mX
  have hH : H ≤ mX := (MeasurableSpace.comap_mono (g := p) hG).trans hp.measurable.comap_le
  apply (@disintegrates_const_iff X X K mX H _ ν _ id (z ∘ p) N _
    (measurable_id'' hH) (hz.comp hp.measurable)).2
  rintro _ ⟨D, hD, rfl⟩ E hE
  have hD₀ : MeasurableSet[mY] D := hG _ hD
  have hG' := (@disintegrates_const_iff Y Y K mY G _ μ _ id z N _
    (measurable_id'' hG) hz).1 h D hD E hE
  rw [Set.preimage_id] at hG' ⊢
  rw [Set.preimage_comp, ← Set.preimage_inter, ← Measure.map_apply hp.measurable
    (hD₀.inter (hz hE)), ← Measure.map_apply hp.measurable hD₀, hp.map_eq]
  exact hG'

private theorem errorBound_real (F : Finset Nat.Primes) (n : ℕ) :
    (∑ p : F, errorBound n p.val).toReal =
      (n : ℝ)^2 * ∑ p ∈ F, ((p.val : ℝ)⁻¹)^2 := by
  rw [ENNReal.toReal_sum]
  · simp only [errorBound, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, Finset.mul_sum]
    exact Finset.sum_coe_sort F (fun p : Nat.Primes => (n : ℝ)^2 * ((p.val : ℝ)⁻¹)^2)
  · intro p _
    exact errorBound_finite n p.val

private theorem translated_weight_second_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : PrefixModel Ω} {O : Observable P} {η : ℝ} (seed : WindowSeed O η) (i : ℕ) :
    let μ := CodingSeedSpec.completedPrefix P.toPrefixData unitCutoff
    (∫ x, seed.rho (P.z x + (i : ProfiniteInt)) ^ 2 ∂μ) ≤ seed.M₀ := by
  let P₀ := P.toPrefixData
  let μ := CodingSeedSpec.completedPrefix P₀ unitCutoff
  have hc : mΩ ≤ P.toPrefixData.completedSpace := fun _ h => h.nullMeasurableSet
  have hz : Measurable[P.toPrefixData.completedSpace] P.z :=
    P.measurable_z.mono hc le_rfl
  have hZ := CodingInvariant.invariantHaar P.toPrefixData unitCutoff univ MeasurableSet.univ
  have hM := P.probability unitCutoff
  rw [Measure.restrict_univ, hM.measure_univ, one_smul] at hZ
  let z₀ := P.z
  let m' := P₀.completedSpace
  letI : MeasurableSpace Ω := mΩ
  have hz₀ : Measurable[mΩ] z₀ := P.measurable_z
  let μ₀ := P.M unitCutoff
  have hp : @MeasurePreserving Ω ProfiniteInt m' _ z₀ μ
      ProfiniteInt.haar := by
    letI : MeasurableSpace Ω := m'
    refine ⟨hz, Measure.ext fun E hE => ?_⟩
    calc
      _ = μ (z₀ ⁻¹' E) := Measure.map_apply hz hE
      _ = μ₀ (z₀ ⁻¹' E) := @CodingSeed.completedPrefix_apply Ω mΩ P₀ unitCutoff _ (hz hE)
      _ = ProfiniteInt.haar E := (@Measure.map_apply Ω ProfiniteInt mΩ _ μ₀ z₀ hz₀ E hE).symm.trans
        (congrArg (fun m : Measure ProfiniteInt => m E) hZ)
  have hi : MeasurePreserving (fun z : ProfiniteInt => z + (i : ProfiniteInt))
      ProfiniteInt.haar ProfiniteInt.haar := by
    simpa only [add_comm] using (ApResidueLaws.profiniteInvariance (i : ProfiniteInt) 1).1
  have hm := @MeasurePreserving.comp Ω ProfiniteInt ProfiniteInt
    P.toPrefixData.completedSpace _ _ μ _ _ _ _ hi hp
  let U := fun z : ProfiniteInt => seed.rho z ^ 2
  have hU : Measurable U := (CodingWeight.measurable_weight seed.π₀ seed.wIn).pow_const 2
  have hm' := @integral_map Ω ℝ _ _ P.toPrefixData.completedSpace μ ProfiniteInt _ _
    (@Measurable.aemeasurable Ω ProfiniteInt P.toPrefixData.completedSpace _ _
      μ (@MeasurePreserving.measurable Ω ProfiniteInt P.toPrefixData.completedSpace _
        _ μ _ hm)) U hU.aestronglyMeasurable
  change @integral Ω ℝ _ _ P.toPrefixData.completedSpace μ
      (fun x => seed.rho (P.z x + (i : ProfiniteInt)) ^ 2) ≤ seed.M₀
  refine hm'.ge.trans ?_
  have hmap := @MeasurePreserving.map_eq Ω ProfiniteInt m' _ _ μ _ hm
  rw [hmap]
  exact CodingBounds.second_moment seed.π₀ seed.wIn seed.M₀ (fun z => (seed.weight_bounds z).2)

universe v

theorem single_conditional (hrecenter : RecenteringStatement.{v})
    (hcopies : CopiesStatement.{v}) : SingleStatement.{v} := by
  classical
  intro Ω mΩ P O η seed hrate C D hD hCD ε hε
  have hC : 0 < C := by linarith
  have hexit := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (CodingRecenter.wrapLimit seed.n)).const_mul seed.M₀
  have hcouple := (pool_inverse_square_tendsto C hC).const_mul
    (2 * seed.M₀ * (seed.n : ℝ)^2)
  simp only [ENNReal.toReal_zero, mul_zero] at hexit hcouple
  filter_upwards [eventual_prime_bounds C seed.F₀ hC seed.n,
    hexit.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)),
    hcouple.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))]
    with H hH hwrap hcouple
  intro b d w s q hb hd
  let a := b * d
  let F := pool H C
  let Q := residueTest H C q
  have hq : Measurable Q := by
    have hval : Measurable (fun z : ProfiniteInt => fun p : F =>
        CodingWeightSpec.valuation p.val z) :=
      Measurable.of_eval fun p => (measurable_valuation p.val).comp (measurable_pi_apply p.val)
    exact (measurable_of_countable (fun x : F → WithTop ℤ => (q x : ℝ))).comp hval
  have hpool : CodingVersionsSpec.PoolReadable H C := fun p hp => (hH.2.2.1 p hp).2.2
  have hp (p : F) : seed.n ≤ p.val.val := (hH.2.2.1 p.val p.property).2.1
  have hF (p : F) : seed.F₀ < (p.val.val : ℝ) := (hH.2.2.1 p.val p.property).1
  have ha := multiplier_prime_bound hb hd hpool hH.2.2.2
  have hrec := hrecenter seed H C a w s Q hH.1 hpool hq (fun z => (q _).property)
  obtain ⟨m, ν, iν, hbase, hpair, _, hrisk, hword, hK, hdec⟩ :=
    hcopies seed H C a w s q hH.1 hH.2.1 hpool ha
  let X := (Ω × ℝ) × Ω × Ω
  letI : MeasurableSpace X := m
  letI : @IsProbabilityMeasure X m ν := iν
  let P₀ := P.toPrefixData
  let μ := CodingSeedSpec.completedPrefix P₀ unitCutoff
  let mΩ' := P₀.completedSpace
  letI : MeasurableSpace Ω := mΩ
  let L := P₀.lowPrimeInformation seed.F₀
  letI : MeasurableSpace Ω := mΩ
  letI : @IsProbabilityMeasure Ω mΩ' μ := @CodingSeed.completedPrefix_probability Ω mΩ P₀ unitCutoff
  letI := CodingRisk.offsetLaw_probability
  let base : X → Ω := fun t => t.1.1
  let x₁ : X → Ω := fun t => t.2.1
  let x₂ : X → Ω := fun t => t.2.2
  let B (x : X) := (seed.message (x₁ x), seed.message (x₂ x))
  let G := L.comap base
  letI : MeasurableSpace X := m
  let ρ (i : Fin seed.n) (x : X) := seed.rho (P.z (base x) + (i.val : ProfiniteInt))
  let g (i : Fin seed.n) (x : X) := gap (seed.Y (x₁ x) i) (seed.Y (x₂ x) i)
  let z (x : X) (p : F) := P.z (base x) p.val
  let mProd := mΩ'.prod (inferInstance : MeasurableSpace ℝ)
  letI : MeasurableSpace X := m
  let μProd := @Measure.prod Ω ℝ mΩ' _ μ CodingRiskSpec.offsetLaw
  have hfst : @MeasurePreserving (Ω × ℝ) Ω mProd mΩ' Prod.fst μProd μ :=
    @measurePreserving_fst Ω ℝ mΩ' _ μ CodingRiskSpec.offsetLaw _
  have toBase {p : X → Ω × ℝ}
      (h : @MeasurePreserving X (Ω × ℝ) m mProd p ν μProd) :
      @MeasurePreserving X Ω m mΩ' (Prod.fst ∘ p) ν μ :=
    @MeasurePreserving.comp X (Ω × ℝ) Ω m mProd mΩ' ν μProd μ _ p hfst h
  have hm0 : @MeasurePreserving X Ω m mΩ' base ν μ := toBase hbase
  have hmsg : Measurable[mΩ'] seed.message := by
    intro A hA
    obtain ⟨E, hE, hEq⟩ := seed.message_readable hA
    exact NullMeasurableSet.congr hE hEq.symm
  have hx₁ : Measurable[m, mΩ'] x₁ :=
    @MeasurePreserving.measurable X Ω m mΩ' x₁ ν μ (toBase (hpair x₁ (Or.inl rfl)).1)
  have hx₂ : Measurable[m, mΩ'] x₂ :=
    @MeasurePreserving.measurable X Ω m mΩ' x₂ ν μ (toBase (hpair x₂ (Or.inr rfl)).1)
  have hB : Measurable[m] B := (hmsg.comp hx₁).prodMk (hmsg.comp hx₂)
  have hL : L ≤ mΩ' := CodingModel.information_le_completed _ _
  have hbaseM := @MeasurePreserving.measurable X Ω m mΩ' base ν μ hm0
  have hbaseLaw := @MeasurePreserving.map_eq X Ω m mΩ' base ν μ hm0
  have hG : G ≤ m := (MeasurableSpace.comap_mono hL).trans hbaseM.comap_le
  letI : MeasurableSpace X := m
  have hz' : Measurable[mΩ'] (fun x : Ω => fun p : F => P.z x p.val) := by
    exact @Measurable.of_eval Ω F _ mΩ' _ _ fun p =>
      ((measurable_pi_apply p.val).comp P.measurable_z).mono (fun _ h => h.nullMeasurableSet) le_rfl
  have hz : Measurable[m] z := hz'.comp hbaseM
  letI (p : F) : IsProbabilityMeasure (haar p.val.val) := ApPadic.haarProbability p.val.val
  have hlaw := @disintegrates_const_pullback X Ω _ m mΩ' _ ν μ _ _ base hm0 _ hz'
    (Measure.pi fun p : F => haar p.val.val) _ L hL
    (pool_coordinate_law P.toPrefixData F seed.F₀ hF)
  have hρ (i : Fin seed.n) : Measurable[G] (ρ i) :=
    (translated_weight_measurable seed i.val).comp (comap_measurable base)
  have hρb (i : Fin seed.n) (x : X) : 0 ≤ ρ i x ∧ ρ i x ≤ seed.M₀ :=
    seed.weight_bounds _
  have hgap (i : Fin seed.n) (x : X) : |g i x| ≤ 2 := by
    let t := seed.Y (x₁ x) i - seed.Y (x₂ x) i
    have h := abs_sub (seed.Y (x₁ x) i) (seed.Y (x₂ x) i)
    have h₂ := seed.word_bound (x₁ x) i
    have h₃ := seed.word_bound (x₂ x) i
    have ht : |t| ≤ 2 := by dsimp [t]; linarith
    change |t^2 / 2| ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ t^2 / 2)]
    have hsq := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at hsq
    linarith
  choose f hf hfb hfeq using fun i : Fin seed.n =>
    @bounded_message_version X _ m _ ν G B (g i) 2 (by norm_num) (hgap i) (hdec i)
  have hmoment : (∫ x, ∑ i, (ρ i x)^2 ∂ν) ≤ (seed.n : ℝ) * seed.M₀ := by
    have hρint (i : Fin seed.n) : Integrable (fun x => (ρ i x)^2) ν :=
      bounded_integrable (((hρ i).mono hG le_rfl).pow_const 2) (M := seed.M₀ ^ 2)
        (fun x => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hρb i x).1 (hρb i x).2 2)
    rw [integral_finsetSum _ (fun i _ => hρint i)]
    calc
      _ ≤ ∑ _ : Fin seed.n, seed.M₀ := Finset.sum_le_sum fun i _ => by
        let V := fun y : Ω => seed.rho (P.z y + (i.val : ProfiniteInt))^2
        have hV : Measurable[mΩ'] V :=
          ((translated_weight_measurable seed i.val).mono hL le_rfl).pow_const 2
        have hmap := @integral_map X ℝ _ _ m ν Ω mΩ' base
          (@Measurable.aemeasurable X Ω m mΩ' base ν hbaseM) V
          (@Measurable.aestronglyMeasurable Ω ℝ _ mΩ' mΩ' _ V _ _ _ _ hV)
        apply hmap.ge.trans
        rw [hbaseLaw]
        exact translated_weight_second_moment seed i.val
      _ = _ := by simp [nsmul_eq_mul]
  have hdecoded := coupled_message_bound ν B hB F seed.n seed.n_pos hp z hz G hG hlaw
    q ρ hρ f hf seed.M₀ seed.K₀ η (zero_lt_one.trans_le seed.M₀_ge_one)
    seed.eta_pos hρb hfb hrate hK hmoment
  have hQmean := valuation_test_mean F q
  have hrewrite (i : Fin seed.n) :
      (∫ x, ρ i x * ((q (fun p : F => rowValuations p.val (fun j => (j.val : ℤ))
        (z x p) i) : ℝ) - ∫ u, (q u : ℝ) ∂Measure.pi (fun p : F => valuationLaw p.val)) *
        f i (B x) x ∂ν) =
      ∫ x, coefficient seed Q i.val (base x) * g i x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hfeq i] with x hx
    rw [← hx, ← hQmean]
    rfl
  simp only [hrewrite] at hdecoded
  have h1 : |integralRisk seed H C a w s Q -
      (∑ i : Fin seed.n, ∫ x, coefficient seed Q i.val (base x) *
        gap (word O seed.n (x₁ x) i) (word O seed.n (x₂ x) i) ∂ν) / (seed.n : ℝ)| ≤
      seed.M₀ * (wrapBound H seed.n).toReal := by
    have hrisk' (i : Fin seed.n) :
        (∫ x, coefficient seed Q i.val (base x) *
          gap (word O seed.n (x₁ x) i) (word O seed.n (x₂ x) i) ∂ν) = _ := hrisk i
    simp_rw [hrisk']
    exact hrec
  change |integralRisk seed H C a w s Q| ≤ _
  rw [errorBound_real] at hdecoded
  change seed.M₀ * (wrapBound H seed.n).toReal < ε / 2 at hwrap
  change 2 * seed.M₀ * (seed.n : ℝ)^2 * (∑ p ∈ F, ((p.val : ℝ)⁻¹)^2) < ε / 2 at hcouple
  have htri := abs_sub_le (integralRisk seed H C a w s Q)
    ((∑ i : Fin seed.n, ∫ x, coefficient seed Q i.val (base x) *
      gap (word O seed.n (x₁ x) i) (word O seed.n (x₂ x) i) ∂ν) / (seed.n : ℝ))
    (0 : ℝ)
  simp only [sub_zero] at htri
  have htri' := abs_sub_le
    ((∑ i : Fin seed.n, ∫ x, coefficient seed Q i.val (base x) *
      gap (word O seed.n (x₁ x) i) (word O seed.n (x₂ x) i) ∂ν) / (seed.n : ℝ))
    ((∑ i : Fin seed.n, ∫ x, coefficient seed Q i.val (base x) * g i x ∂ν) / (seed.n : ℝ))
    (0 : ℝ)
  simp only [sub_zero] at htri'
  nlinarith [htri.trans (add_le_add h1 htri'), hword, hdecoded]

end
end OrdinaryV89.CodingSingle

universe v8_closure_e44aa8d260a5bff4_u0
theorem _root_.«OrdinaryV89».«CodingSingle».«single» : _root_.«OrdinaryV89».«CodingSingleSpec».«SingleStatement».{v8_closure_e44aa8d260a5bff4_u0} :=
  @_root_.«OrdinaryV89».«CodingSingle».«single_conditional».{v8_closure_e44aa8d260a5bff4_u0} (@_root_.«OrdinaryV89».«CodingRiskCopies».«recentering».{v8_closure_e44aa8d260a5bff4_u0}) (@_root_.«OrdinaryV89».«CodingRiskCopies».«copies».{v8_closure_e44aa8d260a5bff4_u0})
