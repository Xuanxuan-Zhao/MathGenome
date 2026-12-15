import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LargeValues
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.GramBound
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.GramBound
open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal
open LocalUniformity (primesUpTo)
open LocalUniformity.GramSpec (twist kappa largeValueSet)

namespace OrdinaryV89.LargeValues

private theorem mem_primes {X : ℝ} {p : ℕ} :
    p ∈ primesUpTo X ↔ p.Prime ∧ (p : ℝ) ≤ X := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp.pos, Nat.le_floor h⟩, hp⟩

private theorem band_bounds {T : ℝ} {l r : Bool} {p : ℕ}
    (hp : p ∈ primeBand T l r) : p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * T := by
  rw [primeBand, LocalUniformity.GramSpec.primeBand, Finset.mem_filter] at hp
  obtain ⟨⟨hp, hright⟩, hleft, _⟩ := And.intro (mem_primes.mp hp.1) hp.2
  refine ⟨hp, ?_, hright⟩
  cases l
  · exact hleft.le
  · exact hleft

private theorem twist_exp {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    twist p t = Complex.exp ((Real.log p : ℂ) * ((t : ℂ) * Complex.I)) := by
  rw [twist, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp), Complex.natCast_log]

private theorem band_continuous {T : ℝ} {l r : Bool} {c : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    Continuous (LocalUniformity.GramSpec.bandSum T l r c χ) := by
  unfold LocalUniformity.GramSpec.bandSum
  apply continuous_finsetSum
  intro p hp
  simp_rw [twist_exp (band_bounds hp).1.ne_zero]
  fun_prop

private theorem band_coefficients {Φ : ℝ → ℝ} (hΦ : GramCutoff Φ)
    {T : ℝ} (hT : 2 ≤ T) {l r : Bool} {c : ℕ → ℂ}
    (hc : ∀ p ∈ primeBand T l r, ‖c p‖ ≤ 1) :
    ∃ b : ℕ → ℂ, (∑ p ∈ primesUpTo (3 * T), ‖b p‖ ^ 2) ≤
        ((primeBand T l r).card : ℝ) / Real.log T ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖primeInner T b (primeVector Φ T χ t)‖ = ‖bandSum T l r c χ t‖ := by
  classical
  let B := primeBand T l r
  let m (p : ℕ) := Real.sqrt (Φ ((p : ℝ) / T) * Real.log p)
  have hTp : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hsub : B ⊆ primesUpTo (3 * T) := by
    intro p hp
    have h := band_bounds hp
    exact mem_primes.mpr ⟨h.1, by linarith [h.2.2]⟩
  have hweight (p : ℕ) (hp : p ∈ B) : Real.log T ≤ Φ ((p : ℝ) / T) * Real.log p := by
    have h := band_bounds hp
    have hφ := hΦ.2.2.2.2 ((p : ℝ) / T)
      ⟨(le_div_iff₀ hTp).mpr (by simpa using h.2.1), (div_le_iff₀ hTp).mpr h.2.2⟩
    have hlogp := Real.log_le_log hTp h.2.1
    exact hlogp.trans (le_mul_of_one_le_left (hlog.le.trans hlogp) hφ)
  have hm (p : ℕ) (hp : p ∈ B) : 0 < m p :=
    Real.sqrt_pos_of_pos (hlog.trans_le (hweight p hp))
  let b (p : ℕ) : ℂ := if p ∈ B then c p / (m p : ℂ) else 0
  refine ⟨b, ?_, ?_⟩
  · rw [← Finset.sum_subset hsub (fun p _ hp => by simp [b, hp])]
    calc
      _ ≤ ∑ p ∈ B, 1 / Real.log T := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [b, ite_eq_left hp, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hm p hp).le, div_pow]
        rw [show m p ^ 2 = Φ ((p : ℝ) / T) * Real.log p from
          Real.sq_sqrt (hlog.le.trans (hweight p hp))]
        calc
          _ ≤ 1 ^ 2 / (Φ ((p : ℝ) / T) * Real.log p) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc p hp) 2)
              (hlog.le.trans (hweight p hp))
          _ ≤ _ := by simpa using one_div_le_one_div_of_le hlog (hweight p hp)
      _ = _ := by simp [B, div_eq_mul_inv]
  · intro q _ χ t
    have heq : star (primeInner T b (primeVector Φ T χ t)) = bandSum T l r c χ t := by
      simp only [primeInner, star_sum, star_mul, star_star, mul_comm (star _) (b _)]
      rw [← Finset.sum_subset hsub (fun p _ hp => by simp [b, hp])]
      apply Finset.sum_congr rfl
      intro p hp
      have hne : (m p : ℂ) ≠ 0 := by exact_mod_cast (hm p hp).ne'
      have ht : star (twist p (-t)) = twist p t := by
        rw [twist_exp (band_bounds hp).1.ne_zero, twist_exp (band_bounds hp).1.ne_zero]
        change (starRingEnd ℂ) (Complex.exp _) = _
        rw [← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
          map_neg, neg_mul, mul_neg, neg_neg]
      simp only [b, ite_eq_left hp, primeVector, LocalUniformity.GramSpec.primeVector,
        star_mul, ht]
      rw [star_star, show star (m p : ℂ) = (m p : ℂ) from Complex.conj_ofReal _]
      change c p / (m p : ℂ) * (twist p t * (χ p * (m p : ℂ))) = _
      field_simp
    rw [← heq, norm_star]

private theorem kernel_le_kappa {N T V B : ℝ} {q : ℕ} (hq : 0 < q)
    (hN : 1 ≤ N) (hS : 1 ≤ Real.log N) (hT : 2 ≤ T) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hqpow : (q : ℝ) ≤ N ^ B) (hVpow : V ≤ N ^ B) :
    kernelError T q V ≤ (1 + Real.log 10 + 2 * B) * T * kappa delta0 N T := by
  have hTp : 0 < T := by linarith
  have hNp : 0 < N := by linarith
  have hpow : 1 ≤ N ^ B := Real.one_le_rpow hN hB
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hinner : 3 + 2 * V ≤ 5 * N ^ B := by linarith
  have harg : 2 * (q : ℝ) * (3 + 2 * V) ≤ 10 * (N ^ B * N ^ B) := by
    calc
      _ ≤ 2 * N ^ B * (5 * N ^ B) := by gcongr
      _ = _ := by ring
  have hln : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hlog : kernelLog q V ≤ (1 + Real.log 10 + 2 * B) * Real.log N := by
    calc
      _ ≤ Real.log (10 * (N ^ B * N ^ B)) :=
        Real.log_le_log (mul_pos (by positivity) (by linarith)) harg
      _ = Real.log 10 + 2 * B * Real.log N := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_rpow hNp]
        ring
      _ ≤ _ := by nlinarith [mul_nonneg hln (sub_nonneg.mpr hS)]
  have hrho : LocalUniformity.WidthSpec.rho0 delta0 = rho0 := by
    unfold LocalUniformity.WidthSpec.rho0 delta0 rho0
    norm_num
  have hdecay : T ^ (- (8 * rho0)) ≤ T ^ (-rho0) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold rho0
    norm_num
  have hK : 0 ≤ 1 + Real.log 10 + 2 * B := by linarith
  rw [kernelError, show 1 - 8 * rho0 = 1 + -(8 * rho0) by ring,
    Real.rpow_add hTp, Real.rpow_one, kappa, hrho]
  calc
    _ ≤ (T * T ^ (-(8 * rho0))) * ((1 + Real.log 10 + 2 * B) * Real.log N) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (T * T ^ (-rho0)) * ((1 + Real.log 10 + 2 * B) * Real.log N) := by gcongr
    _ ≤ _ := by
      rw [mul_add]
      have hz : 0 ≤ (1 + Real.log 10 + 2 * B) * T *
          (T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2) := by positivity
      linarith only [hz]

/-- Integrate a bound for all finite selections from each translated integer mesh. -/
private theorem integrate_mesh {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) {D : ℝ≥0∞}
    (hmesh : ∀ (u : ℝ) (s : Finset (ι × ℤ)), (∑ z ∈ s, f z.1 (u + z.2)) ≤ D) :
    (∑' i, ∫⁻ t, f i t) ≤ D := by
  have hd := isAddFundamentalDomain_Ioc (T := 1) one_pos 0 (μ := volume)
  let e := (AddSubgroup.zmultiplesEquivInt (show (1 : ℝ) ≠ 0 by norm_num)).symm
  have he (z : ℤ) : ((e z : AddSubgroup.zmultiples (1 : ℝ)) : ℝ) = z := by
    simp [e]
  have hsplit (i : ι) : (∫⁻ t, f i t) = ∑' z : ℤ, ∫⁻ u in Ioc (0 : ℝ) 1, f i (u + z) := by
    rw [hd.lintegral_eq_tsum'', ← e.toEquiv.tsum_eq]
    simp only [zero_add]
    apply tsum_congr
    intro z
    apply lintegral_congr
    intro u
    change f i ((↑(e z) : ℝ) + u) = _
    rw [he, add_comm]
  simp_rw [hsplit]
  have hm (z : ι × ℤ) : AEMeasurable (fun u : ℝ => f z.1 (u + z.2))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((hf z.1).comp (measurable_id.add_const (z.2 : ℝ))).aemeasurable
  rw [← ENNReal.tsum_prod, ← lintegral_tsum hm]
  calc
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, D := by
      apply lintegral_mono
      intro u
      change (∑' z : ι × ℤ, f z.1 (u + z.2)) ≤ D
      rw [ENNReal.tsum_eq_iSup_sum]
      exact iSup_le (hmesh u)
    _ = D := by simp [Real.volume_Ioc]

private theorem mass_and_measure {Φ : ℝ → ℝ} (hΦ : GramCutoff Φ)
    {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hgram : ∀ (q : ℕ) [NeZero q] (T V : ℝ) (J : ℕ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) (b : ℕ → ℂ),
        2 ≤ T → TwistList V χ t →
        (∑ j, ‖primeInner T b (primeVector Φ T (χ j) (t j))‖ ^ 2) ≤
          C * (T + (J : ℝ) * kernelError T q V) *
            (∑ p ∈ primesUpTo (3 * T), ‖b p‖ ^ 2))
    {q : ℕ} [NeZero q] {T V S a : ℝ} (hT : 2 ≤ T) (hV : 0 ≤ V) (hS : 0 < S)
    (hsmall : C * kernelError T q V * S ^ (2 * a) ≤ d / 2 * T)
    {l r : Bool} {c : ℕ → ℂ} (hc : ∀ p ∈ primeBand T l r, ‖c p‖ ≤ 1)
    (hband : d * (T / Real.log T) ≤ ((primeBand T l r).card : ℝ)) :
    (∑' χ : DirichletCharacter ℂ q, ∫⁻ t in largeValueSet T V S a l r c χ,
      ENNReal.ofReal (‖bandSum T l r c χ t‖ ^ 2)) ≤
      ENNReal.ofReal ((2 * C / d) * ((primeBand T l r).card : ℝ) ^ 2) ∧
    (∑' χ : DirichletCharacter ℂ q, volume (largeValueSet T V S a l r c χ)) ≤
      ENNReal.ofReal ((2 * C / d) * S ^ (2 * a)) := by
  classical
  let κ := DirichletCharacter ℂ q
  let n : ℝ := (primeBand T l r).card
  let F (χ : κ) := LocalUniformity.GramSpec.bandSum T l r c χ
  let L (χ : κ) := largeValueSet T V S a l r c χ
  let R := S ^ (2 * a)
  let H := (n * S ^ (-a)) ^ 2
  let D := (2 * C / d) * n ^ 2
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hn : 0 < n := (mul_pos hd (div_pos hTpos hlog)).trans_le hband
  have hR : 0 < R := by positivity
  have hH : 0 < H := by positivity
  have hHR : H * R = n ^ 2 := by
    have hi : (S ^ (-a)) ^ 2 * R = 1 := by
      dsimp [R]
      rw [pow_two, ← Real.rpow_add hS, ← Real.rpow_add hS,
        show -a + -a + 2 * a = 0 by ring, Real.rpow_zero]
    dsimp only [H]
    rw [mul_pow, mul_assoc, hi, mul_one]
  have hsize : d * T ≤ n * Real.log T :=
    (div_le_iff₀ hlog).mp (by simpa only [mul_div_assoc] using hband)
  have hE : 0 ≤ kernelError T q V := by
    unfold kernelError kernelLog
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    apply mul_nonneg (Real.rpow_nonneg hTpos.le _)
    apply Real.log_nonneg
    have hV' : 3 ≤ 3 + 2 * V := by linarith
    nlinarith [mul_le_mul hq hV' (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ q)]
  obtain ⟨b, hb, hdot⟩ := band_coefficients hΦ hT hc
  have hlogmass : T * (n / Real.log T) ≤ n ^ 2 / d := by
    have h := mul_le_mul_of_nonneg_right hsize hn.le
    apply (le_div_iff₀ hd).mpr
    rw [show T * (n / Real.log T) * d = (d * T * n) / Real.log T by ring]
    apply (div_le_iff₀ hlog).mpr
    nlinarith only [h]
  have herror : C * kernelError T q V * (n / Real.log T) ≤ H / 2 := by
    apply le_of_mul_le_mul_right _ hR
    calc
      _ = (C * kernelError T q V * R) * (n / Real.log T) := by ring
      _ ≤ (d / 2 * T) * (n / Real.log T) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (d / 2) * (T * (n / Real.log T)) := by ring
      _ ≤ (d / 2) * (n ^ 2 / d) := by gcongr
      _ = (H / 2) * R := by rw [div_mul_eq_mul_div H, hHR]; field_simp
  have hL (χ : κ) : MeasurableSet (L χ) :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_le continuous_const (band_continuous χ).norm).measurableSet
  let f (χ : κ) (t : ℝ) := (L χ).indicator (fun x => ENNReal.ofReal (‖F χ x‖ ^ 2)) t
  have hf (χ : κ) : Measurable (f χ) :=
    ((band_continuous χ).norm.pow 2).measurable.ennreal_ofReal.indicator (hL χ)
  have hm : (∑' χ : κ, ∫⁻ t, f χ t) ≤ ENNReal.ofReal D := by
    apply integrate_mesh f hf
    intro u s
    let s' := s.filter (fun z => u + (z.2 : ℝ) ∈ L z.1)
    let J := s'.card
    let z (j : Fin J) : s' := s'.equivFin.symm j
    let χ (j : Fin J) := (z j).val.1
    let t (j : Fin J) := u + ((z j).val.2 : ℝ)
    have hl (j : Fin J) : t j ∈ L (χ j) := (Finset.mem_filter.mp (z j).property).2
    have ht : TwistList V χ t := by
      refine ⟨hV, fun j => (hl j).1, ?_⟩
      intro j k hjk hχ
      have hne : (z j).val.2 ≠ (z k).val.2 := by
        intro he
        exact hjk (s'.equivFin.symm.injective (Subtype.ext (Prod.ext hχ he)))
      have hi : (1 : ℤ) ≤ |(z j).val.2 - (z k).val.2| := by
        have := abs_pos.mpr (sub_ne_zero.mpr hne)
        omega
      have hh : (1 : ℝ) ≤ |((z j).val.2 : ℝ) - ((z k).val.2 : ℝ)| := by exact_mod_cast hi
      simpa only [t, add_sub_add_left_eq_sub] using hh
    have hG := hgram q T V J χ t b hT ht
    simp_rw [hdot] at hG
    let M := ∑ j : Fin J, ‖F (χ j) (t j)‖ ^ 2
    have hlo : (J : ℝ) * H ≤ M := by
      calc
        _ = ∑ _j : Fin J, H := by simp
        _ ≤ M := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) (hl j).2 2
    have hup : M ≤ C * (n ^ 2 / d) + (J : ℝ) * (H / 2) := by
      calc
        _ ≤ C * (T + (J : ℝ) * kernelError T q V) * (n / Real.log T) :=
          hG.trans (mul_le_mul_of_nonneg_left hb (by positivity))
        _ = C * (T * (n / Real.log T)) +
            (J : ℝ) * (C * kernelError T q V * (n / Real.log T)) := by ring
        _ ≤ _ := by gcongr
    -- The term proportional to the list length is at most half of its mass.
    have hMD : M ≤ D := by
      dsimp only [D]
      linarith only [hlo, hup, show 2 * C / d * n ^ 2 = 2 * (C * (n ^ 2 / d)) by ring]
    calc
      _ = ∑ z ∈ s', ENNReal.ofReal (‖F z.1 (u + z.2)‖ ^ 2) := by
        rw [Finset.sum_filter]
        rfl
      _ = ENNReal.ofReal M := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← Finset.sum_attach]
        exact s'.equivFin.symm.sum_comp
          (fun z => ENNReal.ofReal (‖F z.val.1 (u + z.val.2)‖ ^ 2)) |>.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hMD
  have hmass : (∑' χ : κ, ∫⁻ t in L χ, ENNReal.ofReal (‖F χ t‖ ^ 2)) ≤ ENNReal.ofReal D := by
    simpa only [f, lintegral_indicator (hL _)] using hm
  refine ⟨hmass, ?_⟩
  have hmul : ENNReal.ofReal H * (∑' χ : κ, volume (L χ)) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun χ => ?_) hmass
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (hL χ) (fun t ht =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ht.2 2))
  have hD : H * ((2 * C / d) * R) = D := by
    dsimp only [D]
    rw [show H * (2 * C / d * R) = (2 * C / d) * (H * R) by ring, hHR]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hH).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hH.le, hD]
  exact hmul

/-- Conditional on the ordinary prime Gram bound at the adopted exponent. -/
theorem large_values_conditional
    (hgram : GramBoundSpec.primeGramStatement) : LargeValuesSpec.largeValuesStatement := by
  intro Φ hΦ A₁ a B hA₁ ha ha₁ hB
  obtain ⟨C, hC, hgram⟩ := hgram Φ hΦ
  obtain ⟨d, _, T₀, hd, _, hT₀, hcounts⟩ := PrimeCounts.dyadicPrimesAllEndpoints
  refine ⟨2 * C / d, by positivity, ?_⟩
  intro T V q hparam hlim
  let ρ := LocalUniformity.WidthSpec.rho0 delta0
  let K := 1 + Real.log 10 + 2 * B
  have hρ : 0 < ρ := by
    unfold ρ LocalUniformity.WidthSpec.rho0 delta0 rho0
    norm_num
  have hK : 0 < K := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 10 by norm_num)
    dsimp [K]
    linarith
  have hT₀pos : 0 < T₀ := by linarith
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hN := (eventually_ge_atTop (1 : ℝ))
  have hscale := hlim.eventually_lt_const (show (0 : ℝ) < T₀ ^ (-ρ) by positivity)
  have herr := hlim.eventually_lt_const (show (0 : ℝ) < d / (2 * C * K) by positivity)
  filter_upwards [hparam, hlog, hN, hscale, herr] with N hparams hS hN hscale herr
  obtain ⟨hT, hV, hq, hqpow, hVpow⟩ := hparams
  let : NeZero (q N) := ⟨hq.ne'⟩
  have hTpos : 0 < T N := by linarith
  have hκlow : (T N) ^ (-ρ) ≤ kappa delta0 N (T N) := by
    unfold kappa
    refine (le_mul_of_one_le_left (by positivity) hS).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  have hκ : 0 ≤ kappa delta0 N (T N) := (by positivity : 0 ≤ (T N) ^ (-ρ)).trans hκlow
  have hpow : 1 ≤ Real.log N ^ (2 * A₁) := Real.one_le_rpow hS (by linarith)
  have hTlarge : T₀ ≤ T N := by
    by_contra! h
    have hdec := Real.rpow_le_rpow_of_nonpos hTpos h.le (neg_nonpos.mpr hρ.le)
    exact (not_lt_of_ge ((hdec.trans hκlow).trans (le_mul_of_one_le_right hκ hpow))) hscale
  have hsmallκ : kappa delta0 N (T N) * Real.log N ^ (2 * a) ≤ d / (2 * C * K) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS (by linarith)) hκ).trans
      herr.le
  have hE : kernelError (T N) (q N) (V N) ≤ K * T N * kappa delta0 N (T N) :=
    kernel_le_kappa hq hN hS hT hV hB hqpow hVpow
  have hsmall : C * kernelError (T N) (q N) (V N) * Real.log N ^ (2 * a) ≤ d / 2 * T N := by
    calc
      _ ≤ C * (K * T N * kappa delta0 N (T N)) * Real.log N ^ (2 * a) := by gcongr
      _ = (C * K * T N) * (kappa delta0 N (T N) * Real.log N ^ (2 * a)) := by ring
      _ ≤ (C * K * T N) * (d / (2 * C * K)) := by gcongr
      _ = _ := by field_simp
  intro l r c hc
  exact mass_and_measure hΦ hC hd hgram hT hV (by linarith) hsmall hc
    (hcounts (T N) hTlarge l r).1

theorem large_value_measure_conditional
    (hgram : GramBoundSpec.primeGramStatement) : LargeValuesSpec.largeValueMeasureStatement := by
  intro Φ hΦ A₁ a B hA₁ ha ha₁ hB
  obtain ⟨C, hC, hbound⟩ := large_values_conditional hgram Φ hΦ A₁ a B hA₁ ha ha₁ hB
  refine ⟨C, hC, fun T V q hparam hlim => ?_⟩
  filter_upwards [hbound T V q hparam hlim] with N hN l r c hc
  exact (hN l r c hc).2

end OrdinaryV89.LargeValues

theorem _root_.«OrdinaryV89».«LargeValues».«large_value_measure» : _root_.«OrdinaryV89».«LargeValuesSpec».«largeValueMeasureStatement» :=
  @_root_.«OrdinaryV89».«LargeValues».«large_value_measure_conditional» (@_root_.«OrdinaryV89».«GramBound».«prime_gram»)
theorem _root_.«OrdinaryV89».«LargeValues».«large_values» : _root_.«OrdinaryV89».«LargeValuesSpec».«largeValuesStatement» :=
  @_root_.«OrdinaryV89».«LargeValues».«large_values_conditional» (@_root_.«OrdinaryV89».«GramBound».«prime_gram»)
