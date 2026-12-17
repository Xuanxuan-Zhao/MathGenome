import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResetCutoff
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DecidePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SharpSeparation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped Topology

namespace ComplexShiftLimits

open ResetCutoffSpec ApproximationSpec DecisionDataSpec
open private approximation_reindex from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DecidePowers
open private delta_mul_right from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra

private theorem frequencyCutoff_eq_floor {s : ℝ} (hs : 1 ≤ |s|) :
    (frequencyCutoff s : ℕ) = ⌊|s|⌋₊ :=
  max_eq_right ((Nat.le_floor_iff (abs_nonneg s)).2 (by simpa using hs))

private theorem primeCutoff_mono {R N : ℕ} (h : R ≤ N) :
    LocalUniformity.primesUpTo (R : ℝ) ⊆ LocalUniformity.primesUpTo (N : ℝ) := by
  simp only [LocalUniformity.primesUpTo, Nat.floor_natCast]
  exact filter_subset_filter _ (Icc_subset_Icc_right h)

private theorem delta_frequencyCutoff {N R : ℕ} {D K : ℝ} {v u : Phase}
    (hN : 3 ≤ N) (hD : 1 ≤ D) (hK : 0 ≤ K)
    (hm : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ LocalUniformity.primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ K)
    (hR : (R : ℝ) ≤ (N : ℝ) ^ D) :
    delta R v u ≤ delta N v u + 4 * (D + K / Real.log 3) := by
  let primes := LocalUniformity.primesUpTo
  let error (p : ℕ) := ‖(v p : ℂ) - (u p : ℂ)‖ ^ 2 / (p : ℝ)
  let weight (p : ℕ) := Real.log (p : ℝ) / (p : ℝ)
  have hdelta (n : ℕ) : delta n v u = ∑ p ∈ primes (n : ℝ), error p := by
    simp [delta, ShiftSpec.delta, ShiftLimits.Phase.delta, primes,
      LocalUniformity.primesUpTo, error]
  have herror (p : ℕ) : 0 ≤ error p := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  by_cases h : R ≤ N
  · rw [hdelta, hdelta]
    exact (sum_le_sum_of_subset_of_nonneg (primeCutoff_mono h) (fun p _ _ => herror p)).trans
      (le_add_of_nonneg_right (by positivity))
  have hNR : N ≤ R := (lt_of_not_ge h).le
  have hsub := primeCutoff_mono hNR
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : (3 : ℝ) ≤ R := by exact_mod_cast hN.trans hNR
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlogR : Real.log (R : ℝ) ≤ D * Real.log (N : ℝ) := by
    calc
      _ ≤ Real.log ((N : ℝ) ^ D) := Real.log_le_log (by linarith) hR
      _ = D * Real.log (N : ℝ) := by rw [Real.log_rpow (by linarith), mul_comm]
  have htotal : (∑ p ∈ primes (R : ℝ), weight p) ≤ D * Real.log (N : ℝ) + K := by
    have hm' := le_abs_self ((∑ p ∈ primes (R : ℝ), weight p) - Real.log (R : ℝ))
    have hm'' : |(∑ p ∈ primes (R : ℝ), weight p) - Real.log (R : ℝ)| ≤ K := hm _ hr
    linarith
  have htail :
      (∑ p ∈ primes (R : ℝ) \ primes (N : ℝ), error p) ≤
        (4 / Real.log (N : ℝ)) * ∑ p ∈ primes (R : ℝ), weight p := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ primes (R : ℝ) \ primes (N : ℝ), (4 / Real.log (N : ℝ)) * weight p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpR, hpN⟩ := mem_sdiff.mp hp
        have hpp : p.Prime := (mem_filter.mp hpR).2
        have hnp : N < p := by
          by_contra! hle
          apply hpN
          exact mem_filter.mpr ⟨by simp [Nat.floor_natCast, hpp.one_lt.le, hle], hpp⟩
        have hlogp : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hnp.le)
        have hnorm : ‖(v p : ℂ) - (u p : ℂ)‖ ≤ 2 := by
          simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (v p : ℂ) (u p : ℂ)
        have hsq : ‖(v p : ℂ) - (u p : ℂ)‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg ((v p : ℂ) - (u p : ℂ))]
        dsimp only [error, weight]
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact hsq.trans (by
          calc
            (4 : ℝ) = 4 / Real.log (N : ℝ) * Real.log (N : ℝ) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hlogp (by positivity))
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg sdiff_subset
        intro p hp _
        have hpp : p.Prime := (mem_filter.mp hp).2
        exact mul_nonneg (by positivity) (div_nonneg
          (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (Nat.cast_nonneg _))
  have hlog_le : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) hn
  calc
    delta R v u = delta N v u + ∑ p ∈ primes (R : ℝ) \ primes (N : ℝ), error p := by
      rw [hdelta, hdelta, add_comm, sum_sdiff hsub]
    _ ≤ delta N v u + (4 / Real.log (N : ℝ)) * (D * Real.log (N : ℝ) + K) :=
      add_le_add_right (htail.trans (mul_le_mul_of_nonneg_left htotal (by positivity))) _
    _ = delta N v u + 4 * (D + K / Real.log (N : ℝ)) := by field_simp
    _ ≤ _ := by gcongr

theorem approximationAtFrequencyCutoffs : persistenceStatement := by
  intro v N χ s h hs
  obtain ⟨hN, C, hC⟩ := h
  obtain ⟨K, hK, hm⟩ := weightedMertens
  let D : ℝ := max 1 C
  let A : ℝ := max 2 (C + 4 * (D + K / Real.log 3))
  have hR : Tendsto (fun j => ((frequencyCutoff ∘ s) j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_nat_floor_atTop.comp hs)
  refine ⟨hR, A, ?_⟩
  filter_upwards [hC, hN.eventually_ge_atTop 3, hs.eventually_ge_atTop 2] with j hj hn hsj
  let R := (frequencyCutoff (s j) : ℕ)
  have hf : R = ⌊|s j|⌋₊ := frequencyCutoff_eq_floor (by linarith)
  have hRle : (R : ℝ) ≤ |s j| := by
    rw [hf]
    exact Nat.floor_le (abs_nonneg _)
  have hn1 : (1 : ℝ) ≤ (N j : ℕ) := by exact_mod_cast (show 1 ≤ (N j : ℕ) by omega)
  have hRD := hRle.trans (hj.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right 1 C)))
  have hR2 : 2 ≤ R := by
    rw [hf, Nat.le_floor_iff (abs_nonneg _)]
    exact_mod_cast hsj
  have hR2' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  refine ⟨?_, ?_⟩
  · have hdist := delta_frequencyCutoff hn (le_max_left 1 C) hK hm hRD
      (v := v) (u := characterStar χ * twist (s j))
    exact (hdist.trans (add_le_add_left hj.1 _)).trans (le_max_right _ _)
  · have hlt : |s j| < (R : ℝ) + 1 := hf ▸ Nat.lt_floor_add_one _
    calc
      |s j| ≤ (R : ℝ) ^ (2 : ℕ) := by nlinarith
      _ ≤ (R : ℝ) ^ A := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left 2 _)

private theorem extract_frequency_sign {s : ℕ → ℝ}
    (hs : Tendsto (fun j => |s j|) atTop atTop) :
    ∃ (σ : ℕ → ℕ) (ξ : ℝ), StrictMono σ ∧ (ξ = -1 ∨ ξ = 1) ∧
      ∀ j, s (σ j) = ξ * |s (σ j)| ∧ 1 ≤ |s (σ j)| := by
  have hlarge := hs.eventually_ge_atTop 1
  by_cases h : ∃ᶠ j in atTop, 0 ≤ s j
  · obtain ⟨σ, hσ, hp⟩ := extraction_of_frequently_atTop (h.and_eventually hlarge)
    exact ⟨σ, 1, hσ, Or.inr rfl, fun j => ⟨by simp [abs_of_nonneg (hp j).1], (hp j).2⟩⟩
  · have hn : ∀ᶠ j in atTop, s j < 0 := by simpa only [Filter.not_frequently, not_le] using h
    obtain ⟨σ, hσ, hp⟩ := extraction_of_eventually_atTop (hn.and hlarge)
    exact ⟨σ, -1, hσ, Or.inl rfl, fun j => ⟨by simp [abs_of_neg (hp j).1], (hp j).2⟩⟩

private theorem decided_generator {g : Phase} {R : ℕ → Positive}
    (h : IsSimultaneousPowerDecision g R) {r : Positive} (hr : r ∈ decidedPowers g R) :
    ∃ b : Positive, signedDecidedPowers g R = (AddSubgroup.zmultiples ((b : ℕ) : ℤ) : Set ℤ) ∧
      (b : ℕ) ∣ (r : ℕ) ∧ b ∈ decidedPowers g R := by
  obtain ⟨H, hH⟩ := signedDecidedPowers_subgroup g R h
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp H.isAddCyclic
  have hra : ((r : ℕ) : ℤ) ∈ AddSubgroup.zmultiples a := by
    rw [ha]
    change ((r : ℕ) : ℤ) ∈ (H : Set ℤ)
    rw [hH]
    exact Or.inr ⟨r, hr, Or.inl rfl⟩
  have hdiv := Int.mem_zmultiples_iff.mp hra
  have ha0 : a ≠ 0 := by
    intro hz
    have : ((r : ℕ) : ℤ) = 0 := zero_dvd_iff.mp (hz ▸ hdiv)
    exact (Nat.ne_of_gt r.property) (by exact_mod_cast this)
  let b : Positive := ⟨a.natAbs, Int.natAbs_pos.mpr ha0⟩
  have hgroup : signedDecidedPowers g R = (AddSubgroup.zmultiples ((b : ℕ) : ℤ) : Set ℤ) := by
    change DecisionDataSpec.signedDecidedPowers g R = _
    rw [← hH, show ((b : ℕ) : ℤ) = (a.natAbs : ℤ) from rfl, Int.zmultiples_natAbs, ha]
  refine ⟨b, hgroup, Int.dvd_natCast.mp hdiv, ?_⟩
  have hb : ((b : ℕ) : ℤ) ∈ signedDecidedPowers g R := by
    rw [hgroup]
    exact AddSubgroup.mem_zmultiples _
  have hbpos : 0 < ((b : ℕ) : ℤ) := by exact_mod_cast b.property
  rcases hb with hz | ⟨c, hc, heq | heq⟩
  · omega
  · rwa [show b = c from Subtype.ext (Int.ofNat.inj heq)]
  · have hcpos : 0 < ((c : ℕ) : ℤ) := by exact_mod_cast c.property
    omega


private theorem twist_neg_eq_inv (u : ℝ) : twist (-u) = (twist u)⁻¹ := by
  apply ShiftLimits.Phase.ext
  intro p
  change Circle.exp (-u * Real.log (p : ℝ)) = (Circle.exp (u * Real.log (p : ℝ)))⁻¹
  rw [neg_mul, Circle.exp_neg]

private theorem twist_approximation_tendsto_zero {R : ℕ → Positive}
    {χ : ResidueSpec.ModelCharacter} {u : ℕ → ℝ}
    (h : IsFixedCharacterApproximation 1 R χ u) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨hR, C, hC⟩ := h
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hC
  let M (j : ℕ) := ((R (j + J) : ℕ) : ℝ)
  let z (j : ℕ) := -u (j + J)
  have hM : Tendsto M atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hR).comp (tendsto_add_atTop_nat J)
  have hheight (j : ℕ) : |z j| ≤ (M j) ^ C := by
    simpa only [z, M, abs_neg] using (hJ (j + J) (by omega)).2
  have hdist (j : ℕ) : ShiftSpec.delta ⌊M j⌋₊ (ShiftSpec.twist (z j))
      (ResidueSpec.characterStar χ) ≤ C := by
    change delta ⌊M j⌋₊ (twist (z j)) (characterStar χ) ≤ C
    rw [show z j = -u (j + J) from rfl, twist_neg_eq_inv,
      ← delta_mul_right _ _ _ (twist (u (j + J))), inv_mul_cancel,
      show ⌊M j⌋₊ = (R (j + J) : ℕ) from Nat.floor_natCast (R (j + J) : ℕ)]
    exact (hJ (j + J) (by omega)).1
  obtain ⟨_, hbig⟩ := sharpFrequencySeparation χ M z C hM hheight hdist
  obtain ⟨L, hL⟩ := Asymptotics.isBigO_iff.mp hbig
  have hinv : Tendsto (fun j => (Real.log (M j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hM)
  have hz : Tendsto z atTop (𝓝 0) := squeeze_zero_norm' hL (by simpa using hinv.norm.const_mul L)
  apply (tendsto_add_atTop_iff_nat J).mp
  simpa [z] using hz.neg

private theorem frequency_difference {g : Phase} {r b : Positive} {R : ℕ → Positive}
    {χ ψ : ResidueSpec.ModelCharacter} {s t : ℕ → ℝ} {k : ℕ} (hk : (r : ℕ) = (b : ℕ) * k)
    (hs : IsFixedCharacterApproximation (g ^ (r : ℕ)) R χ s)
    (ht : IsFixedCharacterApproximation (g ^ (b : ℕ)) R ψ t) :
    Tendsto (fun j => s j - (k : ℝ) * t j) atTop (𝓝 0) := by
  let v : Fin 2 → Phase := ![g ^ (r : ℕ), g ^ (b : ℕ)]
  let chars : Fin 2 → ResidueSpec.ModelCharacter := ![χ, ψ]
  let freqs : Fin 2 → ℕ → ℝ := ![s, t]
  let coeffs : Fin 2 → ℤ := ![1, -(k : ℤ)]
  have happ (i : Fin 2) : IsFixedCharacterApproximation (v i) R (chars i) (freqs i) := by
    fin_cases i
    · exact hs
    · exact ht
  obtain ⟨η, hη⟩ := ApproximationAlgebra.fixedCharacterCombinations R v chars freqs coeffs hs.1 happ
  have hv : ∏ i, v i ^ coeffs i = 1 := by
    simp only [Fin.prod_univ_two, v, coeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_one, zpow_neg, zpow_natCast, ← pow_mul, ← hk, mul_inv_cancel]
  have hu (j : ℕ) : (∑ i, (coeffs i : ℝ) * freqs i j) = s j - (k : ℝ) * t j := by
    simp [Fin.sum_univ_two, coeffs, freqs, sub_eq_add_neg]
  rw [hv] at hη
  simp_rw [hu] at hη
  exact twist_approximation_tendsto_zero hη

private theorem signed_frequency_ratio {s : ℕ → ℝ} {R : ℕ → Positive} {ξ : ℝ}
    (hR : Tendsto (fun j => ((R j : ℕ) : ℝ)) atTop atTop)
    (hsign : ∀ j, s j = ξ * |s j|)
    (hfloor : ∀ j, (R j : ℕ) = ⌊|s j|⌋₊) :
    Tendsto (fun j => s j / ((R j : ℕ) : ℝ)) atTop (𝓝 ξ) := by
  let x (j : ℕ) := ((R j : ℕ) : ℝ)
  have hx (j : ℕ) : 0 < x j := by
    dsimp [x]
    exact Nat.cast_pos.mpr (R j).property
  have hinv : Tendsto (fun j => (x j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hsmall : Tendsto (fun j => (|s j| - x j) / x j) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hinv
    intro j
    have hp : |s j| - x j ≥ 0 := sub_nonneg.mpr (by
      dsimp [x]
      rw [hfloor]
      exact Nat.floor_le (abs_nonneg _))
    have hlt : |s j| - x j ≤ 1 := by
      have hf := Nat.lt_floor_add_one |s j|
      rw [← hfloor j] at hf
      change |s j| - ((R j : ℕ) : ℝ) ≤ 1
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (hx j).le), ← one_div]
    exact div_le_div_of_nonneg_right hlt (hx j).le
  have h := (tendsto_const_nhds (x := ξ)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add hsmall)
  simp only [add_zero, mul_one] at h
  apply h.congr
  intro j
  change ξ * (1 + (|s j| - x j) / x j) = s j / x j
  conv_rhs => rw [hsign j]
  field_simp [ne_of_gt (hx j)]
  ring

private theorem generator_frequency_ratio {g : Phase} {r b : Positive} {R : ℕ → Positive}
    {χ ψ : ResidueSpec.ModelCharacter} {s t : ℕ → ℝ} {ξ : ℝ}
    (hbr : (b : ℕ) ∣ (r : ℕ))
    (hs : IsFixedCharacterApproximation (g ^ (r : ℕ)) R χ s)
    (ht : IsFixedCharacterApproximation (g ^ (b : ℕ)) R ψ t)
    (hsign : ∀ j, s j = ξ * |s j|)
    (hfloor : ∀ j, (R j : ℕ) = ⌊|s j|⌋₊) :
    Tendsto (fun j => t j / ((R j : ℕ) : ℝ)) atTop (𝓝 (ξ * (b : ℕ) / (r : ℕ))) := by
  obtain ⟨k, hk⟩ := hbr
  have hkn : k ≠ 0 := by
    intro hz
    have : (r : ℕ) = 0 := by simpa only [hz, mul_zero] using hk
    exact (Nat.ne_of_gt r.property) this
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hkn
  have hR : Tendsto (fun j => ((R j : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs.1
  have hd := (frequency_difference hk hs ht).div_atTop hR
  have h := ((signed_frequency_ratio hR hsign hfloor).sub hd).div_const (k : ℝ)
  have hlimit : (ξ - 0) / (k : ℝ) = ξ * (b : ℕ) / (r : ℕ) := by
    have hb0 : ((b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b.property)
    have hkr : ((r : ℕ) : ℝ) = (b : ℕ) * (k : ℝ) := by exact_mod_cast hk
    rw [sub_zero, hkr]
    field_simp
  rw [hlimit] at h
  apply h.congr
  intro j
  have hx : ((R j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (R j).property)
  field_simp
  ring

theorem resetCutoff : resetCutoffStatement := by
  intro g r N χ s hexact hs hlarge
  have hreset := approximationAtFrequencyCutoffs (g ^ (r : ℕ)) N χ s hs hlarge
  obtain ⟨σ₀, ξ, hσ₀, hξ, hsign⟩ := extract_frequency_sign hlarge
  let R₀ := (frequencyCutoff ∘ s) ∘ σ₀
  have hreset₀ : IsFixedCharacterApproximation (g ^ (r : ℕ)) R₀ χ (s ∘ σ₀) :=
    approximation_reindex hreset hσ₀.tendsto_atTop EventuallyEq.rfl
  obtain ⟨σ₁, hσ₁, hdec⟩ := extractSimultaneousPowerDecisions g R₀ hreset₀.1
  let σ := σ₀ ∘ σ₁
  let R := R₀ ∘ σ₁
  have hsign' (j : ℕ) : (s ∘ σ) j = ξ * |(s ∘ σ) j| := (hsign (σ₁ j)).1
  have hfloor (j : ℕ) : (R j : ℕ) = ⌊|(s ∘ σ) j|⌋₊ :=
    frequencyCutoff_eq_floor (hsign (σ₁ j)).2
  have happrox : IsFixedCharacterApproximation (g ^ (r : ℕ)) R χ (s ∘ σ) :=
    approximation_reindex (s := σ₁) (t := s ∘ σ₀) hreset₀ hσ₁.tendsto_atTop EventuallyEq.rfl
  have hr := (decidedPower_iff_hasFixedCharacterApproximation hdec r).2 ⟨χ, s ∘ σ, happrox⟩
  obtain ⟨b, hgroup, hbr, hb⟩ := decided_generator hdec hr
  obtain ⟨data, hdata⟩ := hb
  cases data with
  | fixed ψ t w u centre =>
    have hmem : ((b : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g := by
      refine ⟨ψ, w, u, ?_⟩
      rw [zpow_natCast]
      exact hdata.2.2.1
    rw [hexact] at hmem
    exact ((show ((b : ℕ) : ℤ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt b.property))
      (Set.mem_singleton_iff.mp hmem)).elim
  | moving ψ t w d β centre marks =>
    obtain ⟨ht, ⟨hd, _⟩, hratio, hw, hrow, hcentre, hmarks⟩ := hdata
    have htR := generator_frequency_ratio hbr happrox ht hsign' hfloor
    have hd1 : Tendsto (fun j => |t j|) atTop atTop := by
      have hx (j : ℕ) : (1 : ℝ) ≤ (R j : ℕ) := by
        exact_mod_cast (show 1 ≤ (R j : ℕ) from (R j).property)
      apply tendsto_atTop_mono _ hd
      intro j
      exact div_le_self (abs_nonneg _) (one_le_pow₀ (hx j))
    refine ⟨σ, ξ, R, b, ψ, t, w, centre, marks, hσ₀.comp hσ₁, hξ,
      hsign', hfloor, happrox, hdec, hgroup, hbr, htR, ht, ⟨?_, ?_⟩,
      hratio, hw, hrow, hcentre, hmarks⟩
    · simpa using hd1
    · simpa using htR

end ComplexShiftLimits
