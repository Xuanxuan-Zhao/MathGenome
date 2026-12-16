import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.MixedMean
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CommonCentre
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.Excess
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.ModelError
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredBand
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.VaryingModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CommonCentre
open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.MixedMean

open OrdinaryV89 (A)
open OrdinaryV89.AffinePredictionSpec (AdmissibleB)
open CentredLimitsSpec (firstMean rowCorrelation rowShortNorm)
open CommonCentreSpec (prefixCubeAverage)

open private norm_mean_phase_le from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.Excess
open private scale_word from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.ModelError
open private A_nonneg A_le_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows

private theorem correlation_eq {s : ℕ} (N : ℕ) (a : Fin (s + 2) → Phase)
    (h : Fin (s + 2) → ℤ) :
    rowCorrelation (by omega) N a h =
      ExcessSpec.centeredCorrelation (s := s + 1) N a (fun i ↦ h i.succ) := by
  unfold rowCorrelation ExcessSpec.centeredCorrelation firstMean
  have hzero : (⟨0, by omega⟩ : Fin (s + 2)) = 0 := rfl
  rw [hzero]
  have hmap : Finset.univ.erase (0 : Fin (s + 2)) =
      Finset.univ.map (0 : Fin (s + 2)).succAboveEmb := by
    nth_rw 1 [Fin.univ_succAbove (s + 1) (0 : Fin (s + 2))]
    simp
  simp [hmap, Finset.prod_map]

/-- Uniform bounds justify the conditionally complete supremum over prefix scales. -/
private theorem prefix_bounds (k m N : ℕ) (hk : 2 ≤ k) (a : Phase) (t : ℝ) :
    let b := fun n ↦ a.toArithmeticSequence n - Phase.mean N a.toArithmeticSequence
    0 ≤ prefixCubeAverage k m b t N ∧ prefixCubeAverage k m b t N ≤ 2 := by
  dsimp only
  let b := fun n ↦ a.toArithmeticSequence n - Phase.mean N a.toArithmeticSequence
  have hb (n : ℕ) : ‖b n‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      change ‖(a n : ℂ)‖ + ‖Phase.mean N a.toArithmeticSequence‖ ≤ 2
      rw [Circle.norm_coe]
      linarith [norm_mean_phase_le N a])
  have hb' : OrdinaryV89.OneBounded (fun n ↦ ((1 / 2 : ℝ) : ℂ) * b n) := by
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith [hb n]
  have hA (n : ℕ) : A k m b n ≤ 2 := by
    have h := A_le_one (m := m) hk hb' n
    rw [scale_word k m (by omega) b n (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith
  change 0 ≤ prefixCubeAverage k m b t N ∧ prefixCubeAverage k m b t N ≤ 2
  simp only [prefixCubeAverage, LocalUniformity.finiteAverage, Finset.expect_eq_sum_div_card]
  let S := Finset.Icc 1 (NonzeroModelSpec.scale t N)
  change 0 ≤ (∑ n ∈ S, A k m b n) / (S.card : ℝ) ∧
    (∑ n ∈ S, A k m b n) / (S.card : ℝ) ≤ 2
  refine ⟨div_nonneg (Finset.sum_nonneg (fun n _ ↦ A_nonneg hk m b n)) (by positivity), ?_⟩
  by_cases hS : S.card = 0
  · simp [hS]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))).2
  calc
    _ ≤ ∑ _n ∈ S, (2 : ℝ) := Finset.sum_le_sum (fun n _ ↦ hA n)
    _ = _ := by simp [mul_comm]

private theorem two_mul_rowShortNorm {k : ℕ} (hk : 2 ≤ k) (N : ℕ)
    (a : Fin k → Phase) (B m : ℕ) :
    2 * rowShortNorm hk N a B m =
      prefixCubeAverage k m
        (fun n ↦ (a ⟨0, by omega⟩ n : ℂ) - firstMean hk N a)
        (4 * (B : ℝ)) N := by
  have hscale : NonzeroModelSpec.scale (4 * (B : ℝ)) N = 4 * B * N := by
    unfold NonzeroModelSpec.scale
    exact_mod_cast Nat.floor_natCast (R := ℝ) (4 * B * N)
  simp [rowShortNorm, prefixCubeAverage, LocalUniformity.finiteAverage,
    Finset.expect_eq_sum_div_card, hscale]
  ring

private theorem short_le {k : ℕ} (hk : 2 ≤ k) (a : ℕ → Fin k → Phase)
    (N : ℕ → ℕ) (ε : ℕ → ℝ)
    (hc : ∀ m : ℕ, 1 ≤ m →
      (⨆ t : {t : ℝ // 0 < t}, limsup (fun j ↦
        prefixCubeAverage k m
          (fun n ↦ (a j ⟨0, by omega⟩ n : ℂ) - firstMean hk (N j) (a j))
          t (N j)) atTop) ≤ ε m)
    (m B : ℕ) (hm : 1 ≤ m) (hB : 0 < B) {L : ℝ}
    (hL : Tendsto (fun j ↦ rowShortNorm hk (N j) (a j) B m) atTop (𝓝 L)) :
    0 ≤ 2 * L ∧ 2 * L ≤ ε m := by
  let Q := fun (t : ℝ) j ↦ prefixCubeAverage k m
    (fun n ↦ (a j ⟨0, by omega⟩ n : ℂ) - firstMean hk (N j) (a j)) t (N j)
  have hQ (t : ℝ) (j : ℕ) : 0 ≤ Q t j ∧ Q t j ≤ 2 :=
    prefix_bounds k m (N j) hk (a j ⟨0, by omega⟩) t
  let t : {t : ℝ // 0 < t} := ⟨4 * (B : ℝ), by positivity⟩
  have ht : Tendsto (Q t) atTop (𝓝 (2 * L)) :=
    (hL.const_mul 2).congr (fun j ↦ two_mul_rowShortNorm hk (N j) (a j) B m)
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun j ↦ (hQ _ j).1), ?_⟩
  rw [← ht.limsup_eq]
  refine (le_ciSup (f := fun t : {t : ℝ // 0 < t} ↦ limsup (Q t) atTop) ?_ t).trans (hc m hm)
  refine ⟨2, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun j ↦ (hQ u j).1))
    (Eventually.of_forall (fun j ↦ (hQ u j).2))

private theorem band_contradiction {k : ℕ} (ε : ℕ → ℝ)
    (he : Tendsto ε atTop (𝓝 0)) (C₁ C₂ c : ℝ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc : 0 < c)
    (L : (B : ℕ) → AdmissibleB B → ℕ → ℝ)
    (hL : ∀ B hB m, 1 ≤ m → 0 ≤ 2 * L B hB m ∧ 2 * L B hB m ≤ ε m)
    (hband : ∀ B hB m, 0 < m → 4 * m ≤ B →
      c ≤ C₁ * (4 * L B hB m + C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹)) : False := by
  let B := fun b : ℕ ↦ (2 : ℕ) ^ (b + 6)
  have hB (b : ℕ) : AdmissibleB (B b) := by
    refine ⟨?_, ⟨b + 6, rfl⟩⟩
    have hp : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
    calc
      64 = 1 * 2 ^ 6 := by decide
      _ ≤ 2 ^ b * 2 ^ 6 := Nat.mul_le_mul_right _ hp
      _ = B b := (pow_add _ _ _).symm
  have hBt : Tendsto B atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 6)
  let p : ℝ := (2 ^ k : ℝ)⁻¹
  have hp : 0 < p := by dsimp [p]; positivity
  have hcont : Continuous (fun x : ℝ ↦ x ^ p) := Real.continuous_rpow_const hp.le
  -- First let the dyadic cutoff tend to infinity at fixed word length.
  have hle (m : ℕ) (hm : 1 ≤ m) : c ≤ C₁ * (2 * ε m) ^ p := by
    have hsmall : Tendsto (fun b ↦ C₂ * (m : ℝ) / (B b : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (C₂ * (m : ℝ))).comp hBt
    have hsum : Tendsto (fun b ↦ 2 * ε m + C₂ * (m : ℝ) / (B b : ℝ))
        atTop (𝓝 (2 * ε m)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := 2 * ε m)).add hsmall
    have hlim := ((hcont.tendsto (2 * ε m)).comp hsum).const_mul C₁
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hBt.eventually (eventually_ge_atTop (4 * m))] with b hb
    have hl := hL (B b) (hB b) m hm
    refine (hband (B b) (hB b) m hm hb).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    exact Real.rpow_le_rpow (by
      have hn := hl.1
      have hd : 0 ≤ C₂ * (m : ℝ) / (B b : ℝ) := by positivity
      linarith) (by linarith [hl.2]) hp.le
  -- Now send the word length to infinity.
  have he' : Tendsto (fun m ↦ 2 * ε m) atTop (𝓝 0) := by simpa using he.const_mul 2
  have hlim' := ((hcont.tendsto 0).comp he').const_mul C₁
  rw [Real.zero_rpow hp.ne', mul_zero] at hlim'
  have hc' : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
    ((eventually_ge_atTop 1).mono (fun m hm ↦ hle m hm))
  exact hc.not_ge hc'

theorem mixed_mean_conditional (centre : CommonCentreSpec.commonCentre) :
    MixedMeanSpec.mixedMean := by
  intro r N a h hNpos hN hinj hp hd
  by_contra hex
  obtain ⟨s, e, φ, γ, μ, hφ, hγ, hμnorm, hrows, hμ, hz⟩ :=
    Excess.extract N a h hNpos hN hinj (fun i ↦ ⟨hNpos, hN, hp i, hd i⟩) hex
  let k := s + 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  let a' : ℕ → Fin k → Phase := fun j i ↦ a (φ j) (e i)
  let N' := N ∘ φ
  let h' : Fin k → ℤ := fun i ↦ h (e i) - h (e 0)
  have hinj' : Function.Injective h' := by
    intro i j hij
    apply e.injective
    apply hinj
    change h (e i) - h (e 0) = h (e j) - h (e 0) at hij
    omega
  have hzero : ∀ i : Fin k, i.val = 0 → h' i = 0 := by
    intro i hi
    have : i = 0 := Fin.ext hi
    simp [h', this]
  have hp' (i : Fin k) : Phase.PrimeConvergence (fun j ↦ a' j i) := (hrows i).2.2.1
  obtain ⟨ψ, _, M, hψ, _, hM, _, _⟩ :=
    VaryingModel.realization hk a' N' (hrows 0).1 (hrows 0).2.1 hp'
  let a'' : ℕ → Fin k → Phase := fun j ↦ a' (ψ j)
  let N'' := N' ∘ ψ
  have hrow : Phase.RowConditions N'' (fun j ↦ a'' j 0) := by
    obtain ⟨hpos, ht, hprime, D, hD⟩ := hrows 0
    exact ⟨fun j ↦ hpos (ψ j), ht.comp hψ.tendsto_atTop,
      fun p hprime' ↦ (hprime p hprime').comp hψ.tendsto_atTop, D, fun j ↦ hD (ψ j)⟩
  have hμ' : Tendsto (fun j ↦ firstMean hk (N'' j) (a'' j)) atTop (𝓝 μ) :=
    hμ.comp hψ.tendsto_atTop
  have hz' : Tendsto (fun j ↦ rowCorrelation hk (N'' j) (a'' j) h') atTop (𝓝 γ) :=
    (hz.comp hψ.tendsto_atTop).congr (fun j ↦ (correlation_eq (N'' j) (a'' j) h').symm)
  obtain ⟨hγ', hlimits⟩ := CentredLimits.centred_limits hk a'' N'' M h' μ γ
    (fun i p hprime ↦ (hp' i p hprime).comp hψ.tendsto_atTop)
    hinj' hzero hM hμ' hz' hγ
  obtain ⟨C₁, C₂, hC₁, hC₂, hband⟩ := CentredBand.band k hk
  obtain ⟨c, hc, hband⟩ := hband M μ hμnorm h' hinj' hzero (hγ' ▸ hγ)
  obtain ⟨select, hselect⟩ := ModelError.tieRule_exists
  obtain ⟨C, K, _, _, he, hcentre⟩ := centre select hselect k hk
  exact band_contradiction (k := k) _ he C₁ C₂ c hC₁ hC₂ hc
    (fun B hB m ↦ CentredSpec.shortNormMean M μ B hB m)
    (fun B hB m hm ↦ short_le hk a'' N'' _ (hcentre N'' _ hrow).2 m B hm
      (by have := hB.1; omega) (hlimits m B hm hB)) hband

theorem mixed_mean_powers_conditional (centre : CommonCentreSpec.commonCentre) :
    MixedMeanSpec.mixedMeanPowers := by
  intro r N a h e hpos ht hinj hp hd
  have hr (i : Fin r) : Phase.RowConditions N (fun j ↦ a j i ^ e i) :=
    Phase.rowConditions_zpow N (fun j ↦ a j i) (e i) ⟨hpos, ht, hp i, hd i⟩
  exact mixed_mean_conditional centre N (fun j i ↦ a j i ^ e i) h hpos ht hinj
    (fun i ↦ (hr i).2.2.1) (fun i ↦ (hr i).2.2.2)

end ShiftLimits.Mixing.MixedMean

theorem _root_.«ShiftLimits».«Mixing».«MixedMean».«mixed_mean» : _root_.«ShiftLimits».«Mixing».«MixedMeanSpec».«mixedMean» :=
  @_root_.«ShiftLimits».«Mixing».«MixedMean».«mixed_mean_conditional» (@_root_.«ShiftLimits».«Mixing».«CommonCentre».«common_centre»)
theorem _root_.«ShiftLimits».«Mixing».«MixedMean».«mixed_mean_powers» : _root_.«ShiftLimits».«Mixing».«MixedMeanSpec».«mixedMeanPowers» :=
  @_root_.«ShiftLimits».«Mixing».«MixedMean».«mixed_mean_powers_conditional» (@_root_.«ShiftLimits».«Mixing».«CommonCentre».«common_centre»)
