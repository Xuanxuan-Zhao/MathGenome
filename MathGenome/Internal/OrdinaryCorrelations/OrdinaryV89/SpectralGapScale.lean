import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralGapScale
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TranslatedWindows
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSelect
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TranslatedWindows
open Filter Set
open scoped Topology Classical

namespace OrdinaryV89.SpectralGapScale

open LocalUniformity LocalUniformity.SpGapsSpec

-- These helpers are independent of the companion's prime estimates.
open private uniform_estimate gram_scaled eventual_band primeBand_eq deleted_card_le
  logPower_inv_bound signed_dyadic_selection from
    MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSelect


private theorem retained_positions {n : ℕ} {C N T r : ℝ} {z : Fin n → ℝ}
    {E : Finset (Record n)} (h : IsRetainedList C N T r z E) :
    GapsSpec.Positions C⁻¹ C N ⌈C * r⌉₊ z := by
  obtain ⟨_, _, _, _, _, _, _, hz, hocc, _, _⟩ := h
  refine ⟨fun v => ?_, fun y => ?_⟩
  · simpa only [div_eq_mul_inv, mul_comm N] using hz v
  · have hsub : (Finset.univ.filter fun v => z v ∈ Ico y (y + 1)) ⊆
        (Finset.univ.filter fun v => y ≤ z v ∧ z v ≤ y + 1) := by
      intro v hv
      obtain ⟨hv, hy, hz⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv, hy, hz.le⟩
    have hm : (unitOccupancy z y : ℝ) ≤ ⌈C * r⌉₊ :=
      (hocc y).trans (Nat.le_ceil _)
    exact (Finset.card_le_card hsub).trans (Nat.cast_le.mp hm)

theorem small_gap_fraction_conditional.{u}
    (smallGaps : TranslatedWindowsSpec.smallGapsStatement) :
    SpectralGapScaleSpec.smallGapFractionStatement.{u} := by
  intro D Cg _ hCg
  let a : ℝ := SpScaleSpec.a0 D
  let A : ℝ := SpScaleSpec.A1 D
  let K : ℝ := SpScaleSpec.K0 D
  have hAeq : A = 100 + 10 * a := by simp [A, a, SpScaleSpec.A1]
  have hKeq : K = a + 2 * A + 20 := by simp [K, a, A, SpScaleSpec.K0]
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hA : 100 ≤ A := by linarith
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hCgpos : 0 < Cg := one_pos.trans_le hCg
  have hΔ : 0 < delta0 := by norm_num [delta0, rho0]
  obtain ⟨C, hC, hG⟩ := smallGaps A Cg⁻¹ Cg 1 hA (inv_pos.mpr hCgpos)
    ((inv_le_one_of_one_le₀ hCg).trans hCg) zero_le_one
  let Good (X Y : ℝ) : Prop :=
    ∀ (left right : Bool) (m M : ℕ) (x : Fin m → ℝ) (β ε : ℝ),
      GapsSpec.Positions Cg⁻¹ Cg X M x → X ^ (-(1 : ℝ)) ≤ ε → ε ≤ 1 →
      (GapsSpec.gapCount x (GramSpec.primeBand Y left right) β (ε / X) : ℝ) ≤
        C * ((GramSpec.primeBand Y left right).card : ℝ) ^ 2 *
          (M * m * Real.log X ^ (-2 * A) + (ε / X) * (m : ℝ) ^ 2 * Real.log X ^ (2 * A))
  -- The small-gap premise uses the real scale filter. The rectangle estimate
  -- lets us apply it to families indexed by an arbitrary filter.
  obtain ⟨R, η, hη, huniform⟩ :=
    uniform_estimate delta0 A (by linarith) Good hG
  let q := Cg ^ 2 + 1
  have hq : 1 ≤ q := by dsimp [q]; linarith [sq_nonneg Cg]
  refine ⟨C * q, mul_pos hC (one_pos.trans_le hq), ?_⟩
  intro ι l N T r n z E hN hGram hgeom
  have hscaled := gram_scaled hN hGram
  have hT := eventual_band hN (show 0 ≤ A by linarith) hΔ
    (hgeom.mono fun _ h => h.2.2.1) hscaled
  have hS_top := Real.tendsto_log_atTop.comp hN
  constructor
  · change Tendsto (fun i => Real.log (N i) ^ (a + 1 - 2 * A) +
        ((n i : ℝ) / N i) * Real.log (N i) ^ (a + 2 * A - K)) l (𝓝 0)
    rw [show a + 1 - 2 * A = -(2 * A - a - 1) by ring,
        show a + 2 * A - K = -(20 : ℝ) by linarith]
    have h₁ := (tendsto_rpow_neg_atTop (show 0 < 2 * A - a - 1 by linarith)).comp hS_top
    have h₂ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 20 by norm_num)).comp hS_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_apply, mul_zero, add_zero] using h₁.add (h₂.const_mul Cg))
      ?_ ?_
    · filter_upwards [hgeom] with i hi
      have := Real.log_pos hi.2.1
      have := one_pos.trans hi.2.1
      positivity
    · filter_upwards [hgeom] with i hi
      obtain ⟨_, hNi, _, _, _, _, hn, _, _, _, _⟩ := hi
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (one_pos.trans hNi)).2 hn)
        (Real.rpow_nonneg (Real.log_pos hNi).le _)) _
  · filter_upwards [hgeom, hN.eventually (logPower_inv_bound K hK),
      hN.eventually_ge_atTop R, hT, hscaled.eventually (gt_mem_nhds hη),
      hS_top.eventually_ge_atTop 1] with i hi hcut hR hTi herr hS
    intro F hFE hF c
    have hpos := retained_positions hi
    obtain ⟨_, hNi, _, _, hr, hrS, _, _, _, hE, _⟩ := hi
    let S := Real.log (N i)
    have hSpos : 0 < S := Real.log_pos hNi
    have hNpos : 0 < N i := one_pos.trans hNi
    let M := ⌈Cg * r i⌉₊
    have hM : (M : ℝ) ≤ q * S := calc
      (M : ℝ) ≤ Cg * r i + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ Cg * (Cg * S) + S := add_le_add (mul_le_mul_of_nonneg_left hrS hCgpos.le) hS
      _ = q * S := by dsimp [q]; ring
    have hcount := huniform (N i) (T i) hR hTi herr.le true false (n i) M (z i)
      (-c / N i) (S ^ (-K)) hpos hcut.1 hcut.2
    rw [← primeBand_eq] at hcount
    have hinj := deleted_card_le (z := z i) (hFE.trans hE) hNpos c (S ^ (-K))
    let P : ℝ := primeCount (T i)
    let err := S ^ (a + 1 - 2 * A) + ((n i : ℝ) / N i) * S ^ (a + 2 * A - K)
    have herr₀ : 0 ≤ err := by dsimp [err]; positivity
    have hm₁ : S ^ (a + 1 - 2 * A) * S ^ (-a) = S * S ^ (-2 * A) := calc
      _ = S ^ ((1 : ℝ) + -2 * A) := by rw [← Real.rpow_add hSpos]; congr 1; ring
      _ = _ := by rw [Real.rpow_add hSpos, Real.rpow_one]
    have hm₂ : S ^ (a + 2 * A - K) * S ^ (-a) = S ^ (-K) * S ^ (2 * A) := by
      rw [← Real.rpow_add hSpos, ← Real.rpow_add hSpos]
      congr 1
      ring
    change S ^ (-a) * (n i : ℝ) * P ^ 2 ≤ (F.card : ℝ) at hF
    change _ ≤ C * q * err * (F.card : ℝ)
    calc
      _ ≤ (GapsSpec.gapCount (z i) (SpGapsSpec.primeBand (T i)) (-c / N i) (S ^ (-K) / N i) : ℝ) :=
        Nat.cast_le.mpr hinj
      _ ≤ C * P ^ 2 * (M * (n i : ℝ) * S ^ (-2 * A) +
            (S ^ (-K) / N i) * (n i : ℝ) ^ 2 * S ^ (2 * A)) := hcount
      _ ≤ C * P ^ 2 * ((q * S) * (n i : ℝ) * S ^ (-2 * A) +
            q * ((S ^ (-K) / N i) * (n i : ℝ) ^ 2 * S ^ (2 * A))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · gcongr
        · exact le_mul_of_one_le_left (by positivity) hq
      _ = C * q * err * (S ^ (-a) * (n i : ℝ) * P ^ 2) := by
        dsimp [err]
        rw [add_mul]
        calc
          _ = C * q * (S * S ^ (-2 * A) + ((n i : ℝ) / N i) *
              (S ^ (-K) * S ^ (2 * A))) * ((n i : ℝ) * P ^ 2) := by ring
          _ = _ := by rw [← hm₁, ← hm₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)

theorem select_scale_conditional.{u}
    (smallGaps : TranslatedWindowsSpec.smallGapsStatement) :
    SpectralGapScaleSpec.selectScaleStatement.{u} := by
  intro D Cg C₀ hD hCg hC₀
  obtain ⟨C₁, _, hfrac⟩ := small_gap_fraction_conditional.{u} smallGaps D Cg hD hCg
  let C := Cg + C₀
  let Q := C * Cg
  let K : ℝ := SpScaleSpec.K0 D
  have hC : 1 ≤ C := hCg.trans (le_add_of_nonneg_right hC₀)
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hC hCg
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let B := 2 * ((Real.log Q + 1 + K) / Real.log 2 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C, (2 * B)⁻¹, one_pos.trans_le hC, by positivity, ?_⟩
  intro ι l N T r n z E hN hGram hgeom
  obtain ⟨hlimit, hbound⟩ := hfrac l N T r n z E hN hGram hgeom
  have hcutoff := hN.eventually (logPower_inv_bound K hK)
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hN)
  have hhalf := (hlimit.const_mul C₁).eventually (gt_mem_nhds (show C₁ * 0 < 1 / 2 by norm_num))
  filter_upwards [hbound, hgeom, hcutoff, hlog.eventually_ge_atTop 1, hhalf]
    with i hi hg hd hl hhalf'
  intro F hFE hF c hc
  obtain ⟨_, hNi, _, _, hr, hrS, _, _, _, _, hgap⟩ := hg
  let S := Real.log (N i)
  let d := smallGapCutoff D (N i)
  change 1 ≤ Real.log S at hl
  have hS : 0 < S := Real.log_pos hNi
  have hdpos : 0 < d := Real.rpow_pos_of_pos hS _
  have hR : 1 ≤ C * r i := one_le_mul_of_one_le_of_one_le hC hr
  have hRpos : 0 < C * r i := one_pos.trans_le hR
  have hdR : d ≤ C * r i := hd.2.trans hR
  -- The dyadic range from d to C*r needs O(log S) bins per sign.
  have hbins : 2 * (Real.logb 2 (C * r i / d) + 1) ≤ B * Real.log S := by
    have hlogR := Real.log_le_log hRpos (calc
      C * r i ≤ C * (Cg * S) := mul_le_mul_of_nonneg_left hrS (one_pos.trans_le hC).le
      _ = Q * S := by dsimp [Q]; ring)
    rw [Real.log_mul (one_pos.trans_le hQ).ne' hS.ne'] at hlogR
    have hlogd : Real.log d = -K * Real.log S := Real.log_rpow hS _
    rw [Real.logb, Real.log_div hRpos.ne' hdpos.ne', hlogd]
    have hupper : Real.log (C * r i) - -K * Real.log S ≤
        (Real.log Q + 1 + K) * Real.log S := by
      nlinarith only [hlogR, mul_nonneg hlogQ (sub_nonneg.mpr hl)]
    dsimp [B]
    calc
      _ ≤ 2 * (((Real.log Q + 1 + K) * Real.log S) / Real.log 2 + Real.log S) := by
        gcongr
      _ = _ := by ring
  have hdeleted : ((F.filter fun e => |gap (N i) (z i) e - c| ≤ d).card : ℝ) ≤
      (F.card : ℝ) / 2 := by
    refine (hi F hFE hF c).trans ?_
    convert mul_le_mul_of_nonneg_right hhalf'.le (Nat.cast_nonneg (α := ℝ) F.card) using 1
    ring
  have hdiff (e : Record (n i)) (he : e ∈ F) : |gap (N i) (z i) e - c| ≤ C * r i := calc
    _ ≤ |gap (N i) (z i) e| + |c| := abs_sub _ _
    _ ≤ Cg * r i + C₀ * r i := add_le_add (hgap e (hFE he)) hc
    _ = C * r i := by dsimp [C]; ring
  obtain ⟨ε, U, G, hε, hUlo, hUhi, hGF, hG, hcard⟩ :=
    signed_dyadic_selection F (fun e => gap (N i) (z i) e - c)
      hdpos hdR (mul_pos hB (one_pos.trans_le hl)) hbins hdiff hdeleted
  have hc' : |c| ≤ C * r i :=
    hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hCg))
      (one_pos.trans_le hr).le)
  refine ⟨ε, U, G, ⟨hc', hε, by linarith, hUhi⟩, hGF, hG, ?_⟩
  change (F.card : ℝ) / (2 * (B * Real.log S)) ≤ _ at hcard
  refine (le_of_eq ?_).trans hcard
  change (2 * B)⁻¹ / Real.log S * (F.card : ℝ) =
    (F.card : ℝ) / (2 * (B * Real.log S))
  have hlogpos : 0 < Real.log S := one_pos.trans_le hl
  field_simp

end OrdinaryV89.SpectralGapScale

universe v8_closure_2a534236370a860a_u0
theorem _root_.«OrdinaryV89».«SpectralGapScale».«select_scale» : _root_.«OrdinaryV89».«SpectralGapScaleSpec».«selectScaleStatement».{v8_closure_2a534236370a860a_u0} :=
  @_root_.«OrdinaryV89».«SpectralGapScale».«select_scale_conditional».{v8_closure_2a534236370a860a_u0} (@_root_.«OrdinaryV89».«TranslatedWindows».«small_gaps»)
theorem _root_.«OrdinaryV89».«SpectralGapScale».«small_gap_fraction» : _root_.«OrdinaryV89».«SpectralGapScaleSpec».«smallGapFractionStatement».{v8_closure_2a534236370a860a_u0} :=
  @_root_.«OrdinaryV89».«SpectralGapScale».«small_gap_fraction_conditional».{v8_closure_2a534236370a860a_u0} (@_root_.«OrdinaryV89».«TranslatedWindows».«small_gaps»)
