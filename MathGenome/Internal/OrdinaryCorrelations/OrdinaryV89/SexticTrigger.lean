import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticTrigger
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticDyadicWeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLargeInverseCoefficient

namespace OrdinaryV89.SexticTrigger

open SexticDyadicWeights.Spec SexticInverseSeriesSpec
open LocalUniformity.Eisenstein
open Filter
open scoped Topology

private theorem scale_bounds {N : ℕ} (hN : 20 ≤ N) {l : ℤ} (hl : l ∈ retained N) :
    Real.exp ((N : ℝ) / 5) ≤ scale l ∧ scale l ≤ Real.exp (6 * N) := by
  have hN' : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  change Real.exp ((N : ℝ) / 4) / 2 ≤ scale l ∧ scale l ≤ 2 * Real.exp (5 * N) at hl
  constructor
  · refine le_trans ?_ hl.1
    rw [le_div_iff₀ (by norm_num), mul_comm, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num),
      ← Real.exp_add, Real.exp_le_exp]
    linarith
  · refine hl.2.trans ?_
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add, Real.exp_le_exp]
    linarith

private theorem count_and_tail_bound (C T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ N : ℕ in atTop,
      C * N * Real.exp (-(5 / 10 ^ 6 : ℝ) * N) + T * Real.exp (-(N : ℝ) / 3) ≤
        Real.exp (-(4 / 10 ^ 6 : ℝ) * N) := by
  let a : ℝ := 1 / 10 ^ 6
  have ha : 0 < a := by norm_num [a]
  have harg : Tendsto (fun N : ℕ => a * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun N : ℕ => Real.exp (-(a * (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_zero, one_mul] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp harg
  have hLin : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-(a * (N : ℝ)))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp harg).const_mul a⁻¹
    simpa [Function.comp_def, mul_assoc, ha.ne', ← mul_assoc a⁻¹ a] using h
  have hlim : Tendsto (fun N : ℕ => (C * N + T) * Real.exp (-(a * N))) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, mul_zero, add_zero] using
      (hLin.const_mul C).add (hExp.const_mul T)
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with N hN
  change (C * N + T) * Real.exp (-(a * N)) < 1 at hN
  have hfactor : Real.exp (-(a * N)) * Real.exp (-(4 / 10 ^ 6 : ℝ) * N) =
      Real.exp (-(5 / 10 ^ 6 : ℝ) * N) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hdecay : Real.exp (-(N : ℝ) / 3) ≤ Real.exp (-(5 / 10 ^ 6 : ℝ) * N) :=
    Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  calc
    _ ≤ (C * N + T) * Real.exp (-(5 / 10 ^ 6 : ℝ) * N) := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdecay hT)
    _ ≤ _ := by
      rw [← hfactor, ← mul_assoc]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hN.le (Real.exp_pos (-(4 / 10 ^ 6 : ℝ) * N)).le

private theorem coefficient_bound {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k N : ℕ) (hf : (retained N).Finite) (b : ℝ)
    (hb : ∀ l ∈ retained N, ‖piece ψ v k l‖ ≤ b) :
    ‖mobiusCoefficient ψ v k‖ ≤ (Nat.card (retained N) : ℝ) * b +
      ∑' l : ↥((retained N)ᶜ), ∑' I : StarredIdeal ψ, ‖atom ψ v k l.val I‖ := by
  classical
  obtain ⟨habs, hsum⟩ := SexticDyadicWeights.decomposition ψ v k
  obtain ⟨hrow, hrows⟩ := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp habs
  have hpiece (l : ℤ) : ‖piece ψ v k l‖ ≤ ∑' I : StarredIdeal ψ, ‖atom ψ v k l I‖ :=
    norm_tsum_le_tsum_norm (hrow l)
  have hnorm : Summable fun l => ‖piece ψ v k l‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpiece hrows
  have htail :
      ‖∑' l : ↥((retained N)ᶜ), piece ψ v k l.val‖ ≤
        ∑' l : ↥((retained N)ᶜ), ∑' I : StarredIdeal ψ, ‖atom ψ v k l.val I‖ :=
    (norm_tsum_le_tsum_norm (hnorm.subtype _)).trans
      ((hnorm.subtype _).tsum_le_tsum (fun l => hpiece l.val) (hrows.subtype _))
  have hsplit :
      (∑ l ∈ hf.toFinset, piece ψ v k l) +
        (∑' l : ↥((retained N)ᶜ), piece ψ v k l.val) = mobiusCoefficient ψ v k := by
    let e : {l : ℤ // l ∉ hf.toFinset} ≃ ↥((retained N)ᶜ) :=
      Equiv.subtypeEquivRight fun _ => not_congr hf.mem_toFinset
    have he : (∑' l : {l : ℤ // l ∉ hf.toFinset}, piece ψ v k l.val) =
        ∑' l : ↥((retained N)ᶜ), piece ψ v k l.val :=
      e.tsum_eq (fun l => piece ψ v k l.val)
    rw [← he, ← hsum.tsum_eq]
    exact hsum.summable.sum_add_tsum_subtype_compl hf.toFinset
  rw [← hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ htail)
  calc
    _ ≤ ∑ l ∈ hf.toFinset, ‖piece ψ v k l‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ hf.toFinset, b :=
      Finset.sum_le_sum fun l hl => hb l (hf.mem_toFinset.mp hl)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_card_finite_toFinset hf]

theorem trigger : SexticTriggerSpec.triggerStatement := by
  classical
  choose bounds hpositive hderiv using SexticDyadicWeights.weight_bound_retained
  obtain ⟨m₀, hm₀, hLarge⟩ := SexticLargeInverseCoefficient.largeInverseCoefficient
  refine ⟨bounds, hpositive, m₀, hm₀, ?_⟩
  intro m hm q hq ψ v hψ hnonexceptional hheight hfailure
  obtain ⟨N₁, hN₁⟩ := hLarge m hm ψ v hψ hnonexceptional hheight hfailure
  obtain ⟨C, _, hcount⟩ := SexticDyadicWeights.retainedCount
  obtain ⟨T, hT, N₂, hN₂⟩ := SexticDyadicWeights.tail
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (count_and_tail_bound C T hT.le)
  refine ⟨max 20 (max N₁ (max N₂ N₃)), fun N hN => ?_⟩
  have h20 : 20 ≤ N := by omega
  obtain ⟨k, hk, hk', hcoeff⟩ := hN₁ N (by omega)
  obtain ⟨hf, hcard⟩ := hcount N (by omega)
  let b := Real.exp (-(5 / 10 ^ 6 : ℝ) * N)
  have hb : 0 < b := Real.exp_pos _
  have hpiece : ∃ l ∈ retained N, b ≤ ‖piece ψ v k l‖ := by
    by_contra! h
    have hTotal := coefficient_bound ψ v k N hf b (fun l hl => (h l hl).le)
    have htail := hN₂ N (by omega) k hk hk' ψ v
    have hcount' := mul_le_mul_of_nonneg_right hcard hb.le
    exact hcoeff.not_ge (hTotal.trans ((add_le_add hcount' htail).trans (hN₃ N (by omega))))
  obtain ⟨l, hl, hsmall⟩ := hpiece
  obtain ⟨hlo, hhi⟩ := scale_bounds h20 hl
  have hscale : 0 < scale l := (Real.exp_pos _).trans_le hlo
  have hWeighted :
      scale l * b ≤ ‖∑' I : StarredIdeal ψ, twist ψ v I *
        (weight (scale l) k ((idealNorm I.val : ℝ) / scale l) : ℂ)‖ := by
    rw [SexticDyadicWeights.piece_property ψ v k l, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hscale.le] at hsmall
    exact (le_inv_mul_iff₀ hscale).mp hsmall
  have hW := SexticDyadicWeights.weight_property.1 (scale l) k
  exact ⟨k, l, hk, hk', hl, hlo, hhi, hW.1, hW.2,
    fun j i hi x => hderiv j N (by omega) l hl k i hi x, hWeighted⟩

end OrdinaryV89.SexticTrigger
