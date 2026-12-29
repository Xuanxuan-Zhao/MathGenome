import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C01_SCALE
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter
open scoped Topology ENNReal

namespace JointExpansions.AN15

universe u v

theorem richardsonDataError :
  ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ℓ : ℝ} (_ : 0 < α) (_ : 1 < ℓ)
    (x y x' y' : E) (δf δc : ℝ),
    ‖x' - x‖ ≤ δf → ‖y' - y‖ ≤ δc →
    ‖(ℓ ^ α - 1)⁻¹ • (ℓ ^ α • x' - y') -
      (ℓ ^ α - 1)⁻¹ • (ℓ ^ α • x - y)‖ ≤ (ℓ ^ α * δf + δc) / (ℓ ^ α - 1) := by
  intro E _ _ α ℓ hα hℓ x y x' y' δf δc hf hc
  have hd := sub_pos.mpr (Real.one_lt_rpow hℓ hα)
  have hw := Real.rpow_pos_of_pos (zero_lt_one.trans hℓ) α
  rw [← smul_sub, show ℓ ^ α • x' - y' - (ℓ ^ α • x - y) =
      ℓ ^ α • (x' - x) - (y' - y) by rw [smul_sub]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hd).le
  refine (norm_sub_le ..).trans (add_le_add ?_ hc)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  exact mul_le_mul_of_nonneg_left hf hw.le

theorem richardsonRemainder :
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → P → E) (A₀ a : P → E) {α β ℓ C : ℝ}
    (_ : 0 < α) (_ : 0 < β) (_ : 1 < ℓ) (_ : 0 ≤ C),
    (∀ᶠ h in 𝓝[>] (0 : ℝ), uniformNorm (fun p => A h p - (A₀ p + h ^ α • a p)) ≤
      ENNReal.ofReal (C * h ^ (α + β))) →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), uniformNorm
      (fun p => (ℓ ^ α - 1)⁻¹ • (ℓ ^ α • A (h / ℓ) p - A h p) - A₀ p) ≤
      ENNReal.ofReal (C * (1 + ℓ ^ (-β)) / (ℓ ^ α - 1) * h ^ (α + β)) := by
  intro P E _ _ A A₀ a α β ℓ C hα _ hℓ hC hA
  have hl := zero_lt_one.trans hℓ
  have hw := Real.rpow_pos_of_pos hl α
  have hd := sub_pos.mpr (Real.one_lt_rpow hℓ hα)
  have ht : Tendsto (fun h : ℝ => h / ℓ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.div_const ℓ :
        Tendsto (fun h : ℝ => h / ℓ) (𝓝 0) (𝓝 (0 / ℓ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact div_pos hh hl
  filter_upwards [self_mem_nhdsWithin, hA, ht.eventually hA] with h (hh : 0 < h) hc hf
  apply iSup_le
  intro p
  have point {t : ℝ} (hp : 0 < t)
      (hb : uniformNorm (fun q => A t q - (A₀ q + t ^ α • a q)) ≤
        ENNReal.ofReal (C * t ^ (α + β))) :
      ‖A t p - (A₀ p + t ^ α • a p)‖ ≤ C * t ^ (α + β) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_pos_of_pos hp _).le)).mp
    exact (le_iSup (fun q => ENNReal.ofReal ‖A t q - (A₀ q + t ^ α • a q)‖) p).trans hb
  have bound := richardsonDataError hα hℓ _ _ _ _ _ _ (point (div_pos hh hl) hf) (point hh hc)
  have cancel : (ℓ ^ α - 1)⁻¹ •
      (ℓ ^ α • (A₀ p + (h / ℓ) ^ α • a p) - (A₀ p + h ^ α • a p)) = A₀ p := by
    rw [smul_add, smul_smul, Real.div_rpow hh.le hl.le, mul_div_cancel₀ _ hw.ne',
      add_sub_add_right_eq_sub,  show ℓ ^ α • A₀ p - A₀ p = (ℓ ^ α - 1) • A₀ p by rw [sub_smul, one_smul], inv_smul_smul₀ hd.ne']
  rw [cancel] at bound
  apply ENNReal.ofReal_le_ofReal
  refine bound.trans_eq ?_
  rw [Real.div_rpow hh.le hl.le, Real.rpow_add hl α β, Real.rpow_neg hl.le]
  have hb := Real.rpow_pos_of_pos hl β
  field_simp
  <;> ring

theorem richardsonCancellation :
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → P → E) (A₀ a : P → E) {α β ℓ : ℝ}
    (_ : 0 < α) (_ : 0 < β) (_ : 1 < ℓ),
    UniformBigO (fun h p => A h p - (A₀ p + h ^ α • a p)) (fun h => h ^ (α + β)) →
    UniformBigO (fun h p => (ℓ ^ α - 1)⁻¹ • (ℓ ^ α • A (h / ℓ) p - A h p) - A₀ p)
      (fun h => h ^ (α + β)) := by
  intro P E _ _ A A₀ a α β ℓ hα hβ hℓ hA
  obtain ⟨hp, C, hC, hb⟩ := hA
  refine ⟨hp, _, ?_, richardsonRemainder A A₀ a hα hβ hℓ hC.le hb⟩
  exact div_pos (mul_pos hC (add_pos zero_lt_one
    (Real.rpow_pos_of_pos (zero_lt_one.trans hℓ) _))) (sub_pos.mpr (Real.one_lt_rpow hℓ hα))

end JointExpansions.AN15
