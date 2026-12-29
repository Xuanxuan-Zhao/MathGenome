import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C01_UNIQUENESS
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set Real
open scoped Topology ENNReal
namespace JointExpansions.AN15

private theorem smallPos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h :=
  self_mem_nhdsWithin

private theorem scalarLittle {f g : ℝ → ℝ} (hg : PositiveComparison g)
    (ht : Tendsto (fun h => f h / g h) (𝓝[>] 0) (𝓝 0)) :
    UniformLittleO (fun h (_ : Unit) => f h) g := by
  refine ⟨hg, ?_⟩
  have hl := (ENNReal.continuous_ofReal.tendsto _).comp ht.norm
  rw [norm_zero, ENNReal.ofReal_zero] at hl
  apply hl.congr'
  filter_upwards [hg] with h hh
  simp [uniformNorm, norm_div, Real.norm_eq_abs, abs_of_pos hh, ENNReal.ofReal_div_of_pos hh]

theorem powerLogLittleO (a b c d : ℝ) (hab : a < b ∨ (a = b ∧ d < c)) :
    UniformLittleO (fun h (_ : Unit) => h ^ b * |log h| ^ d)
      (fun h => h ^ a * |log h| ^ c) := by
  have hl : Tendsto (fun h => |log h|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hp := hl.eventually (eventually_gt_atTop 0)
  apply scalarLittle
  · filter_upwards [smallPos, hp] with h hh ht
    exact mul_pos (rpow_pos_of_pos hh _) (rpow_pos_of_pos ht _)
  have lim : Tendsto (fun h : ℝ => |log h| ^ (d-c) / h ^ (a-b)) (𝓝[>] 0) (𝓝 0) := by
    rcases hab with h | ⟨rfl,h⟩
    · exact (isLittleO_abs_log_rpow_rpow_nhdsGT_zero _ (sub_neg.mpr h)).tendsto_div_nhds_zero
    · simpa [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp hl
  apply lim.congr'
  filter_upwards [smallPos, hp] with h hh ht
  rw [rpow_sub ht, rpow_sub hh, div_div_div_comm]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

theorem powerLogScale (a c : ℕ → ℝ)
    (hs : ∀ j, a j < a (j+1) ∨ (a j = a (j+1) ∧ c (j+1) < c j)) :
    IsScale (fun j h => h ^ a j * |log h| ^ c j) :=
  fun j => powerLogLittleO _ _ _ _ (hs j)

theorem exponentialFlat (A β : ℝ) (ha : 0 < A) (hb : 0 < β) (m : ℝ) (_hm : 0 ≤ m) :
    Tendsto (fun h : ℝ => h ^ (-m) * exp (-A / h ^ β)) (𝓝[>] 0) (𝓝 0) := by
  apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m / β) A ha).comp
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hb))).congr'
  filter_upwards [smallPos] with h hh
  dsimp
  rw [← rpow_mul hh.le, neg_mul, mul_div_cancel₀ _ hb.ne', rpow_neg hh.le β, div_eq_mul_inv]

theorem exponentialExpansion (A β : ℝ) (ha : 0 < A) (hb : 0 < β) :
    HasExpansion (fun h (_ : Unit) => exp (-A / h ^ β))
      (fun _ _ => (0 : ℝ)) (fun j h => h ^ j) := by
  refine ⟨?_, by simp [uniformNorm], ?_⟩
  · simpa using powerLogScale (fun j => (j : ℝ)) (fun _ => 0)
      (fun j => Or.inl (Nat.cast_lt.mpr (Nat.lt_succ_self j)))
  intro N
  simp only [smul_zero, Finset.sum_const_zero, sub_zero]
  apply scalarLittle
  · filter_upwards [smallPos] with h hh
    exact pow_pos hh _
  apply (exponentialFlat A β ha hb N (Nat.cast_nonneg _)).congr'
  filter_upwards [smallPos] with h hh
  rw [rpow_neg hh.le, rpow_natCast]
  simp only [div_eq_inv_mul]

theorem ratioPointwise (p : ℝ) (hp : p ∈ Ioc 0 1) :
    Tendsto (fun h => h / (h+p)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [Pi.div_def] using ht.div (ht.add_const p) (by simpa using hp.1.ne')

theorem ratioSup (h : ℝ) (hh : 0 < h) :
    uniformNorm (fun p : Ioc (0 : ℝ) 1 => h / (h+p.val)) = 1 := by
  apply le_antisymm
  · apply iSup_le
    intro p
    have hp := p.property.1
    have hs := add_pos hh hp
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hh hs), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hs).mpr (le_add_of_nonneg_right hp.le))
  have ht : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_const_nhds (x := h) |>.div (ht.const_add h) (by simpa using hh.ne')).norm
  rw [add_zero, div_self hh.ne', norm_one, ENNReal.ofReal_one] at hl
  apply le_of_tendsto hl
  filter_upwards [smallPos, Icc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp hp'
  exact le_iSup (fun q : Ioc (0 : ℝ) 1 => ENNReal.ofReal ‖h / (h+q.val)‖) ⟨p,hp,hp'.2⟩

theorem ratioNotUniform :
    ¬ Tendsto (fun h : ℝ => uniformNorm (fun p : Ioc (0 : ℝ) 1 => h / (h+p.val)))
      (𝓝[>] 0) (𝓝 0) := by
  intro ht
  exact zero_ne_one (tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    (smallPos.mono fun h hh => ratioSup h hh))

theorem ratioRestricted (p₀ : ℝ) (hp : 0 < p₀) :
    (∀ h : ℝ, 0 < h → uniformNorm (fun p : Ici p₀ => h / (h+p.val)) ≤
      ENNReal.ofReal (h / p₀)) ∧
    Tendsto (fun h : ℝ => uniformNorm (fun p : Ici p₀ => h / (h+p.val)))
      (𝓝[>] 0) (𝓝 0) := by
  have bound (h : ℝ) (hh : 0 < h) :
      uniformNorm (fun p : Ici p₀ => h / (h+p.val)) ≤ ENNReal.ofReal (h / p₀) := by
    apply iSup_le
    intro p
    have hs : p₀ ≤ h + p.val := le_trans p.property (le_add_of_nonneg_left hh.le)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hh (hp.trans_le hs))]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hh.le hp hs)
  refine ⟨bound, ?_⟩
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (ENNReal.continuous_ofReal.tendsto _).comp (ht.div_const p₀)
  rw [zero_div, ENNReal.ofReal_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) (smallPos.mono bound)

end JointExpansions.AN15
