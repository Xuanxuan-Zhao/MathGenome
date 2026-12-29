import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_06
import Mathlib.Tactic.Ring

namespace FourVolumes.EQ01.C07_07
open Forms

private theorem primalEstimate {r k F G M α β : ℝ} (ha : 0 < α)
    (hr : r ≤ β⁻¹ * G) (hm : M * r ≤ M * (β⁻¹ * G))
    (hk : k ≤ α⁻¹ * (F + M * r)) :
    r + k ≤ α⁻¹ * F + (1 + M / α) * β⁻¹ * G := by
  calc
    _ ≤ β⁻¹ * G + α⁻¹ * (F + M * (β⁻¹ * G)) :=
      add_le_add hr (hk.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hm) (inv_nonneg.mpr ha.le)))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem brezzi : Spec.Brezzi := by
  intro V Q _ _ _ _ _ _ a b M α β hb hl ha hp hc f g
  have hs := C07_06.infSup b
  obtain ⟨R, hR, hn⟩ := (hs.1 β hb).mp hl
  let r : V := R g
  have hr : b r = g := hR g
  have hnr : ‖r‖ ≤ β⁻¹ * ‖g‖ := by
    rw [one_div] at hn
    exact (R.le_opNorm g).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hM (x : V) (hx : x ≠ 0) : 0 ≤ M :=
    nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (ha x x)) (norm_pos_iff.mpr hx))
      (norm_pos_iff.mpr hx)
  have residual (x : V) : ‖f - a x‖ ≤ ‖f‖ + M * ‖x‖ := by
    have hm : 0 ≤ M * ‖x‖ := by
      by_cases hx : x = 0
      · simp [hx]
      exact mul_nonneg (hM x hx) (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((a x).opNorm_le_bound hm (ha x)))
  let K := kernel b
  let : CompleteSpace K := b.isClosed_ker.completeSpace_coe
  let F := (f - a r).comp K.subtypeL
  have hF : ‖F‖ ≤ ‖f‖ + M * ‖r‖ :=
    le_trans (F.opNorm_le_bound (norm_nonneg (f - a r))
      (fun z => (f - a r).le_opNorm (z : V))) (residual r)
  obtain ⟨k, hk, hnk, huq⟩ := C07_01.lax_milgram ℝ K (restricted K a) α hp
    (fun z => hc z z.property) F
  let u := r + (k : V)
  have hu : b u = g := by
    have hz : b k = 0 := k.property
    unfold u
    rw [map_add, hr, hz, add_zero]
  have hmem : f - a u ∈ (transpose b).range := by
    rw [hs.2.2.2.1 β hb hl]
    apply (mem_annihilator _ _).mpr
    intro z hz
    have he : a k z = f z - a r z := DFunLike.congr_fun hk (⟨z,hz⟩ : K)
    change f z - a (r + (k : V)) z = 0
    rw [map_add, add_apply, he, add_sub_cancel, sub_self]
  obtain ⟨p, he⟩ := hmem
  change transpose b p = f - a u at he
  have heq : a u + transpose b p = f := by rw [he, add_sub_cancel]
  refine ⟨u, p, heq, hu, ?_, ?_, ?_⟩
  · have hm : M * ‖r‖ ≤ M * (β⁻¹ * ‖g‖) := by
      by_cases hx : r = 0
      · simp [← hr, hx]
      exact mul_le_mul_of_nonneg_left hnr (hM r hx)
    exact (norm_add_le r (k : V)).trans (primalEstimate hp hnr hm
      (hnk.trans (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hp.le))))
  · rw [← div_eq_inv_mul, le_div_iff₀ hb, mul_comm]
    exact (hl p).trans (by rw [he]; exact residual u)
  · intro v q hv hg
    have hd : v - r ∈ K := by
      change b v = g at hg
      change b (v - r) = 0
      rw [map_sub, hg, hr, sub_self]
    have hvu : v = u := by
      have hdk : (⟨v - r, hd⟩ : K) = k := by
        apply huq
        apply ContinuousLinearMap.ext
        intro z
        have hz : b z = 0 := z.property
        have hvz : a v z + b z q = f z := DFunLike.congr_fun hv (z : V)
        rw [hz, zero_apply, add_zero] at hvz
        change a (v - r) z = f z - a r z
        rw [map_sub, sub_apply, hvz]
      have hdiff : v - r = (k : V) := congrArg Subtype.val hdk
      exact (sub_eq_iff_eq_add'.mp hdiff)
    refine ⟨hvu, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    rw [hvu] at hv
    have ht : transpose b q = transpose b p := add_left_cancel (hv.trans heq.symm)
    have hle := hl (q - p)
    rw [map_sub, ht, sub_self, norm_zero] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hb) (norm_nonneg _)

end FourVolumes.EQ01.C07_07
