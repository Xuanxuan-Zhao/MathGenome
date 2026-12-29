import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_11
import Mathlib.Tactic.Linarith

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace lp
namespace FourVolumes.EQ01.Minty

theorem flux : Flux := by
  intro X _ _ _ _ A x u g hm hc hx hg hp
  have test (v : X) : 0 ≤ (A v - g) (v - u) := by
    have hv : Tendsto (fun n => A (x n) v) atTop (𝓝 (g v)) :=
      hg (NormedSpace.inclusionInDoubleDual ℝ X v)
    have ht := EReal.tendsto_coe.mpr ((hv.add (hx (A v))).sub_const (A v v))
    have hl : g v + A v u - A v v ≤ g u := by
      apply EReal.coe_le_coe_iff.mp
      refine le_trans ?_ hp
      rw [← ht.limsup_eq]
      refine limsup_le_limsup ?_
      filter_upwards with n
      apply EReal.coe_le_coe_iff.mpr
      have h := hm (x n) v
      simp only [sub_apply, map_sub] at h
      linarith
    simp only [sub_apply, map_sub]
    linarith
  have side (z : X) : g z ≤ A u z := by
    have ht : Tendsto (fun t : ℝ => A (u + t • z) z) (𝓝[>] 0) (𝓝 (A u z)) := by
      simpa using (hc u z z).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have h := test (u + t • z)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (show 0 < t from ht'))
  ext z
  exact le_antisymm (side z) (by simpa using side (-z))

theorem energy : Energy := by
  intro H _ _ y h p b c d hap hb hw he
  have ht : Tendsto (fun n => ⟪h, y n⟫) atTop (𝓝 (‖h‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hw (toDualMap ℝ H h)
  constructor
  · have hl : Tendsto (fun n => ⟪h, y n⟫ / ‖h‖) atTop (𝓝 ‖h‖) := by
      simpa [sq] using ht.div_const ‖h‖
    rw [← (EReal.tendsto_coe.mpr hl).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards with n
    apply EReal.coe_le_coe_iff.mpr
    by_cases hh : ‖h‖ = 0
    · simp [hh]
    apply (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh))).mpr
    rw [mul_comm]
    exact real_inner_le_norm _ _
  · have hl := EReal.tendsto_coe.mpr ((hb.sub ht).add_const (‖h‖ ^ 2 / 2))
    unfold Upper
    rw [show c = d - ‖h‖ ^ 2 + ‖h‖ ^ 2 / 2 by linarith, ← hl.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards with n
    apply EReal.coe_le_coe_iff.mpr
    have hn := sq_nonneg ‖h - y n‖
    rw [norm_sub_sq_real] at hn
    linarith [hap n]

theorem ortho : Ortho := by
  intro H _ _ _ e ho
  have hw : WeakLimit e 0 := by
    intro f
    rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have ht := (ho.inner_products_summable ((toDual ℝ H).symm f)).tendsto_atTop_zero
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, real_inner_comm ((toDual ℝ H).symm f),
      toDual_symm_apply] using ht.sqrt
  have hone (n : ℕ) : toDual ℝ H (e n) (e n) = 1 := by
    rw [toDual_apply_apply, real_inner_self_eq_norm_sq, ho.1 n, one_pow]
  refine ⟨hw, ?_, hone, ?_⟩
  · intro F
    simpa using hw (F.comp (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap)
  · intro ht
    simp only [hone] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem witness : Witness := by
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  exact ⟨b, b.orthonormal, ortho b b.orthonormal⟩

end FourVolumes.EQ01.Minty
