import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RestrictionContinuity
import Mathlib.Tactic.Linarith

open Filter Topology

namespace FourVolumeAnalysis.AN17

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (A : X → X →L[ℝ] ℝ)
  (hm : ∀ u v : X, 0 ≤ (A v - A u) (v - u))
  (hb : ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s))
  (hh : ∀ x y z : X, Continuous fun t : ℝ => A (x + t • y) z)

include hm hb hh in
private lemma eventually_eval_lt (x z : X) (b : ℝ) (h : A x z < b) :
    ∀ᶠ y in 𝓝 x, A y z < b := by
  have htend : Tendsto (fun t : ℝ => A (x + t • z) z) (𝓝[>] 0) (𝓝 (A x z)) := by
    simpa using ((hh x z z).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htb⟩ := (hpos.and (htend.eventually (gt_mem_nhds h))).exists
  let p := x + t • z
  have hp : 0 < t * (b - A p z) := mul_pos ht (sub_pos.mpr htb)
  obtain ⟨C, hC⟩ := (hb (Metric.ball x 1) Metric.isBounded_ball).exists_norm_le
  have hc : Continuous (fun y : X => (C + ‖A p‖) * ‖y - x‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have hs : ∀ᶠ y in 𝓝 x, (C + ‖A p‖) * ‖y - x‖ < t * (b - A p z) :=
    (hc.tendsto x).eventually (gt_mem_nhds (by simpa using hp))
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one, hs] with y hy hsmall
  have hbound : (A y - A p) (y - x) < t * (b - A p z) := calc
    _ ≤ ‖(A y - A p) (y - x)‖ := le_abs_self _
    _ ≤ ‖A y - A p‖ * ‖y - x‖ := (A y - A p).le_opNorm _
    _ ≤ (C + ‖A p‖) * ‖y - x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add_left (hC _ ⟨y, hy, rfl⟩) _)
    _ < _ := hsmall
  have hmono := hm p y
  rw [show y - p = y - x - t • z from (sub_add_eq_sub_sub _ _ _),
      map_sub, map_smul, smul_eq_mul, sub_apply (A y) (A p) z] at hmono
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hmono, hbound]

include hm hb hh in
theorem continuous_restriction (ℓ : X →L[ℝ] ℝ) (L : Submodule ℝ X)
    [FiniteDimensional ℝ L] :
    Continuous fun x : X => (A x - ℓ).domRestrict L := by
  refine continuous_clm_apply.mpr fun z => ?_
  change Continuous fun x => A x z - ℓ z
  refine Continuous.sub ?_ continuous_const
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb'
    simpa using eventually_eval_lt A hm hb hh x (-z.val) (-b) (by simpa using hb')
  · exact eventually_eval_lt A hm hb hh x z

end FourVolumeAnalysis.AN17
