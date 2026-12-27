import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BilinearBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_02
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

namespace JointAnalysis.AN07.BilinearBound

variable {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G]

-- Approach the seminorm from above, so no division by a kernel value occurs.
private lemma scale (p s : Seminorm 𝕜 E) (C : ℝ)
    (h : ∀ x, p x < 1 → s x ≤ C) (x : E) : s x ≤ p x * C := by
  have ht : Tendsto (fun t : ℝ => t * C) (𝓝[>] (p x)) (𝓝 (p x * C)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const).continuousAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (hx : p x < t)
  have ht' := (apply_nonneg p x).trans_lt hx
  have hn : ‖(t : 𝕜)⁻¹‖ = t⁻¹ := by
    rw [norm_inv, RCLike.norm_ofReal, abs_of_pos ht']
  have hs := h ((t : 𝕜)⁻¹ • x) (by
    rw [map_smul_eq_mul, hn, inv_mul_lt_iff₀ ht', mul_one]
    exact hx)
  rwa [map_smul_eq_mul, hn, inv_mul_le_iff₀ ht'] at hs

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

private lemma unitBall {I : Type*} {a : I → Seminorm 𝕜 E} (ha : WithSeminorms a)
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ x, p x < 1 → x ∈ U := by
  obtain ⟨⟨s, ε⟩, hε, hs⟩ := ha.hasBasis_zero_ball.mem_iff.mp hU
  change 0 < ε at hε
  let c : ℝ≥0 := ⟨ε⁻¹, (inv_pos.mpr hε).le⟩
  let := ha.isTopologicalAddGroup
  have hc : Continuous (s.sup a : Seminorm 𝕜 E) :=
    Seminorm.continuous_finsetSup fun i _ => ha.continuous_seminorm i
  refine ⟨c • s.sup a, hc.const_smul c, fun x hx => hs ?_⟩
  change ε⁻¹ * (s.sup a) x < 1 at hx
  rw [inv_mul_lt_iff₀ hε, mul_one] at hx
  exact (s.sup a).mem_ball_zero.mpr hx

private lemma productBound {I J : Type*} {a : I → Seminorm 𝕜 E} {d : J → Seminorm 𝕜 F}
    (ha : WithSeminorms a) (hd : WithSeminorms d)
    (b : E →ₗ[𝕜] F →ₗ[𝕜] G) (hb : Continuous (fun z : E × F => b z.1 z.2))
    (r : Seminorm 𝕜 G) (hr : Continuous r) :
    ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F), Continuous p ∧ Continuous q ∧
      ∀ x y, r (b x y) ≤ p x * q y := by
  have h : {z : E × F | r (b z.1 z.2) < 1} ∈ 𝓝 ((0 : E), (0 : F)) :=
    (hr.comp hb).continuousAt (Iio_mem_nhds (by simp))
  rw [nhds_prod_eq] at h
  obtain ⟨U, hu, V, hv, huv⟩ := mem_prod_iff.mp h
  obtain ⟨p, hp, hU⟩ := unitBall ha hu
  obtain ⟨q, hq, hV⟩ := unitBall hd hv
  refine ⟨p, q, hp, hq, fun x y => scale p (r.comp (b.flip y)) (q y) ?_ x⟩
  intro u hpu
  have hy := scale q (r.comp (b u)) 1 (fun v hv' =>
    le_of_lt (show r (b u v) < 1 from @huv (u,v) ⟨hU u hpu, hV v hv'⟩)) y
  rw [mul_one] at hy
  exact hy

theorem criterion : BilinearBoundSpec.Criterion := by
  intro 𝕜 E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF hG b
  obtain ⟨ha, _⟩ := C02_01.converse 𝕜 E hE
  obtain ⟨hd, _⟩ := C02_01.converse 𝕜 F hF
  obtain ⟨hg, _⟩ := C02_01.converse 𝕜 G hG
  refine ⟨productBound ha hd b, ?_⟩
  intro h
  let := hE.1.1
  let := hF.1.1
  rw [continuous_iff_continuousAt]
  intro z
  apply (hg.tendsto_nhds _ _).mpr
  intro r ε hε
  obtain ⟨p, q, hp, hq, H⟩ := h r.1 r.2
  let m := fun w : E × F =>
    p (w.1 - z.1) * q z.2 + p z.1 * q (w.2 - z.2) +
    p (w.1 - z.1) * q (w.2 - z.2)
  have hm : Continuous m := by
    unfold m
    fun_prop
  have hz : m z < ε := by simpa [m] using hε
  filter_upwards [hm.continuousAt (Iio_mem_nhds hz)] with w hw
  apply lt_of_le_of_lt _ (show m w < ε from hw)
  have he : b w.1 w.2 - b z.1 z.2 =
      b (w.1 - z.1) z.2 + b z.1 (w.2 - z.2) + b (w.1 - z.1) (w.2 - z.2) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  change r.1 (b w.1 w.2 - b z.1 z.2) ≤ _
  rw [he]
  exact (map_add_le_add r.1 _ _).trans (add_le_add
    ((map_add_le_add r.1 _ _).trans (add_le_add (H _ _) (H _ _))) (H _ _))

private lemma singleBound {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    (hm : Monotone p) (a : Seminorm 𝕜 E) (ha : Continuous a) :
    ∃ i : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, a x ≤ C * p i x := by
  obtain ⟨s, C, hC, hs⟩ := (C02_02.seminormCriterion hp a).mp ha
  have hle : s.sup p ≤ p (s.sup id) := Finset.sup_le fun i hi =>
    hm (Finset.le_sup (f := id) hi)
  exact ⟨_, C, hC, fun x => (hs x).trans (mul_le_mul_of_nonneg_left (hle x) hC.le)⟩

theorem increasingBound : BilinearBoundSpec.IncreasingBound := by
  intro 𝕜 E F G _ _ _ _ _ _ _ _ _ _ p q hp hq hmp hmq b hb r hr
  obtain ⟨a, d, ha, hd, H⟩ := productBound hp hq b hb r hr
  obtain ⟨i, A, hA, hi⟩ := singleBound hp hmp a ha
  obtain ⟨j, B, hB, hj⟩ := singleBound hq hmq d hd
  refine ⟨i, j, A * B, mul_pos hA hB, fun x y => (H x y).trans ?_⟩
  exact (mul_le_mul (hi x) (hj y) (apply_nonneg d y)
    (mul_nonneg hA.le (apply_nonneg (p i) x))).trans_eq (by ring)

end JointAnalysis.AN07.BilinearBound
