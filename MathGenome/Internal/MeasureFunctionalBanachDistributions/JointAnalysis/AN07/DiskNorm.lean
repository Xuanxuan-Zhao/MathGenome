import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DiskNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03

open ExpandedFA.P1 Set Filter
open scoped Pointwise Topology

namespace JointAnalysis.AN07.DiskNorm

private theorem radial {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {D : Set E}
    (ha : AbsolutelyConvex 𝕜 D) (h0 : (0 : E) ∈ D)
    {x : E} (hx : x ∈ Submodule.span 𝕜 D) : ∃ t : ℝ, 0 < t ∧ x ∈ t • D := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
  | zero => exact ⟨1, one_pos, by simpa using h0⟩
  | add x y _ _ ix iy =>
    obtain ⟨s, hs, hx⟩ := ix
    obtain ⟨t, ht, hy⟩ := iy
    exact ⟨s+t, add_pos hs ht, by rw [ha.2.add_smul hs.le ht.le]; exact add_mem_add hx hy⟩
  | smul a x _ ix =>
    obtain ⟨s, _, y, hy, rfl⟩ := ix
    change ∃ t : ℝ, 0 < t ∧ a • s • y ∈ t • D
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
    let b := a * (s : 𝕜)
    have ht : 0 < ‖b‖ + 1 := by positivity
    refine ⟨_, ht, ha.1.smul_mono (a := b) ?_ ⟨y, hy, rfl⟩⟩
    rw [Real.norm_eq_abs, abs_of_pos ht]
    exact le_add_of_nonneg_right zero_le_one

private theorem continuous_inclusion {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hw : WithSeminorms (fun q : {q : Seminorm 𝕜 E // Continuous q} => q.val))
    (D : Set E) (f : F →ₗ[𝕜] E)
    (bound : ∀ q : Seminorm 𝕜 E, Continuous q → ∀ x : F,
      q (f x) ≤ ‖x‖ * sSup (q '' D)) : Continuous f := by
  apply hw.continuous_of_continuous_comp f
  intro q
  apply Seminorm.continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  have ht : Tendsto (fun x : F => ‖x‖ * sSup (q.val '' D)) (𝓝 0) (𝓝 0) := by
    simpa [Pi.mul_def] using (continuous_norm |>.mul continuous_const :
      Continuous (fun x : F => ‖x‖ * sSup (q.val '' D))).tendsto 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun x => apply_nonneg _ _) (bound q.val q.property)

theorem compactDisk : DiskNormSpec.CompactDisk := by
  intro 𝕜 E _ _ _ _ _ _ _ h D hn hc ha
  let := h.1.1
  let := h.1.2
  let : ContinuousSMul ℝ (Submodule.span 𝕜 D) := IsScalarTower.continuousSMul 𝕜
  let S := Submodule.span 𝕜 D
  let B : Set S := Subtype.val ⁻¹' D
  have h0 : (0 : E) ∈ D := ha.1.zero_mem hn
  have hb : AbsolutelyConvex 𝕜 B :=
    ⟨balanced_iff_smul_mem.mpr fun _ hr _ hx => ha.1.smul_mem hr hx,
      ha.2.linear_preimage (S.subtype.restrictScalars ℝ)⟩
  have hab : Absorbing B := by
    intro x
    obtain ⟨r, hr, y, hy, he⟩ := radial ha h0 x.property
    exact ⟨r, hr, ⟨y, Submodule.subset_span hy⟩, hy, Subtype.ext he⟩
  obtain ⟨hu, ⟨p, hp⟩, _⟩ := C02_01.algebraicGauge 𝕜 S B hb hab
  have hg (x : S) : gauge B x = gauge D (x : E) := by
    simp only [gauge_def', B, mem_preimage, Submodule.coe_smul_of_tower]
  have hball (x : S) : gauge D (x : E) ≤ 1 ↔ (x : E) ∈ D := by
    rw [← hg]
    have hcl : IsClosed B := hc.isClosed.preimage continuous_subtype_val
    exact ⟨fun hx => hcl.closure_subset (mem_closure_of_gauge_le_one hb.2 hu.zero_mem hu hx),
      fun hx => gauge_le_one_of_mem (show x ∈ B from hx)⟩
  have bound (q : Seminorm 𝕜 E) (hq : Continuous q) (x : S) :
      q (x : E) ≤ gauge D (x : E) * sSup (q '' D) := by
    rw [← hg]
    have hm : x ∈ ⋂ r : ℝ, ⋂ (_ : gauge B x < r), r • B := by
      rw [← setOfPred_gauge_le_eq hb.2 hu.zero_mem hu (gauge_nonneg _)]
      exact le_refl (gauge B x)
    have ht : Tendsto id (𝓝[>] (gauge B x)) (𝓝 (gauge B x)) := nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (ht.mul tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := lt_of_le_of_lt (gauge_nonneg _) hr
    obtain ⟨y, hy, he⟩ := mem_iInter₂.mp hm r hr
    change q (x : E) ≤ r * _
    rw [← he, Submodule.coe_smul_of_tower, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hr']
    exact mul_le_mul_of_nonneg_left (le_csSup (hc.image hq).bddAbove ⟨y, hy, rfl⟩) hr'.le
  refine ⟨hab, hball, bound, ?_⟩
  obtain ⟨hw, _, hsep⟩ := C02_01.converse 𝕜 E h
  have he (x : S) : gauge D (x : E) = p x := (hg x).symm.trans (hp x).symm
  let : Norm S := ⟨fun x => gauge D (x : E)⟩
  have core : NormedSpace.Core 𝕜 S := {
    norm_nonneg := fun x => gauge_nonneg _
    norm_smul := fun a x => gauge_smul ha.1 a (x : E)
    norm_triangle := fun x y => by
      change gauge D ((x+y : S) : E) ≤ gauge D (x : E) + gauge D (y : E)
      simp only [he]
      exact map_add_le_add p x y
    norm_eq_zero_iff := fun x => by
      change gauge D (x : E) = 0 ↔ x = 0
      constructor
      · intro hx
        apply Subtype.ext
        change (x : E) = 0
        by_contra hnz
        obtain ⟨q, hq⟩ := hsep x hnz
        have hle := bound q.val q.property x
        rw [hx, zero_mul] at hle
        exact hq (le_antisymm hle (apply_nonneg _ _))
      · rintro rfl
        rw [he, map_zero] }
  refine ⟨core, ?_⟩
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
  let : NormedSpace 𝕜 S := NormedSpace.ofCore core
  exact continuous_inclusion hw D S.subtype bound

end JointAnalysis.AN07.DiskNorm
