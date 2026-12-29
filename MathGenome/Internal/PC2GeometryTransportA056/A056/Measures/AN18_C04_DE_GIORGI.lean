import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_DE_GIORGI
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ReducedGraphs
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFluxRadialTest
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RectifiableData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.DiameterLimit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterSurface
open MeasureTheory Set Metric
open scoped RealInnerProductSpace InnerProductSpace
namespace A056
open private BallFlux.outward from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFluxRadialTest

private lemma green {n : ℕ} {Ω s : Set (E n)} (ho : IsOpen Ω)
    (hs : HasLocallyFinitePerimeter Ω s) {μ : Measure Ω} {ν : Ω → E n}
    (hp : IsOutwardPolar s μ ν)
    (ha : ∀ᵐ x ∂μ, ν x = reducedNormal μ ν x.val)
    (he : μ.map Subtype.val = (H (n-1 : ℕ)).restrict (reducedBoundary μ ν))
    (X) (hX : IsBVTest Ω X) :
    (∫ x in s, divergence X x ∂euclideanVolume n) =
      ∫ x in reducedBoundary μ ν, ⟪X x, reducedNormal μ ν x⟫ ∂H (n-1 : ℕ) := by
  rw [← BallFlux.outward ho hs hp hX, ← he,
    (MeasurableEmbedding.subtype_coe ho.measurableSet).integral_map]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [hx]

private lemma zeroSpace (Q : G 1 0) : planeSubspace Q = ⊥ := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le bot_le
  rw [planeSubspace,Q.property.2]
  exact Nat.zero_le _

private lemma perpOne (e : E 1) (he : ‖e‖ = 1) :
    (planeSubspace (HasApproxTangent.zeroPlane 1) : Set (E 1)) =
      {z | ⟪z,e⟫ = 0} := by
  have hn : e ≠ 0 := by intro h; simp [h] at he
  have hd := (ℝ ∙ e).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn,finrank_euclideanSpace_fin] at hd
  have hb : (⊥ : Submodule ℝ (E 1)) = (ℝ ∙ e)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_le bot_le
    omega
  rw [zeroSpace,hb]
  ext z
  exact Submodule.mem_orthogonal_singleton_iff_inner_left

theorem deGiorgi_conditional : perimeterSurfaceSpec → deGiorgiSpec := by
  intro surface n hn Ω s ho hs μ ν hp
  by_cases h : 2 ≤ n
  · obtain ⟨ha,_,_,he,ht⟩ := surface h ho hs hp
    exact ⟨(reducedGraphs h ho hs hp).1, ht, he,
      green ho hs hp (ha.mono fun _ hx => hx.2) he⟩
  have h1 : n = 1 := by have := hn.out; omega
  subst n
  have := ho.locallyCompactSpace
  have : IsLocallyFiniteMeasure μ := by
    obtain ⟨_,_,D,_,rfl,_⟩ := hp
    exact D.variation_radon.2.1
  obtain ⟨hc,_,hb,_⟩ := bvJumps ho hs hp
  have hat (x : Ω) (hx : x ∈ μ.support) : μ {x} = 1 := by
    calc
      _ = Measure.count.restrict μ.support {x} := congrArg (fun m : Measure Ω => m {x}) hc
      _ = 1 := by rw [Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_self_of_subset_left (singleton_subset_iff.mpr hx),Measure.count_singleton]
  have hcs : μ.support.Countable := by
    apply (Measure.countable_meas_level_set_pos (μ := μ) measurable_id).mono
    intro x hx
    change 0 < μ {x}
    simp [hat x hx]
  have hcb : (reducedBoundary μ ν).Countable := by
    rw [hb]
    exact hcs.image Subtype.val
  have he : μ.map Subtype.val = (H (1-1 : ℕ)).restrict (reducedBoundary μ ν) := by
    rw [hb, Nat.sub_self, Nat.cast_zero, H_zero]
    ext A hA
    rw [Measure.map_apply measurable_subtype_coe hA, Measure.restrict_apply hA,
      ← image_preimage_inter, Measure.count_injective_image Subtype.val_injective]
    exact (congrArg (fun m : Measure Ω => m (Subtype.val ⁻¹' A)) hc).trans
      (Measure.restrict_apply (measurable_subtype_coe hA))
  refine ⟨?_,?_,he,green ho hs hp ?_ he⟩
  · obtain ⟨f,hf⟩ := (hcb.insert 0).exists_eq_range (insert_nonempty _ _)
    refine ⟨fun _ => univ, fun i _ => f i, fun i => ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩,?_⟩
    rw [sdiff_eq_empty.mpr, measure_empty]
    intro x hx
    have hx' : x ∈ insert 0 (reducedBoundary μ ν) := Or.inr hx
    rw [hf] at hx'
    obtain ⟨i,rfl⟩ := hx'
    exact mem_iUnion.mpr ⟨i,0,mem_univ _,rfl⟩
  · filter_upwards [ae_restrict_mem hcb.measurableSet] with x hx
    rw [hb] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨r,hr,hi⟩ := Jumps.isolated hc y
    refine ⟨HasApproxTangent.zeroPlane 1,hasApproxTangent_isolated hr ?_,perpOne _ ?_,?_⟩
    · rw [hb]
      apply Subset.antisymm
      · rintro _ ⟨⟨z,hz,rfl⟩,hzr⟩
        exact congrArg Subtype.val (hi z hzr hz)
      · exact singleton_subset_iff.mpr ⟨⟨y,hy,rfl⟩,mem_ball_self hr⟩
    · rw [(Jumps.normal hp hat y hy).2]
      exact Jumps.atomNorm hp y (by simp [hat y hy])
    · intro Q _
      apply Subtype.ext
      rw [plane_projection Q,plane_projection (HasApproxTangent.zeroPlane 1),zeroSpace Q,zeroSpace]
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact (Jumps.normal hp hat x hx).2.symm

end A056

theorem _root_.«A056».«deGiorgi» : _root_.«A056».«deGiorgiSpec» :=
  @_root_.«A056».«deGiorgi_conditional» (@_root_.«A056».«perimeterSurface»)
