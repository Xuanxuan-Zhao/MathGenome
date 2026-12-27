import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.MackeyDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Mackey
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_04

namespace JointAnalysis.AN07.MackeyDual
open Mackey ExpandedFA.P1 C12DualPairSpec
open scoped Pointwise
universe u v w
variable {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜)

private theorem balImage {X Y : Type*} [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] (L : X →ₗ[𝕜] Y) {S : Set X}
    (h : Balanced 𝕜 S) : Balanced 𝕜 (L '' S) := by
  apply balanced_iff_smul_mem.mpr
  rintro a ha _ ⟨x,hx,rfl⟩
  exact ⟨a • x, h.smul_mem ha hx, map_smul L a x⟩

private theorem scalarDisk (hF : B.SeparatingLeft) (hE : B.SeparatingRight)
    (y : F) : ∃ K : Disk B, y ∈ K.val := by
  let := Module.restrictScalars ℝ 𝕜 F
  let := IsScalarTower.restrictScalars ℝ 𝕜 F
  let := DualPairTopologyValue 𝕜 F E B.flip
  have : ContinuousSMul 𝕜 F :=
    (C04_03.weakDualPair.{u,v,w,0} 𝕜 E F B hF hE).2.2.2.2.1
  let L := LinearMap.toSpanSingleton 𝕜 F y
  let S := Metric.closedBall (0 : 𝕜) 1
  have hc : Continuous L := continuous_id.smul continuous_const
  refine ⟨⟨L '' S, ⟨0, by simp [S], map_zero L⟩, ?_, balImage L balanced_closedBall_zero,
    (isCompact_closedBall _ _).image hc⟩, 1, by simp [S], ?_⟩
  · exact (convex_closedBall (0 : 𝕜) 1).linear_image (L.restrictScalars ℝ)
  · exact one_smul 𝕜 y

private theorem finiteDisk (hF : B.SeparatingLeft) (hE : B.SeparatingRight)
    (s : Finset (Disk B)) : ∃ K : Disk B, ∀ J ∈ s, J.val ⊆ K.val := by
  classical
  let := Module.restrictScalars ℝ 𝕜 F
  let := DualPairTopologyValue 𝕜 F E B.flip
  have : ContinuousAdd F :=
    (C04_03.weakDualPair.{u,v,w,0} 𝕜 E F B hF hE).2.2.2.1
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨K, _⟩ := scalarDisk B hF hE 0
    exact ⟨K, by simp⟩
  | @insert J s _ ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨j0,jc,jb,jk⟩ := J.property
    obtain ⟨k0,kc,kb,kk⟩ := K.property
    refine ⟨⟨J.val + K.val, ⟨0,j0,0,k0,zero_add _⟩, jc.add kc, jb.add kb, jk.add kk⟩, ?_⟩
    intro I hi x hx
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨x,hx,0,k0,add_zero _⟩
    · exact ⟨0,j0,x,hK I hi hx,zero_add _⟩

private theorem eval_le (K : Disk B) {y : F} (hy : y ∈ K.val) (x : E) :
    ‖B y x‖ ≤ family B K x := by
  rw [family_apply]
  exact le_ciSup (bounded B K x) (⟨y,hy⟩ : K.val)


set_option maxHeartbeats 800000 in
/-- A point dominated by the support seminorm of a compact disk belongs
to it. Separate in the topology of pointwise convergence on the full dual. -/
private theorem dominated (K : Disk B) (g : E →ₗ[𝕜] 𝕜)
    (hg : ∀ x, ‖g x‖ ≤ family B K x) : ∃ y : F, B y = g := by
  let D := E →ₗ[𝕜] 𝕜
  let P : D →ₗ[𝕜] E →ₗ[𝕜] 𝕜 := LinearMap.id
  let := Module.restrictScalars ℝ 𝕜 F
  let := IsScalarTower.restrictScalars ℝ 𝕜 F
  let : TopologicalSpace D := WeakBilin.instTopologicalSpace P
  let : IsTopologicalAddGroup D := inferInstanceAs (IsTopologicalAddGroup (WeakBilin P))
  let : ContinuousSMul 𝕜 D := inferInstanceAs (ContinuousSMul 𝕜 (WeakBilin P))
  let : ContinuousSMul ℝ D := IsScalarTower.continuousSMul 𝕜
  let : LocallyConvexSpace ℝ D := inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin P))
  let : T2Space D := (WeakBilin.isEmbedding (B := P) (fun _ _ h => h)).t2Space
  let : TopologicalSpace F := DualPairTopologyValue 𝕜 F E B.flip
  have hB : Continuous B := by
    apply WeakBilin.continuous_of_continuous_eval P
    intro x
    apply continuous_iff_le_induced.mpr
    exact (WeakModels.initial 𝕜 F E B.flip).le.trans (iInf_le _ x)
  let A : Set D := B '' K.val
  have hc : Convex ℝ A := K.property.2.1.linear_image (B.restrictScalars ℝ)
  have hb : Balanced 𝕜 A := balImage B K.property.2.2.1
  have hk : IsCompact K.val := K.property.2.2.2
  have ha : IsClosed A := (hk.image hB).isClosed
  suffices g ∈ A by
    obtain ⟨y, _, hy⟩ := this
    exact ⟨y,hy⟩
  by_contra hn
  obtain ⟨f,c,hf,hg'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hc ha hn
  have h0 : (0 : D) ∈ A := ⟨0,K.property.1,map_zero B⟩
  have hpos : 0 < c := by simpa using hf 0 h0
  have hbound := GeneralBipolar.norm_le_of_re_le_on_balanced hb f.toLinearMap hpos.le
    (fun z hz => (hf z hz).le)
  obtain ⟨x,hx⟩ := LinearMap.dualEmbedding_surjective P f
  have he (z : D) : z x = f z :=
    congrArg (fun L : StrongDual 𝕜 (WeakBilin P) => L z) hx
  have hle : family B K x ≤ c := by
    rw [family_apply]
    let : Nonempty K.val := ⟨⟨0,K.property.1⟩⟩
    apply ciSup_le
    intro y
    rw [he (B y.val)]
    exact hbound _ ⟨y.val,y.property,rfl⟩
  have hl := (hg x).trans hle
  rw [he g] at hl
  exact (hg'.trans_le ((RCLike.re_le_norm _).trans hl)).false


theorem continuous_iff : Spec.continuous_iff.{u,v,w} := by
  intro 𝕜 E F _ _ _ _ _ B hF hE
  let := tau B
  intro g
  have hp : WithSeminorms (family B) := generated B
  constructor
  · intro hg
    obtain ⟨s,C,hC,hs⟩ :=
      (C02_02.seminormCriterion hp ((normSeminorm 𝕜 𝕜).comp g)).mp hg.norm
    obtain ⟨K,hK⟩ := finiteDisk B hF hE s
    have hsup : s.sup (family B) ≤ family B K := by
      apply Finset.sup_le
      intro J hJ x
      rw [family_apply]
      let : Nonempty J.val := ⟨⟨0,J.property.1⟩⟩
      exact ciSup_le fun y => eval_le B K (hK J hJ y.property) x
    have hn : (C : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hC.ne'
    obtain ⟨y,hy⟩ := dominated B K ((C : 𝕜)⁻¹ • g) (by
      intro x
      rw [LinearMap.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hC,
        inv_mul_le_iff₀ hC]
      exact (hs x).trans (mul_le_mul_of_nonneg_left (hsup x) hC.le))
    exact ⟨(C : 𝕜) • y, by rw [map_smul, hy, smul_inv_smul₀ hn]⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨K,hK⟩ := scalarDisk B hF hE y
    apply WithSeminorms.continuous_normedSpace_rng 𝕜 hp
    refine ⟨{K},1,?_⟩
    rw [one_smul, Finset.sup_singleton]
    exact fun x => eval_le B K hK x

end JointAnalysis.AN07.MackeyDual
