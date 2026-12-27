import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.MackeyDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.PolarSeminorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_01
import Batteries.Tactic.OpenPrivate

namespace JointAnalysis.AN07.C06_09
open Mackey ExpandedFA.P1 C12DualPairSpec C06_09Spec
open private scalarDisk eval_le from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.MackeyDual
universe u v w
variable {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜)

private theorem finer {ι : Type*} {p : ι → Seminorm 𝕜 E}
    (t s : TopologicalSpace E) (hgroup : @IsTopologicalAddGroup E t _)
    (hp : @WithSeminorms 𝕜 E ι _ _ _ p s)
    (hc : ∀ i, @Continuous E ℝ t _ (p i)) : t ≤ s := by
  apply continuous_id_iff_le.mp
  exact @WithSeminorms.continuous_of_continuous_comp 𝕜 𝕜 E E ι _ _ _ _ _ _ (RingHom.id 𝕜) _ p t hgroup s hp (LinearMap.id : E →ₗ[𝕜] E) hc


section Transfer
variable [t : TopologicalSpace E]

private theorem weakContinuous (L : (E →L[𝕜] 𝕜) → F)
    (hL : ∀ f, B (L f) = f.toLinearMap) :
    @Continuous _ _ (Alaoglu.Spec.weakStarTopology 𝕜 E)
      (DualPairTopologyValue 𝕜 F E B.flip) L := by
  rw [WeakModels.initial 𝕜 F E B.flip, continuous_iInf_rng]
  intro x
  rw [continuous_induced_rng]
  change @Continuous _ _ (Alaoglu.Spec.weakStarTopology 𝕜 E) _ (fun f : E →L[𝕜] 𝕜 => B (L f) x)
  simp_rw [hL]
  apply continuous_iff_le_induced.mpr
  exact (WeakModels.initial 𝕜 _ _ (topDualPairing 𝕜 E).flip).le.trans (iInf_le _ x)

private theorem represent [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [T2Space E]
    (hl : LCS 𝕜 E) (hF : B.SeparatingLeft)
    (hd : ∀ g : E →ₗ[𝕜] 𝕜, Continuous g ↔ ∃ y, B y = g)
    (p : Seminorm 𝕜 E) (hp : Continuous p) :
    ∃ K : Disk B, family B K = p := by
  let := Module.restrictScalars ℝ 𝕜 F
  let := IsScalarTower.restrictScalars ℝ 𝕜 F
  let T : F →ₗ[𝕜] (E →L[𝕜] 𝕜) :=
    { toFun := fun y => ⟨B y, (hd _).mpr ⟨y,rfl⟩⟩
      map_add' := by intro a b; ext x; exact LinearMap.congr_fun (map_add B a b) x
      map_smul' := by intro a b; ext x; exact LinearMap.congr_fun (map_smul B a b) x }
  have bij : Function.Bijective T := by
    constructor
    · intro a b hab
      apply LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hF)
      exact congrArg ContinuousLinearMap.toLinearMap hab
    · intro f
      obtain ⟨y,hy⟩ := (hd f.toLinearMap).mp f.continuous
      exact ⟨y, ContinuousLinearMap.ext fun x => LinearMap.congr_fun hy x⟩
  let L := (LinearEquiv.ofBijective T bij).symm
  have hL (f : E →L[𝕜] 𝕜) : B (L f) = f.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (L.symm_apply_apply f)
  obtain ⟨_,_,_,hk,⟨hb,hc⟩,hz,he⟩ := PolarSeminorm.diskProperties 𝕜 E hl p hp
  have bal : Balanced 𝕜 (L '' dualDisk p) := by
    apply balanced_iff_smul_mem.mpr
    rintro a ha _ ⟨f,hf,rfl⟩
    exact ⟨a • f, hb.smul_mem ha hf, map_smul L a f⟩
  let K : Disk B := ⟨L '' dualDisk p, ⟨0,hz,map_zero L⟩,
    hc.linear_image (L.toLinearMap.restrictScalars ℝ), bal,
    @IsCompact.image _ _ (Alaoglu.Spec.weakStarTopology 𝕜 E) (DualPairTopologyValue 𝕜 F E B.flip) _ _ hk (weakContinuous B L hL)⟩
  refine ⟨K, ?_⟩
  ext x
  rw [family_apply]
  let : Nonempty K.val := ⟨⟨0,K.property.1⟩⟩
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨_,f,hf,rfl⟩
    change ‖B (L f) x‖ ≤ p x
    rw [hL]
    exact hf x
  · obtain ⟨f,hf,hfx⟩ := (he x).2
    have h := le_ciSup (bounded B K x) (⟨L f,f,hf,rfl⟩ : K.val)
    change ‖B (L f) x‖ ≤ _ at h
    rw [hL] at h
    change ‖f x‖ ≤ _ at h
    rwa [hfx, RCLike.norm_ofReal, abs_of_nonneg (by simp)] at h

private theorem strongest [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [T2Space E]
    (hl : LCS 𝕜 E) (hF : B.SeparatingLeft)
    (hd : ∀ g : E →ₗ[𝕜] 𝕜, Continuous g ↔ ∃ y, B y = g) :
    tau B ≤ t := by
  have hg := generated B
  have ht := (C02_01.converse 𝕜 E hl).1
  refine finer (tau B) t (@WithSeminorms.isTopologicalAddGroup _ _ _ _ _ _ (tau B) _ hg) ht ?_
  intro q
  obtain ⟨K,hK⟩ := represent B hl hF hd q.val q.property
  rw [← hK]
  exact @WithSeminorms.continuous_seminorm _ _ _ _ _ _ (tau B) _ hg K
end Transfer

theorem extremes : Extremes.{u,v,w} := by
  intro 𝕜 E F _ _ _ _ _ B hF hE
  let := Module.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have sep : ∀ x : E, x ≠ 0 → ∃ K, family B K x ≠ 0 := by
      intro x hx
      by_contra! h
      apply hx
      apply hE x
      intro y
      obtain ⟨K,hy⟩ := scalarDisk B hF hE y
      exact norm_le_zero_iff.mp ((eval_le B K hy x).trans (h K).le)
    obtain ⟨hl,ht,_⟩ := C02_01.construction 𝕜 E _ (family B) sep
    exact ⟨ht,hl,MackeyDual.continuous_iff 𝕜 E F B hF hE⟩
  · intro t ht
    let : TopologicalSpace E := t
    obtain ⟨h₂,hl,hd⟩ := (show Compatible B t from ht)
    exact strongest B hl hF hd
  · let := DualPairTopologyValue 𝕜 E F B
    obtain ⟨ht,hc,ha,hs,_,hd,_⟩ := (C04_03.weakDualPair.{u,v,w,0} 𝕜 E F B hF hE).1
    have hn : ContinuousNeg E := by
      constructor
      have h :
        Continuous (fun x : E => (-1 : 𝕜) • x) := continuous_const.smul continuous_id
      simpa only [neg_one_smul] using h
    refine ⟨ht,⟨⟨IsTopologicalAddGroup.mk,hs⟩,hc⟩,fun g => (hd g).trans ?_⟩
    exact ⟨ExistsUnique.exists, fun ⟨y,hy⟩ => ⟨y,hy,fun z hz =>
      (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hF))
        (hz.trans hy.symm)⟩⟩
  · intro t ht
    let : TopologicalSpace E := t
    have hd := (show Compatible B t from ht).2.2
    rw [WeakModels.initial]
    exact le_iInf fun y => continuous_iff_le_induced.mp ((hd (B y)).mpr ⟨y,rfl⟩)

theorem barrelled : Barrelled.{u,v} := by
  intro 𝕜 E _ _ _ _ _ t _ hl hb
  let B := topDualPairing 𝕜 E
  have := hl.1.1
  have := hl.1.2
  apply le_antisymm
  · refine finer t (tau B) hl.1.1 (generated B) ?_
    intro K
    let p := family B K
    apply Seminorm.continuous' (r := 1)
    apply hb
    refine ⟨?_, ⟨p.balanced_closedBall_zero 1, p.convex_closedBall 0 1⟩, ?_⟩
    · have eq : p.closedBall 0 1 = ⋂ f : K.val, {x : E | ‖f.val x‖ ≤ 1} := by
        let : Nonempty K.val := ⟨⟨0,K.property.1⟩⟩
        ext x
        rw [Seminorm.mem_closedBall_zero, Set.mem_iInter, family_apply,
          ciSup_le_iff (bounded B K x)]
        rfl
      rw [eq]
      exact isClosed_iInter fun f => isClosed_le f.val.continuous.norm continuous_const
    · intro x
      exact ((p.restrictScalars ℝ).absorbent_closedBall_zero one_pos).gauge_set_nonempty
  · apply strongest B hl
    · intro f hf
      exact ContinuousLinearMap.ext hf
    · intro g
      constructor
      · intro hg
        exact ⟨⟨g,hg⟩,rfl⟩
      · rintro ⟨f,rfl⟩
        exact f.continuous

end JointAnalysis.AN07.C06_09
