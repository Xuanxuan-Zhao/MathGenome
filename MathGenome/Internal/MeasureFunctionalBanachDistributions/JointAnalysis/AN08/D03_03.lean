import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NuclearQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearComposition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearCompact

noncomputable section
namespace JointAnalysis.AN08.D03_03
open AN07 NuclearQuotient Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {X Y U V : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

theorem composition (T : X →L[𝕜] Y) (h : IsNuclearMap T)
    (A : U →L[𝕜] X) (B : Y →L[𝕜] V) :
    ∃ g : IsNuclearMap (B.comp (T.comp A)),
      nuclearNorm ⟨B.comp (T.comp A), g⟩ ≤ ‖B‖ * nuclearNorm ⟨T,h⟩ * ‖A‖ := by
  have g := h.comp A B
  refine ⟨g, (((isGLB_nuclearNorm ⟨T,h⟩).mul_left (norm_nonneg B)).mul_right
    (norm_nonneg A)).2 ?_⟩
  rintro _ ⟨_, ⟨_, ⟨φ,y,hr,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨hs,hb⟩ := IsNuclearRepresentation.comp hr A B
  exact ((isGLB_nuclearNorm ⟨_,g⟩).1 ⟨_,_,hs,rfl⟩).trans hb

def component (𝕜 X Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] : IdealComponent 𝕜 X Y where
  space := LinearMap.range (J 𝕜 X Y).toLinearMap
  α T := nuclearNorm ⟨T.val, (mem_range T.val).mp T.property⟩

abbrev equiv (𝕜 X Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    (component 𝕜 X Y).space ≃ₗ[𝕜] (Domain 𝕜 X Y ⧸ LinearMap.ker (J 𝕜 X Y).toLinearMap) :=
  (J 𝕜 X Y).toLinearMap.quotKerEquivRange.symm

theorem cost_eq (T : (component 𝕜 X Y).space) :
    (component 𝕜 X Y).α T = ‖equiv 𝕜 X Y T‖ := by
  obtain ⟨q,rfl⟩ := (equiv 𝕜 X Y).symm.surjective T
  rw [LinearEquiv.apply_symm_apply]
  exact (quotient_norm q).2.choose_spec

theorem domination (T : (component 𝕜 X Y).space) :
    ‖T.val‖ ≤ (component 𝕜 X Y).α T := by
  rw [cost_eq]
  obtain ⟨q,rfl⟩ := (equiv 𝕜 X Y).symm.surjective T
  rw [LinearEquiv.apply_symm_apply]
  exact (quotient_norm q).1

theorem rankOne (f : X →L[𝕜] 𝕜) (z : Y) :
    ∃ h : f.smulRight z ∈ (component 𝕜 X Y).space,
      (component 𝕜 X Y).α ⟨f.smulRight z,h⟩ = ‖f‖ * ‖z‖ := by
  let φ := fun n : ℕ => if n = 0 then f else 0
  let y := fun _ : ℕ => z
  have hc : HasSum (fun i => ‖φ i‖ * ‖y i‖) (‖f‖ * ‖z‖) := by
    simpa [φ,y] using (hasSum_single (f := fun i => ‖φ i‖ * ‖y i‖) 0
      (fun i hi => by simp [φ,hi]))
  have hr : IsNuclearRepresentation (f.smulRight z) φ y := by
    refine ⟨hc.summable, fun x => ?_⟩
    simpa [φ,y] using (hasSum_single (f := fun i => φ i x • y i) 0
      (fun i hi => by simp [φ,hi]))
  have hn : IsNuclearMap (f.smulRight z) := ⟨φ,y,hr⟩
  have hm := (mem_range _).mpr hn
  refine ⟨hm, le_antisymm ((isGLB_nuclearNorm ⟨_,hn⟩).1 ⟨φ,y,hr,hc.tsum_eq.symm⟩) ?_⟩
  rw [← ContinuousLinearMap.norm_smulRight_apply]
  exact domination ⟨_,hm⟩

theorem laws : IsIdealComponent (component 𝕜 X Y) := by
  have : IsClosed (LinearMap.ker (J 𝕜 X Y).toLinearMap : Set (Domain 𝕜 X Y)) :=
    (J 𝕜 X Y).isClosed_ker
  refine ⟨fun T h => (mem_range T).mpr (finiteRankNuclear h), ?_, ?_, ?_, ?_, rankOne⟩
  · intro T
    rw [cost_eq]
    exact norm_nonneg _
  · intro T
    rw [cost_eq, norm_eq_zero, EmbeddingLike.map_eq_zero_iff]
  · intro S T
    rw [cost_eq, map_add, cost_eq, cost_eq]
    exact norm_add_le _ _
  · intro c T
    rw [cost_eq, map_smul, norm_smul, cost_eq]

theorem complete : IdealNormComplete (component 𝕜 X Y) := by
  intro s hs
  let e := equiv 𝕜 X Y
  have hc : CauchySeq (fun n => e (s n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub, ← cost_eq]
    exact hN m hm n hn
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e.symm q, fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hq ε hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [cost_eq, map_sub, LinearEquiv.apply_symm_apply]
  simpa only [dist_eq_norm] using hN n hn

theorem idealComp : IdealComposition (component 𝕜 X Y) (component 𝕜 U V) := by
  intro T A B
  obtain ⟨g,hg⟩ := composition T.val ((mem_range _).mp T.property) A B
  exact ⟨(mem_range _).mpr g,hg⟩

theorem nuclearIdeal : D03_03Spec.nuclearIdeal := by
  refine ⟨identification, ?_⟩
  intro K _
  refine ⟨fun E F _ _ _ _ _ _ => component K E F, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intros
    exact laws
  · intros
    exact idealComp
  · intros
    exact complete
  · intro E F _ _ _ _ _ _
    refine ⟨fun T => mem_range T, fun T => ⟨domination T, ?_, (mem_range _).mp T.property, rfl⟩⟩
    obtain ⟨u,hu⟩ := T.property
    rw [← hu]
    exact (C06_03.projectiveJ K E F u).property

end JointAnalysis.AN08.D03_03
