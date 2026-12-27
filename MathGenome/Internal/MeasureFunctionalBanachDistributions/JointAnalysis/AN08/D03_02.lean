import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.GantmacherAdjointIdeal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.CompactIdeal
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

namespace JointAnalysis.AN08
open ExpandedFA.Compactness Filter Topology
noncomputable section
universe k x y

variable {𝕜 : Type k} [RCLike 𝕜]
  {X : Type x} {Y : Type y} {U V : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

private def component (M : Submodule 𝕜 (X →L[𝕜] Y)) : IdealComponent 𝕜 X Y :=
  ⟨M, fun T => ‖T‖⟩

private lemma componentNorm (M : Submodule 𝕜 (X →L[𝕜] Y))
    (h : finiteRank 𝕜 X Y ≤ M) : IsIdealComponent (component M) := by
  refine ⟨h, fun T => norm_nonneg T, fun T => norm_eq_zero,
    fun S T => norm_add_le S T, fun c T => norm_smul c T.val, ?_⟩
  intro f z
  refine ⟨h ?_, ContinuousLinearMap.norm_smulRight_apply f z⟩
  apply (mem_finiteRank_iff _).mpr
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span 𝕜 {z})
  rintro _ ⟨a, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨f a, rfl⟩

private lemma componentComplete (M : Submodule 𝕜 (X →L[𝕜] Y))
    (hc : IsClosed (M : Set (X →L[𝕜] Y))) : IdealNormComplete (component M) := by
  let : CompleteSpace (component M).space := hc.completeSpace_coe
  intro s hs
  have h : CauchySeq (s : ℕ → M) := by
    rw [Metric.cauchySeq_iff]
    simp only [dist_eq_norm]
    exact hs
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete h
  rw [Metric.tendsto_atTop] at hT
  simp only [dist_eq_norm] at hT
  exact ⟨T, hT⟩

private lemma componentComp (M : Submodule 𝕜 (X →L[𝕜] Y)) (N : Submodule 𝕜 (U →L[𝕜] V))
    (h : ∀ T ∈ M, ∀ (A : U →L[𝕜] X) (B : Y →L[𝕜] V), B.comp (T.comp A) ∈ N) :
    IdealComposition (component M) (component N) := by
  intro T A B
  refine ⟨h _ T.property A B, ?_⟩
  exact (B.opNorm_comp_le (T.val.comp A)).trans
    ((mul_le_mul_of_nonneg_left (T.val.opNorm_comp_le A) (norm_nonneg B)).trans_eq
      (mul_assoc _ _ _).symm)

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace U] [CompleteSpace V] in
private lemma approxComp (T : X →L[𝕜] Y) (h : T ∈ approximable 𝕜 X Y)
    (A : U →L[𝕜] X) (B : Y →L[𝕜] V) : B.comp (T.comp A) ∈ approximable 𝕜 U V := by
  have hm : Set.MapsTo (fun S : X →L[𝕜] Y => B.comp (S.comp A))
      (finiteRank 𝕜 X Y) (finiteRank 𝕜 U V) := by
    intro S hS
    have hf := (mem_finiteRank_iff S).mp hS
    apply (mem_finiteRank_iff _).mpr
    apply Submodule.finiteDimensional_of_le (S₂ := S.toLinearMap.range.map B.toLinearMap)
    rintro _ ⟨a, rfl⟩
    exact ⟨S (A a), ⟨A a, rfl⟩, rfl⟩
  exact hm.closure (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)) h

private def compactSpace (𝕜 X Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := {T | IsCompactLinearMap T.toLinearMap}
  zero_mem' := compact_zero
  add_mem' := fun hS hT => compact_add _ _ hS hT
  smul_mem' := fun c T hT => compact_smul c T.toLinearMap hT

private def weakSpace (𝕜 X Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := {T | IsWeaklyCompactOperator T}
  zero_mem' := (GantmacherAdjointIdeal.linear_space 𝕜 X Y).1
  add_mem' := (GantmacherAdjointIdeal.linear_space 𝕜 X Y).2.1 _ _
  smul_mem' := (GantmacherAdjointIdeal.linear_space 𝕜 X Y).2.2

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma finiteCompact : finiteRank 𝕜 X Y ≤ compactSpace 𝕜 X Y := by
  intro T hT
  have hf := (mem_finiteRank_iff T).mp hT
  have hi := (isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).mpr hf
  exact (compact_iff_isCompactOperator T.toLinearMap).mpr
    ((hi.comp_clm T.rangeRestrict).clm_comp T.toLinearMap.range.subtypeL)

private lemma weakSpace_iff (T : X →L[𝕜] Y) :
    T ∈ weakSpace 𝕜 X Y ↔
      IsCompact (closure (toWeakSpace 𝕜 Y '' (T '' Metric.closedBall (0 : X) 1))) := by
  rw [Set.image_image]
  exact weaklyCompact_iff_weakSpace T

private lemma compactWeak : compactSpace 𝕜 X Y ≤ weakSpace 𝕜 X Y := by
  intro T hT
  apply (weakSpace_iff T).mpr
  change IsCompact (closure (T '' Metric.closedBall (0 : X) 1)) at hT
  have hc : Continuous (toWeakSpace 𝕜 Y) := (toWeakSpaceCLM 𝕜 Y).continuous
  have : T2Space (WeakSpace 𝕜 Y) :=
    (NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 Y).t2Space
  have hi := hT.image hc
  exact hi.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono subset_closure) hi.isClosed)

omit [CompleteSpace X] in
private lemma approxCompact : approximable 𝕜 X Y ≤ compactSpace 𝕜 X Y :=
  closure_minimal (show (finiteRank 𝕜 X Y : Set (X →L[𝕜] Y)) ⊆
    (compactSpace 𝕜 X Y : Set (X →L[𝕜] Y)) from finiteCompact) compact_operators_isClosed

theorem threeIdeals : Specs.threeIdeals.{k,x,y} := by
  intro 𝕜 _
  refine ⟨fun X Y _ _ _ _ _ _ => component (approximable 𝕜 X Y),
    fun X Y _ _ _ _ _ _ => component (compactSpace 𝕜 X Y),
    fun X Y _ _ _ _ _ _ => component (weakSpace 𝕜 X Y), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intros
      exact componentNorm _ (finiteRank_le_approximable _ _ _)
    · intros
      exact componentComp _ _ approxComp
    · intros
      exact componentComplete _ (isClosed_approximable _ _ _)
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intros
      exact componentNorm _ finiteCompact
    · intros
      apply componentComp
      intro T hT A B
      exact compact_postcomp (T.comp A).toLinearMap B (compact_precomp T.toLinearMap A hT)
    · intros
      exact componentComplete _ compact_operators_isClosed
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intros
      exact componentNorm _ (finiteCompact.trans compactWeak)
    · intro X U Y V _ _ _ _ _ _ _ _ _ _ _ _
      apply componentComp
      intro T hT A B
      have ha := (GantmacherAdjointIdeal.two_sided_ideal 𝕜 X Y U T hT).2 A
      exact (GantmacherAdjointIdeal.two_sided_ideal 𝕜 U Y V (T.comp A) ha).1 B
    · intro X Y _ _ _ _ _ _
      exact componentComplete _ (GantmacherAdjointIdeal.norm_closed 𝕜 X Y)
  · intro X Y _ _ _ _ _ _
    exact ⟨rfl, fun _ => Iff.rfl, weakSpace_iff, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, approxCompact, compactWeak⟩

end
end JointAnalysis.AN08
