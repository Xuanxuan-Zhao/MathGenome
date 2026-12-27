import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.OptimalFactor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open MeasureTheory
open scoped ENNReal
namespace JointAnalysis.AN08.Pietsch
open Summing NormingSet
open Spec (BallIndex Target)
universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {Z : Type u} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private theorem assemble (f : BallIndex 𝕜 Y → Z →L[𝕜] 𝕜) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ φ, ‖f φ‖ ≤ c) :
    ∃ U : Z →L[𝕜] Target 𝕜 Y, ‖U‖ ≤ c ∧ ∀ z φ, U z φ = f φ z := by
  have hb (z : Z) (φ : BallIndex 𝕜 Y) : ‖f φ z‖ ≤ c * ‖z‖ :=
    ((f φ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hf φ) (norm_nonneg z))
  let A : Z →ₗ[𝕜] Target 𝕜 Y :=
    { toFun := fun z => ⟨fun φ => f φ z, memℓp_infty ⟨c * ‖z‖, Set.forall_mem_range.mpr (hb z)⟩⟩
      map_add' := fun x y => lp.ext (funext fun φ => map_add (f φ) x y)
      map_smul' := fun a x => lp.ext (funext fun φ => map_smul (f φ) a x) }
  have ha (z : Z) : ‖A z‖ ≤ c * ‖z‖ :=
    lp.norm_le_of_forall_le (mul_nonneg hc (norm_nonneg z)) (hb z)
  exact ⟨A.mkContinuous c ha, LinearMap.mkContinuous_norm_le _ hc ha, fun _ _ => rfl⟩

theorem evaluationIsometry : Spec.evaluationIsometry.{v} := by
  intro 𝕜 Y _ _ _
  obtain ⟨U, hU, he⟩ := assemble (fun φ : BallIndex 𝕜 Y => φ.val) zero_le_one
    (fun φ => φ.property)
  refine ⟨⟨U.toLinearMap, ?_⟩, he⟩
  intro y
  change ‖U y‖ = ‖y‖
  refine le_antisymm ((U.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hU)) ?_
  obtain ⟨f,hf,hy⟩ := exists_dual_vector'' 𝕜 y
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (U y) ⟨f,hf⟩
  rw [he] at h
  change ‖f y‖ ≤ _ at h
  rwa [hy, RCLike.norm_ofReal, abs_norm] at h

theorem closureFactor : Spec.closureFactor.{u,v} := by
  intro 𝕜 _ _ X Y _ _ _ _ _ _ K _ _ T p μ ht h
  exact optimalFactor K T μ ht h

theorem measureExists : Spec.measureExists.{u,v} := by
  intro 𝕜 _ X Y _ _ _ _ _ _ K _ _ T p hk hp ht
  exact optimalMeasure hk hp ht

theorem lowerBound : Spec.lowerBound.{u,v,w} := by
  intro 𝕜 _ _ X Y _ _ _ _ _ _ T i p hp K _ _ _ _ _ μ _ _
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  intro V U he
  let j := ContinuousMap.toLp (E := 𝕜) (ENNReal.ofReal p) μ 𝕜
  obtain ⟨hj,h1⟩ := toLp_summing 𝕜 μ hp
  have hb := comp_bound hp hj V U
  have hc : ‖U‖ * piNorm p j * ‖V‖ ∈ constants p T := by
    refine ⟨hb.1, fun m a => ?_⟩
    have heq : listNorm p (T ∘ a) = listNorm p (U.comp (j.comp V) ∘ a) := by
      simp only [listNorm, Function.comp_apply, ContinuousLinearMap.comp_apply, j, he,
        LinearIsometry.norm_map]
    rw [heq]
    exact hb.2 m a
  have ht : AbsolutelySumming p T := ⟨_, hc⟩
  exact ⟨ht, ((isLeast_piNorm p T ht).2 hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) h1) (norm_nonneg _))⟩

private theorem extendCoordinates (E : Submodule 𝕜 Z) (A : E →L[𝕜] Y)
    (i : Y →ₗᵢ[𝕜] Target 𝕜 Y) (hi : ∀ y φ, i y φ = φ.val y) :
    ∃ U : Z →L[𝕜] Target 𝕜 Y, ‖U‖ ≤ ‖A‖ ∧ ∀ z : E, U z = i (A z) := by
  choose f he hn using fun φ : BallIndex 𝕜 Y =>
    AN07.C04_01.normExtension 𝕜 Z E (φ.val.comp A)
  have hb (φ : BallIndex 𝕜 Y) : ‖f φ‖ ≤ ‖A‖ := by
    rw [hn]
    exact (φ.val.opNorm_comp_le A).trans (mul_le_of_le_one_left (norm_nonneg _) φ.property)
  obtain ⟨U,hU,hu⟩ := assemble f (norm_nonneg A) hb
  refine ⟨U,hU,fun z => lp.ext (funext fun φ => ?_)⟩
  rw [hu, hi, he]
  rfl

theorem attained : Spec.attained.{u,v} := by
  intro 𝕜 _ _ X Y _ _ _ _ _ _ K _ _ T p μ i hi ht h
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.1.2.1
  let : IsProbabilityMeasure μ := h.2.2.2.1
  let : μ.Regular := h.2.2.2.2.1
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal h.2.1⟩
  let j := ContinuousMap.toLp (E := 𝕜) (ENNReal.ofReal p) μ 𝕜
  let F := j.toLinearMap.comp (evaluation K)
  let E := (LinearMap.range F).topologicalClosure
  obtain ⟨A,hA,ha⟩ := optimalFactor K T μ ht h
  obtain ⟨U,hU,hu⟩ := extendCoordinates E A i hi
  have hv (x : X) : ‖evaluation K x‖ ≤ 1 * ‖x‖ := by rw [one_mul, norm_evaluation K h.1]
  let V := (evaluation K).mkContinuous 1 hv
  have hV : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one hv
  have he (x : X) : U (j (V x)) = i (T x) :=
    (hu ⟨F x, (LinearMap.range F).le_topologicalClosure ⟨x,rfl⟩⟩).trans (congrArg i (ha x))
  refine ⟨V,U,fun _ => rfl,he,le_antisymm ?_ (lowerBound T i h.2.1 K μ V U he).2⟩
  exact (mul_le_of_le_one_right (norm_nonneg U) hV).trans (hU.trans hA.le)

private theorem projectExtension {Z : Type u} [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]
    (E : Submodule 𝕜 Z) (hc : IsClosed (E : Set Z)) (A : E →L[𝕜] Y) :
    ∃ U : Z →L[𝕜] Y, ‖U‖ = ‖A‖ ∧ ∀ z : E, U z = A z := by
  let : CompleteSpace E := hc.completeSpace_coe
  let U := A.comp E.orthogonalProjectionOnto
  have he (z : E) : U z = A z := by
    simp only [U, ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  refine ⟨U,le_antisymm ((A.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg A) E.orthogonalProjectionOnto_norm_le)) ?_,he⟩
  exact A.opNorm_le_bound (norm_nonneg U) fun z => by rw [← he]; exact U.le_opNorm z

theorem hilbertFactor : Spec.hilbertFactor.{u,v} := by
  intro 𝕜 _ _ X Y _ _ _ _ _ _ K _ _ T μ ht h
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.1.2.1
  let : IsProbabilityMeasure μ := h.2.2.2.1
  have hh := optimalFactor K T μ ht h
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  let P (q : ℝ≥0∞) [Fact (1 ≤ q)] : Prop :=
    let G := (ContinuousMap.toLp (E := 𝕜) q μ 𝕜).toLinearMap.comp (evaluation K)
    let E := (LinearMap.range G).topologicalClosure
    ∃ A : E →L[𝕜] Y, ‖A‖ = piNorm 2 T ∧
      ∀ x : X, A ⟨G x, (LinearMap.range G).le_topologicalClosure ⟨x,rfl⟩⟩ = T x
  have aux : ∀ [Fact (1 ≤ ENNReal.ofReal 2)], P (ENNReal.ofReal 2) := by intro; exact hh
  rw [h2] at aux
  have hproj : P 2 := aux
  let F := (ContinuousMap.toLp (E := 𝕜) 2 μ 𝕜).toLinearMap.comp (evaluation K)
  obtain ⟨A,hA,ha⟩ := hproj
  obtain ⟨U,hU,hu⟩ := projectExtension (LinearMap.range F).topologicalClosure
    (LinearMap.range F).isClosed_topologicalClosure A
  exact ⟨U,hU.trans hA,fun x =>
    (hu ⟨F x, (LinearMap.range F).le_topologicalClosure ⟨x,rfl⟩⟩).trans (ha x)⟩

end JointAnalysis.AN08.Pietsch
