import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyWeakImmersion
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProperEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProjectionDirections

namespace Geo06.WhitneyWeakImmersion

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.ProjectiveData _root_.SmoothManifolds.GoodProjectionData
open Specs.Geo06.WhitneyProjectionDirections
open Specs.Geo06.WhitneyWeakImmersion

universe u v w

private theorem immersion_postcomp {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {F : Type v} {G : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Set (ModelChart n a M)} {f : M → F}
    (h : IsContDiffImmersionIntoValue ⊤ A f) (T : F ≃L[ℝ] G) :
    IsContDiffImmersionIntoValue ⊤ A (T ∘ f) := by
  refine ⟨T.continuous.comp h.1, fun p c hc hp => ?_⟩
  obtain ⟨U, hU, hpU, g, hg, heq, hinj⟩ := h.2 p c hc hp
  refine ⟨U, hU, hpU, T ∘ g, T.toContinuousLinearMap.contDiff.comp_contDiffOn hg,
    heq.fun_comp T, ?_⟩
  have hg' := ((hg.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  change Function.Injective (fderiv ℝ (T.toContinuousLinearMap ∘ g) (c p).val)
  rw [(T.toContinuousLinearMap.hasFDerivAt.comp _ hg').fderiv]
  exact T.injective.comp hinj

private noncomputable def projectionCoordinates {d : ℕ} (L : RealProjectiveSpace d) :
    ProjectionSpace L ≃L[ℝ] Euclidean d :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [SmoothManifolds.GoodProjections.projectionSpace_finrank]
    simp [Euclidean])

theorem exists_immersion : exists_immersionType.{u} := by
  intro n a M _ S
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  obtain ⟨e, he, _⟩ := WhitneyProperEmbedding.exists_proper_embedding S
  have hA := S.smoothStructure.property.1
  have he' := (WhitneyProjectionDirections.euclidean_immersion_iff_manifold
    hA le_top).mpr ⟨he.2, he.1.1⟩
  let : Nonempty (RealProjectiveSpace (2 * n)) :=
    ⟨projectiveProjection (SmoothManifolds.SphereTorus.sphereBase (2 * n))⟩
  obtain ⟨L, _, hL⟩ :=
    (WhitneyProjectionDirections.immersion_directions_dense e hA le_top he'
      (Nat.lt_succ_self _) ⊥ bot_ne_top).nonempty
  exact ⟨_, immersion_postcomp hL (projectionCoordinates L)⟩

theorem exists_mixed_immersion : exists_mixed_immersionType.{u} := by
  intro n M _ S
  let := S.hausdorff
  let := S.secondCountable
  obtain ⟨e, he, _, _, _⟩ := WhitneyProperEmbedding.exists_mixed_proper_embedding S
  let : Nonempty (RealProjectiveSpace (2 * n)) :=
    ⟨projectiveProjection (SmoothManifolds.SphereTorus.sphereBase (2 * n))⟩
  obtain ⟨L, _, hL⟩ :=
    (WhitneyProjectionDirections.mixed_immersion_directions_dense e
      S.smoothStructure.property.1 le_top he (Nat.lt_succ_self _) ⊥ bot_ne_top).nonempty
  let T := projectionCoordinates L
  exact ⟨T ∘ projectedMap L e, T.continuous.comp hL.1,
    fun c hc => immersion_postcomp (hL.2 c hc) T⟩

end Geo06.WhitneyWeakImmersion
