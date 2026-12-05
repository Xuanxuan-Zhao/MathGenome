import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyFiniteEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProperImmersionEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothProperExhaustion
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProjectionDirections
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.FiniteProperEmbedding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Geo06.WhitneyFiniteEmbedding

open Specs.Geo06.WhitneyFiniteEmbedding
open Specs.Geo06.WhitneyProjectionDirections (IsContDiffImmersionIntoValue)
open Geo06.WhitneyProjectionDirections
open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.PartitionData SmoothManifolds.FiniteRegularityData
open SmoothManifolds.GoodProjectionData SmoothManifolds.FiniteProperEmbedding
open Set Filter
open scoped Topology ContDiff

universe u

private theorem immersion_postcomp {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart n a M)}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → E} {g : E → F}
    (he : IsContDiffImmersionIntoValue ⊤ A e) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ x, Function.Injective (fderiv ℝ g x)) :
    IsContDiffImmersionIntoValue ⊤ A (g ∘ e) := by
  refine ⟨hg.continuous.comp he.1, fun p c hc hp => ?_⟩
  obtain ⟨U, hU, hpU, G, hG, heq, hD⟩ := he.2 p c hc hp
  refine ⟨U, hU, hpU, g ∘ G, hg.comp_contDiffOn hG, heq.fun_comp g, ?_⟩
  rw [fderiv_comp _ (hg.differentiable (by simp) _)
    ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp))]
  exact (hi _).comp hD

/-- Assemble the maps for the two parities, with one extra coordinate for
the exhaustion. On a band, one coordinate block is the band map as a germ. -/
private theorem assemble_bands {n q : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M)
    (hloc : CompactUniformImmersions S q) :
    ∃ ρ : M → ℝ, (∀ c : ℝ, IsCompact {x | ρ x ≤ c}) ∧
      ∃ E : M → Euclidean (Fintype.card (BlockIndex q)),
        IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val E ∧ Function.Injective E ∧
        ∀ x, E x (exhaustionIndex q) = ρ x := by
  classical
  let := S.topologicalManifold.hausdorff
  obtain ⟨ρ, hρ, hρnonneg, hsublevel, hproper⟩ :=
    Geo06.SmoothProperExhaustion.exists_smooth_exhaustion S
  have hρcont := hproper.continuous
  choose V e hV hsub he hi hD using fun j =>
    hloc (closure (bandNeighborhood ρ j))
      (isCompact_closure_bandNeighborhood ρ hρcont hsublevel j)
  have hcut (j : ℕ) : ∃ χ : M → ℝ, IsCutoff S (band ρ j) (bandNeighborhood ρ j) χ :=
    Geo06.SmoothCutoffs.exists_smooth_cutoff S (band ρ j) (bandNeighborhood ρ j)
      (isCompact_band ρ hρcont hsublevel j).isClosed
      (isOpen_Ioo.preimage hρcont) (band_subset_neighborhood ρ j)
  choose χ hχ using hcut
  have hsupp (j : ℕ) : sectionSupport (χ j) ⊆ bandNeighborhood ρ j := (hχ j).2.2.2
  let E := assembledMap ρ χ e
  have hEs : IsSmoothEuclidean S E :=
    assembledMap_smooth S ρ hρ χ e (fun j => (hχ j).1) he hsupp
  have hcoord : ∀ x, E x (exhaustionIndex q) = ρ x := assembledMap_exhaustion ρ χ e
  have hband (j : ℕ) : band ρ j ⊆ V j :=
    (band_subset_neighborhood ρ j).trans (subset_closure.trans (hsub j))
  have hgerm {j : ℕ} {p : M} (hp : p ∈ band ρ j) :
      (fun x => blockProjection (parity j) (E x)) =ᶠ[𝓝 p] e j := by
    obtain ⟨W, hW, hKW, hχW⟩ := (hχ j).2.2.1
    filter_upwards [hW.mem_nhds (hKW hp),
      (isOpen_Ioo.preimage hρcont).mem_nhds (band_subset_neighborhood ρ j hp)] with x hxW hxU
    change blockProjection (parity j) (assembledMap ρ χ e x) = e j x
    rw [blockProjection_assembledMap]
    exact parityBlock_eq ρ χ e hsupp hxU (hχW hxW)
  refine ⟨ρ, hsublevel, E, (euclidean_immersion_iff (show (1 : ℕ∞) ≤ ⊤ from le_top)).2
    ⟨hEs, ?_⟩, ?_, hcoord⟩
  · intro p c hc hpc
    obtain ⟨j, hpj⟩ := mem_some_band ρ hρnonneg p
    let P := blockProjection (q := q) (parity j)
    have hder := coordinateDerivative_congr c (fun x => P (E x)) (e j) p hpc
      ((SmoothManifolds.GoodProjections.smoothEuclidean_postcomp S E hEs P p).2
        c hc hpc) (hgerm hpj)
    rw [SmoothManifolds.GoodProjections.coordinateDerivative_postcomp c E p hpc
      ((hEs p).2 c hc hpc)] at hder
    intro v w hvw
    apply hD j c hc p hpc (hband j hpj)
    rw [← hder]
    exact congrArg P hvw
  · intro p p' hpp'
    have hlevel : ρ p = ρ p' := by
      simpa only [hcoord] using congrFun hpp' (exhaustionIndex q)
    obtain ⟨j, hpj⟩ := mem_some_band ρ hρnonneg p
    have hpj' : p' ∈ band ρ j := by
      change ρ p' ∈ Icc _ _
      rw [← hlevel]
      exact hpj
    exact hi j (hband j hpj) (hband j hpj')
      ((hgerm hpj).eq_of_nhds.symm.trans
        ((congrArg (blockProjection (parity j)) hpp').trans (hgerm hpj').eq_of_nhds))

/-- Compress all coordinates except the exhaustion coordinate. -/
private noncomputable def compressExcept {r : ℕ} (k : Fin r)
    (z : Euclidean r) : Euclidean r :=
  fun i => if i = k then z i else Real.arctan (z i)

private theorem compressExcept_smooth {r : ℕ} (k : Fin r) :
    ContDiff ℝ ∞ (compressExcept k) := by
  apply contDiff_pi.mpr
  intro i
  have hEval : ContDiff ℝ ∞ (fun z : Euclidean r => z i) :=
    (ContinuousLinearMap.proj i : Euclidean r →L[ℝ] ℝ).contDiff
  by_cases hi : i = k
  · simpa [compressExcept, hi] using hEval
  · simpa [compressExcept, hi, Function.comp_def] using Real.contDiff_arctan.comp hEval

private theorem compressExcept_injective {r : ℕ} (k : Fin r) :
    Function.Injective (compressExcept k) := by
  intro z w h
  funext i
  have hi := congrFun h i
  by_cases hik : i = k
  · simpa [compressExcept, hik] using hi
  · apply Real.arctan_injective
    simpa [compressExcept, hik] using hi

private theorem compressExcept_derivative_injective {r : ℕ} (k : Fin r) (z : Euclidean r) :
    Function.Injective (fderiv ℝ (compressExcept k) z) := by
  let D : Euclidean r →L[ℝ] Euclidean r := ContinuousLinearMap.pi fun i =>
    if i = k then ContinuousLinearMap.proj i
    else (1 / (1 + z i ^ 2)) • ContinuousLinearMap.proj i
  have hD : HasFDerivAt (compressExcept k) D z := by
    apply hasFDerivAt_pi.mpr
    intro i
    have hEval : HasFDerivAt (fun x : Euclidean r => x i)
        (ContinuousLinearMap.proj i : Euclidean r →L[ℝ] ℝ) z :=
      hasFDerivAt_apply (𝕜 := ℝ) i z
    by_cases hi : i = k
    · simpa [D, compressExcept, hi] using hEval
    · simpa [D, compressExcept, hi] using hEval.arctan
  rw [hD.fderiv]
  intro v w hvw
  funext i
  have h := congrFun hvw i
  by_cases hi : i = k
  · simpa [D, hi] using h
  · have hmul : (1 / (1 + z i ^ 2)) * v i = (1 / (1 + z i ^ 2)) * w i := by
      simpa [D, hi] using h
    exact mul_left_cancel₀ (by positivity : (1 / (1 + z i ^ 2)) ≠ 0) hmul

private theorem compressExcept_bounded {r : ℕ} (k : Fin r) (z : Euclidean r) :
    ‖compressExcept k z - z k • (Pi.single k 1 : Euclidean r)‖ ≤ Real.pi / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Real.pi / 2)).mpr
  intro i
  by_cases hi : i = k
  · subst i
    simp [compressExcept]
    positivity
  · simpa [compressExcept, Pi.single, hi, Real.norm_eq_abs] using
      (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (z i)).le,
        (Real.arctan_lt_pi_div_two (z i)).le⟩)

open private euclidean_singleton_atlas from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.EmbeddedComparison

theorem exists_finite_proper_embedding : exists_finite_proper_embeddingType.{u} := by
  intro n a M _ S
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let q := 2 * n + 1
  have hdim : Fintype.card (BlockIndex q) = 4 * n + 3 := by
    simp [Fintype.card_option, Fintype.card_prod, q]
    omega
  rw [← hdim]
  obtain ⟨ρ, hsublevel, E, hE, hEi, hcoord⟩ := assemble_bands S (compactUniformImmersions S)
  let k := exhaustionIndex q
  let e := compressExcept k ∘ E
  have he : IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val e :=
    immersion_postcomp hE (compressExcept_smooth k) (compressExcept_derivative_injective k)
  have hcoord' (x : M) : e x k = ρ x := by simpa [e, compressExcept, k] using hcoord x
  have hp : Specs.Geo06.ManifoldMapClasses.IsProperValue e :=
    proper_of_exhaustion_observable e he.1 ρ (fun z => z k) (continuous_apply k)
      hsublevel hcoord'
  have ⟨hs, him⟩ := (euclidean_immersion_iff_manifold S.smoothStructure.property.1
    (show (1 : ℕ∞) ≤ ⊤ from le_top)).mp he
  have ⟨hemb, _⟩ := Geo06.ProperImmersionEmbedding.proper_injective_immersion
    (show (1 : ℕ∞) ≤ ⊤ from le_top) S.smoothStructure.property.1
    (euclidean_singleton_atlas _) e hs ((compressExcept_injective k).comp hEi) him hp
  refine ⟨e, hemb, hp, Pi.single k 1, ?_, Real.pi / 2, by positivity, ?_⟩
  · intro h
    have := congrFun h k
    simp at this
  · intro x
    exact ⟨E x k, compressExcept_bounded k (E x)⟩

theorem exists_mixed_finite_proper_embedding : exists_mixed_finite_proper_embeddingType.{u} := by
  intro n M _ S
  obtain ⟨Q, hQ, hD, _⟩ := Geo06.SmoothAtlases.exists_modelChange n
  let B := Specs.Geo06.SmoothAtlases.chartToHalfSpace Q '' S.smoothStructure.val
  have hB : IsContDiffAtlas ⊤ B :=
    (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hQ (hD ⊤) _).mp
      S.smoothStructure.property.1
  let T : SmoothManifold n .halfSpace M :=
    ⟨⟨S.hausdorff, S.secondCountable, B, hB.1⟩,
      ⟨maximalExtension ⊤ B, SmoothManifolds.maximalExtension_isMaximal hB⟩⟩
  obtain ⟨e, ⟨⟨him, hi, hh⟩, hs⟩, hp, ht⟩ := exists_finite_proper_embedding T
  have he : IsContDiffImmersionIntoValue ⊤ T.smoothStructure.val e :=
    (euclidean_immersion_iff_manifold T.smoothStructure.property.1
      (show (1 : ℕ∞) ≤ ⊤ from le_top)).mpr ⟨hs, him⟩
  have heB : IsContDiffImmersionIntoValue ⊤ B e :=
    ⟨he.1, fun p c hc => he.2 p c (SmoothManifolds.subset_maximalExtension hB hc)⟩
  exact ⟨e, (mixed_immersion_iff_halfSpace hQ (hD ⊤) le_top).mpr heB, hi, hp, hh, ht⟩

end Geo06.WhitneyFiniteEmbedding
