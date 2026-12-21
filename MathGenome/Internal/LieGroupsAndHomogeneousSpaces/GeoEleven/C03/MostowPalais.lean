import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.MostowPalais
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.CompactBoundaryEmbedding
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.EmbeddingStability
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitApproximation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.EquivariantConvolution

open Set MeasureTheory
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace GeoEleven.C03.MostowPalais

open Specs.GeoEleven.C03.MostowPalais
open Specs.GeoEleven.EmbeddingStability
open Specs.GeoEleven.SmoothActions (SmoothLeftActionValue)
open Specs.AN06.Groups.Haar (compactHaar_expected)

private theorem ambientSmooth_linear_comp
    {E H M F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ModelWithCorners ℝ E H} {f : M → F}
    (hf : AmbientSmooth J 𝓘(ℝ, F) f) (L : F →L[ℝ] V) :
    AmbientSmooth J 𝓘(ℝ, V) (L ∘ f) := by
  refine ⟨L.continuous.comp_continuousOn hf.1, fun x _ => ?_⟩
  have h := hf.2 x (mem_univ _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
    inter_univ, PartialEquiv.refl_coe, Function.id_comp] at h ⊢
  obtain ⟨U, g, hU, hx, hg, heq, hval⟩ := h
  exact ⟨U, L ∘ g, hU, hx, L.contDiff.comp_contDiffOn hg,
    fun u hu => congrArg L (heq hu), congrArg L hval⟩

private theorem embedding_of_linear_comp
    {E H M V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ModelWithCorners ℝ E H} {f : M → V} (L : V →L[ℝ] F)
    (hf : ContMDiff J 𝓘(ℝ, V) ∞ f) (hj : SmoothEmbedding J 𝓘(ℝ, F) (L ∘ f)) :
    SmoothEmbedding J 𝓘(ℝ, V) f := by
  refine ⟨⟨hf, fun x u v huv => ?_⟩,
    (hf.continuous.isClosedEmbedding (fun _ _ h => hj.2.injective (congrArg L h))).isEmbedding⟩
  apply hj.1.2 x
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp))]
  exact congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) L (f x)) huv

private theorem of_ambient_embedding
    {A G E H M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [Group G] [ChartedSpace A G] [IsManifold 𝓘(ℝ, A) ∞ G] [LieGroup 𝓘(ℝ, A) ∞ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace H M] [MulAction G M]
    (J : ModelWithCorners ℝ E H) [IsManifold J ∞ M]
    (ha : SmoothLeftActionValue (G := G) (M := M) (E := A) J)
    (hmodel : AmbientSmooth (𝓘(ℝ, A).prod J) J (fun q : G × M => q.1 • q.2) ∨ J.Boundaryless)
    {d : ℕ} {i : M → EuclideanSpace ℝ (Fin d)}
    (hi : AmbientSmooth J (𝓡 d) i) (hemb : SmoothEmbedding J (𝓡 d) i) :
    HasOrthogonalEmbedding (G := G) (A := A) (M := M) J := by
  classical
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, A) ∞
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : ContMDiffSMul 𝓘(ℝ, A) J ∞ G M := ha
  obtain ⟨centers, r, _, ε, hε, hcharts, _, hstable⟩ := smoothEmbedding_stable J i hemb
  let e : Fin (Fintype.card ↥centers) ≃ ↥centers := (Fintype.equivFin ↥centers).symm
  let chart (k : Fin (Fintype.card ↥centers)) := chartAt H (e k : M)
  let C (k : Fin (Fintype.card ↥centers)) := closedCoordinateBall J (e k : M) (r (e k : M))
  have hC (k) : IsCompact (C k) ∧ C k ⊆ ((chart k).extend J).target := by
    obtain ⟨_, _, _, hcompact, htarget, _, _⟩ := hcharts _ (e k).2
    exact ⟨hcompact, htarget⟩
  obtain ⟨p, hp, hvalue, hderiv⟩ :=
    OrbitApproximation.orbitApproximation (A := A) (G := G) J i hemb.1.1 _ chart C
      (fun k => IsManifold.subset_maximalAtlas (chart_mem_atlas H (e k : M)))
      (fun k => (hC k).1) (fun k => (hC k).2) ε hε
  obtain ⟨V, hV, L, K, ev, _, _, _, hKa, hKs, _, _, hKact, _, hev, _, _, _, _, hρ⟩ :=
    EquivariantConvolution.equivariantConvolution (A := A) J i p
      (hmodel.elim (fun h => Or.inl ⟨h, hi⟩)
        (fun h => Or.inr ⟨h, inferInstance, ha, hemb.1.1⟩)) hp
  let : FiniteDimensional ℝ V := hV
  -- Evaluation at the identity gives the approximating map in the original Euclidean space.
  have hj : SmoothEmbedding J (𝓡 d) (ev ∘ K) := by
    have hjSmooth := ev.contDiff.contMDiff.comp hKs
    refine (hstable (ev ∘ K) hjSmooth (fun c hc u hu => ?_)).1
    have heq : ev ∘ K = fun x => ∫ h, p h • i (h⁻¹ • x) ∂compactHaar_expected G :=
      funext hev
    rw [heq]
    let k := e.symm ⟨c, hc⟩
    have hk : (e k : M) = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
    have hku : u ∈ C k := by simpa only [C, hk] using hu
    refine ⟨hvalue _, ?_⟩
    simpa only [chart, hk, coordinateDerivative, inCoordinates, extChartAt] using
      (hderiv k u hku).2
  obtain ⟨n, b, _, c, hc, hMan, hLie, ρ, hρs, hentry⟩ := hρ
  -- Use the orthonormal basis for the Haar pairing to put the representation on Euclidean space.
  let W := EuclideanSpace ℝ (Fin n)
  let T : V ≃L[ℝ] W :=
    (b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).toContinuousLinearEquiv
  let f : M → W := T ∘ K
  have hfs : ContMDiff J (𝓡 n) ∞ f := T.toContinuousLinearMap.contDiff.contMDiff.comp hKs
  have hfa : AmbientSmooth J (𝓡 n) f := ambientSmooth_linear_comp hKa T.toContinuousLinearMap
  have hcomp : (ev.comp T.symm.toContinuousLinearMap) ∘ f = ev ∘ K := by
    funext x
    change ev (T.symm (T (K x))) = ev (K x)
    rw [T.symm_apply_apply]
  have hf : SmoothEmbedding J (𝓡 n) f :=
    embedding_of_linear_comp (ev.comp T.symm.toContinuousLinearMap) hfs (by rwa [hcomp])
  rcases isEmpty_or_nonempty M with hEmpty | _
  · exact ⟨n, c, hc, hMan, hLie, 1, f, contMDiff_const, hfa, hf,
      fun _ x => (hEmpty.false x).elim⟩
  refine ⟨n, c, hc, hMan, hLie, ρ, f, hρs, hfa, hf, fun a x => ?_⟩
  change T (K (a • x)) = Matrix.toEuclideanLin _ (T (K x))
  rw [hKact]
  let R := Matrix (Fin n) (Fin n) ℝ
  let m : R := ((ρ a : Rˣ) : R)
  have hmul : Matrix.toEuclideanLin m ∘ₗ T.toLinearEquiv.toLinearMap =
      T.toLinearEquiv.toLinearMap ∘ₗ (L a).toLinearMap := by
    apply b.ext
    intro k
    change Matrix.toEuclideanLin m (T (b k)) = T (L a (b k))
    ext j
    simp only [Matrix.toLpLin_apply]
    change (m *ᵥ (b.equivFun (b k))) j = b.equivFun (L a (b k)) j
    have hk : b.equivFun (b k) = Pi.single k 1 := by
      funext l
      simp [Pi.single_apply, eq_comm]
    rw [hk, Matrix.mulVec_single_one]
    exact hentry a j k
  exact (LinearMap.congr_fun hmul (K x)).symm

theorem mostowPalais : mostowPalaisType := by
  intro A G E M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
  obtain ⟨d, i, hi, hemb⟩ := exists_smoothEmbedding_euclidean_of_compact (E := E) (M := M)
  exact of_ambient_embedding 𝓘(ℝ, E) ha (Or.inr inferInstance) hi hemb

theorem mostowPalaisWithBoundary : mostowPalaisWithBoundaryType := by
  intro A G E H M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J hJ ha
  let : IsManifold J ∞ M := hasAmbientSmoothAtlas_isManifold hJ
  have hSmooth : SmoothLeftActionValue (G := G) (M := M) (E := A) J :=
    ⟨contMDiffOn_univ.mp (ambientSmoothOn_contMDiffOn ha)⟩
  obtain ⟨d, i, hi, hemb⟩ := exists_ambientSmoothEmbedding_euclidean_of_compact hJ
  exact of_ambient_embedding J hSmooth (Or.inl ha) hi hemb

end GeoEleven.C03.MostowPalais
