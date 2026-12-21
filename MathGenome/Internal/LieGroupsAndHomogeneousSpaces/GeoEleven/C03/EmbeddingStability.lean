import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.EmbeddingStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace GeoEleven

open Specs.GeoEleven.EmbeddingStability

section Coordinates

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {f : M → F} {c : M}

private theorem contDiffOn_inCoordinates (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    ContDiffOn ℝ ∞ (inCoordinates I c f) (extChartAt I c).target :=
  (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn

private theorem coordinateDerivative_injective_iff
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {u : E} (hu : u ∈ (extChartAt I c).target) :
    Injective (coordinateDerivative I c f u) ↔
      Injective (mfderiv I 𝓘(ℝ, F) f ((extChartAt I c).symm u)) := by
  let g := (extChartAt I c).symm
  have hs : UniqueMDiffAt[range I] u :=
    (I.uniqueDiffOn _ (extChartAt_target_subset_range c hu)).uniqueMDiffWithinAt
  have hD := mvfderiv_comp_mfderivWithin (I := I) (I' := 𝓘(ℝ, E)) u
    (hf.mdifferentiable (by simp) (g u)) (mdifferentiableWithinAt_extChartAt_symm hu) hs
  have hset := extChartAt_target_eventuallyEqSet_of_mem hu
  have hchange : fderivWithin ℝ (inCoordinates I c f) (range I) u =
      coordinateDerivative I c f u :=
    fderivWithin_congr_set hset.symm
  rw [mvfderivWithin_eq_fderivWithin] at hD
  change (fderivWithin ℝ (inCoordinates I c f) (range I) u).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).toContinuousLinearMap = _ at hD
  rw [hchange] at hD
  have he := isInvertible_mfderivWithin_extChartAt_symm hu
  have hleft : Injective (coordinateDerivative I c f u ∘ NormedSpace.fromTangentSpace (𝕜 := ℝ) u) ↔
      Injective (coordinateDerivative I c f u) :=
    Injective.of_comp_iff' _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).bijective
  have hright : Injective (mvfderiv I f (g u) ∘ mfderivWithin 𝓘(ℝ, E) I g (range I) u) ↔
      Injective (mfderiv I 𝓘(ℝ, F) f (g u)) := by
    rw [show (mvfderiv I f (g u) : _ →L[ℝ] F) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g u))).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, F) f (g u)) by rfl]
    change Injective (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g u)) ∘
        (mfderiv I 𝓘(ℝ, F) f (g u) ∘ mfderivWithin 𝓘(ℝ, E) I g (range I) u)) ↔ _
    rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g u))).injective.of_comp_iff]
    exact Injective.of_comp_iff' _ he.bijective
  rw [← hleft, ← hright]
  exact Iff.of_eq (congrArg (fun A : TangentSpace 𝓘(ℝ, E) u →L[ℝ] F => Injective A) hD)

omit [IsManifold I ∞ M] in
private theorem coordinateBall_subset_closed (c : M) (r : ℝ) :
    coordinateBall I c r ⊆ closedCoordinateBall I c r :=
  inter_subset_inter_left _ Metric.ball_subset_closedBall

omit [IsManifold I ∞ M] in
/-- A positive-radius coordinate ball has the stated closure even at the boundary. -/
theorem closure_coordinateBall (c : M) {r : ℝ} (hr : 0 < r) :
    closure (coordinateBall I c r) = closedCoordinateBall I c r := by
  let a := extChartAt I c c
  have ha : a ∈ range I := extChartAt_target_subset_range c (mem_extChartAt_target c)
  refine Subset.antisymm (closure_minimal (coordinateBall_subset_closed c r)
    (Metric.isClosed_closedBall.inter I.isClosed_range)) ?_
  intro u hu
  by_cases hau : a = u
  · exact subset_closure (hau ▸ ⟨Metric.mem_ball_self hr, ha⟩)
  let : Nontrivial E := ⟨⟨a, u, hau⟩⟩
  have hinner : a ∈ interior (Metric.closedBall a r) :=
    mem_interior_iff_mem_nhds.mpr <| mem_of_superset
      (Metric.ball_mem_nhds a hr) Metric.ball_subset_closedBall
  have hball : openSegment ℝ a u ⊆ Metric.ball a r := by
    have hseg := (convex_closedBall a r).openSegment_interior_self_subset_interior hinner hu.1
    simpa only [interior_closedBall' a r] using hseg
  have hrng : openSegment ℝ a u ⊆ range I := I.convex_range.openSegment_subset ha hu.2
  exact closure_mono (subset_inter hball hrng)
    (segment_subset_closure_openSegment (right_mem_segment ℝ a u))

omit [IsManifold I ∞ M] in
private theorem isOpen_chartNeighborhood (c : M) (r : ℝ) :
    IsOpen (chartNeighborhood I c r) := by
  have h : chartNeighborhood I c r =
      (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' Metric.ball (extChartAt I c c) r := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2,
      extChartAt_target_subset_range c ((extChartAt I c).map_source hx.1)⟩⟩
  rw [h]
  exact (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
    Metric.isOpen_ball

omit [IsManifold I ∞ M] in
private theorem mem_chartNeighborhood (c : M) {r : ℝ} (hr : 0 < r) :
    c ∈ chartNeighborhood I c r :=
  ⟨mem_extChartAt_source c, Metric.mem_ball_self hr,
    extChartAt_target_subset_range c (mem_extChartAt_target c)⟩

end Coordinates

section LocalStability

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {f : M → F} {c : M}

private theorem exists_chart_radius (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (P : F →L[ℝ] E)
    (hP : P.comp (coordinateDerivative I c f (extChartAt I c c)) =
      ContinuousLinearMap.id ℝ E) :
    ∃ r > 0, closedCoordinateBall I c r ⊆ (extChartAt I c).target ∧
      ∀ u ∈ closedCoordinateBall I c r,
        ‖P.comp (coordinateDerivative I c f u) - ContinuousLinearMap.id ℝ E‖ < 1 / 4 := by
  let u₀ := extChartAt I c c
  let s := (extChartAt I c).target
  let a : E → ℝ := fun u =>
    ‖P.comp (coordinateDerivative I c f u) - ContinuousLinearMap.id ℝ E‖
  have hD : ContinuousOn (coordinateDerivative I c f) s :=
    (contDiffOn_inCoordinates hf).continuousOn_fderivWithin
      (uniqueDiffOn_extChartAt_target c) (by simp)
  have ha : ContinuousWithinAt a s u₀ := by
    have hc := hD u₀ (mem_extChartAt_target c)
    have hp := (ContinuousLinearMap.compL ℝ E F E P).continuous.continuousAt.comp_continuousWithinAt hc
    exact (hp.sub continuousWithinAt_const).norm
  have ha₀ : a u₀ ∈ Iio (1 / 4 : ℝ) := by
    change ‖P.comp (coordinateDerivative I c f u₀) - ContinuousLinearMap.id ℝ E‖ < _
    rw [hP, sub_self, norm_zero]
    norm_num
  have hgood : {u | a u < 1 / 4} ∩ s ∈ 𝓝[range I] u₀ := by
    rw [← nhdsWithin_extChartAt_target_eq c]
    exact inter_mem (ha (Iio_mem_nhds ha₀)) self_mem_nhdsWithin
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hgood
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp hV
  have hsmall : closedCoordinateBall I c (R / 2) ⊆ {u | a u < 1 / 4} ∩ s :=
    (inter_subset_inter_left _ ((Metric.closedBall_subset_ball (half_lt_self hR)).trans hRV)).trans hsub
  exact ⟨R / 2, half_pos hR, fun _ hu => (hsmall hu).2, fun _ hu => (hsmall hu).1⟩

private theorem injective_of_projected_derivative_bound {A : E →L[ℝ] F} {P : F →L[ℝ] E}
    (h : ‖P.comp A - ContinuousLinearMap.id ℝ E‖ < 1 / 2) : Injective A := by
  intro x y hxy
  have hzero : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm := (P.comp A - ContinuousLinearMap.id ℝ E).le_opNorm (x - y)
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    hzero, map_zero, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at hnorm
  by_contra hne
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [mul_lt_mul_of_pos_right h hp]

private theorem coordinate_separation (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {r : ℝ} (ht : closedCoordinateBall I c r ⊆ (extChartAt I c).target) (P : F →L[ℝ] E)
    (hP : ∀ u ∈ closedCoordinateBall I c r,
      ‖P.comp (coordinateDerivative I c f u) - ContinuousLinearMap.id ℝ E‖ < 1 / 2)
    {u v : E} (hu : u ∈ coordinateBall I c r) (hv : v ∈ coordinateBall I c r) :
    (1 / 2) * ‖u - v‖ ≤ ‖P (inCoordinates I c f u) - P (inCoordinates I c f v)‖ := by
  have hsub := coordinateBall_subset_closed (I := I) c r
  have hdiff : ∀ z ∈ coordinateBall I c r,
      HasFDerivWithinAt (P ∘ inCoordinates I c f) (P.comp (coordinateDerivative I c f z))
        (coordinateBall I c r) z := by
    intro z hz
    exact (P.hasFDerivAt.comp_hasFDerivWithinAt z
      ((contDiffOn_inCoordinates hf).differentiableOn (by simp) z
        (ht (hsub hz))).hasFDerivWithinAt).mono (hsub.trans ht)
  have hc : Convex ℝ (coordinateBall I c r) := (convex_ball _ _).inter I.convex_range
  have hmv := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hdiff
    (fun z hz => (hP z (hsub hz)).le) hv hu
  let a := P (inCoordinates I c f u) - P (inCoordinates I c f v)
  have hmv' : ‖a - (u - v)‖ ≤ (1 / 2) * ‖u - v‖ := hmv
  have htri := norm_sub_le a (a - (u - v))
  rw [show a - (a - (u - v)) = u - v by abel] at htri
  change (1 / 2) * ‖u - v‖ ≤ ‖a‖
  linarith

end LocalStability

/-- For pairs outside the chart squares, compactness gives a common positive
lower bound on their image distances. -/
private theorem separation_off_chart_squares {M F : Type*} [TopologicalSpace M]
    [CompactSpace M] [MetricSpace F] {i : M → F} (hi : Continuous i) (hinj : Injective i)
    (U : M → Set M) (centers : Finset M) (hopen : ∀ c, IsOpen (U c))
    (hcover : ∀ x, ∃ c ∈ centers, x ∈ U c) :
    ∃ δ > 0, ∀ x y, (∀ c ∈ centers, ¬ (x ∈ U c ∧ y ∈ U c)) → δ ≤ dist (i x) (i y) := by
  let K : Set (M × M) := univ \ ⋃ c ∈ centers, U c ×ˢ U c
  have hK : IsCompact K :=
    isCompact_univ.diff (isOpen_iUnion fun c =>
      isOpen_iUnion fun _ => (hopen c).prod (hopen c))
  have hdiag (p : M × M) (hp : p ∈ K) : p.1 ≠ p.2 := by
    intro he
    obtain ⟨c, hc, hx⟩ := hcover p.1
    exact hp.2 (mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨hc, hx, he ▸ hx⟩⟩)
  have hmem (x y : M) (hxy : ∀ c ∈ centers, ¬ (x ∈ U c ∧ y ∈ U c)) : (x, y) ∈ K := by
    refine ⟨mem_univ _, ?_⟩
    intro h
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    obtain ⟨hc', hpair⟩ := mem_iUnion.mp hc
    exact hxy c hc' hpair
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne
      ((hi.comp continuous_fst).dist (hi.comp continuous_snd)).continuousOn
    refine ⟨dist (i p.1) (i p.2), dist_pos.mpr (fun h => hdiag p hp (hinj h)), ?_⟩
    intro x y hxy
    exact hmin (hmem x y hxy)
  · refine ⟨1, zero_lt_one, fun x y hxy => ?_⟩
    exact (hne ⟨(x, y), hmem x y hxy⟩).elim

/-- Smooth embeddings of compact manifolds into a finite-dimensional real normed
space are stable under uniform first-order perturbations in finitely many charts. -/
theorem smoothEmbedding_stable : smoothEmbedding_stableType := by
  classical
  intro E H M F _ _ _ _ _ _ _ _ _ _ _ _ I _ i hi
  obtain ⟨⟨hi, hiimm⟩, hiemb⟩ := hi
  have hleft (c : M) : ∃ P : F →L[ℝ] E,
      P.comp (coordinateDerivative I c i (extChartAt I c c)) = ContinuousLinearMap.id ℝ E := by
    have h := (coordinateDerivative_injective_iff hi (mem_extChartAt_target c)).2
      (hiimm ((extChartAt I c).symm (extChartAt I c c)))
    obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional h
    exact ⟨P, ContinuousLinearMap.ext hP⟩
  choose P hP using hleft
  choose r hr htarget hproj using fun c => exists_chart_radius hi (P c) (hP c)
  let U : M → Set M := fun c => chartNeighborhood I c (r c)
  have hopen (c : M) : IsOpen (U c) := isOpen_chartNeighborhood c (r c)
  obtain ⟨centers, hcenters⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.2 ⟨x, mem_chartNeighborhood x (hr x)⟩)
  have hcover (x : M) : ∃ c ∈ centers, x ∈ U c := by
    simpa only [mem_iUnion, exists_prop] using hcenters (mem_univ x)
  obtain ⟨δ, hδ, hsep⟩ :=
    separation_off_chart_squares hi.continuous hiemb.injective U centers hopen hcover
  let B : ℝ := 1 + ∑ c ∈ centers, ‖P c‖
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hBbound (c : M) (hc : c ∈ centers) : ‖P c‖ ≤ B := by
    have hsum : ‖P c‖ ≤ ∑ d ∈ centers, ‖P d‖ :=
      Finset.single_le_sum (fun d _ => norm_nonneg (P d)) hc
    dsimp [B]
    linarith
  let ε : ℝ := min (δ / 3) (1 / (4 * B))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨centers, r, P, ε, hε, ?_, hcover, ?_⟩
  · intro c _
    exact ⟨hr c, hopen c, (convex_ball _ _).inter I.convex_range,
      (isCompact_closedBall _ _).inter_right I.isClosed_range, htarget c, hP c, hproj c⟩
  intro j hj hclose
  have hbound (c : M) (hc : c ∈ centers) (u : E) (hu : u ∈ closedCoordinateBall I c (r c)) :
      ‖(P c).comp (coordinateDerivative I c j u) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 := by
    let D := coordinateDerivative I c i u
    let D' := coordinateDerivative I c j u
    let A := (P c).comp (D' - D)
    let A₀ := (P c).comp D - ContinuousLinearMap.id ℝ E
    have hA : ‖A‖ < 1 / 4 := calc
      ‖A‖ ≤ ‖P c‖ * ‖D' - D‖ := (P c).opNorm_comp_le _
      _ ≤ B * ‖D' - D‖ := mul_le_mul_of_nonneg_right (hBbound c hc) (norm_nonneg _)
      _ < B * (1 / (4 * B)) :=
        mul_lt_mul_of_pos_left ((hclose c hc u hu).2.trans_le (min_le_right _ _)) hB
      _ = 1 / 4 := by field_simp
    have hA₀ : ‖A₀‖ < 1 / 4 := hproj c u hu
    change ‖(P c).comp D' - ContinuousLinearMap.id ℝ E‖ < _
    rw [show (P c).comp D' - ContinuousLinearMap.id ℝ E = A + A₀ by
      dsimp [A, A₀]
      rw [ContinuousLinearMap.comp_sub]
      abel]
    linarith [norm_add_le A A₀]
  have hlocal (c : M) (hc : c ∈ centers) (u : E) (hu : u ∈ coordinateBall I c (r c))
      (v : E) (hv : v ∈ coordinateBall I c (r c)) :=
    coordinate_separation hj (htarget c) (P c) (hbound c hc) hu hv
  have hval (x : M) : dist (j x) (i x) < ε := by
    obtain ⟨c, hc, hx⟩ := hcover x
    have hx' : x ∈ chartNeighborhood I c (r c) := hx
    have h := (hclose c hc (extChartAt I c x) (coordinateBall_subset_closed c (r c) hx'.2)).1
    simpa only [inCoordinates, comp_apply, (extChartAt I c).left_inv hx'.1, dist_eq_norm] using h
  have hjinj : Injective j := by
    intro x y he
    by_cases hsame : ∃ c ∈ centers, x ∈ U c ∧ y ∈ U c
    · obtain ⟨c, hc, hx, hy⟩ := hsame
      change x ∈ chartNeighborhood I c (r c) at hx
      change y ∈ chartNeighborhood I c (r c) at hy
      have h := hlocal c hc (extChartAt I c x) hx.2 (extChartAt I c y) hy.2
      simp only [inCoordinates, comp_apply,
        (extChartAt I c).left_inv hx.1, (extChartAt I c).left_inv hy.1, he,
        sub_self, norm_zero] at h
      have he' : extChartAt I c x = extChartAt I c y := by
        apply sub_eq_zero.mp
        apply norm_eq_zero.mp
        linarith [norm_nonneg (extChartAt I c x - extChartAt I c y)]
      exact (extChartAt I c).injOn hx.1 hy.1 he'
    · have hfar := hsep x y (fun c hc hxy => hsame ⟨c, hc, hxy⟩)
      have htri := dist_triangle (i x) (j x) (i y)
      rw [dist_comm (i x) (j x), he] at htri
      have hx := hval x
      have hy := hval y
      rw [he] at hx
      have hεδ : ε ≤ δ / 3 := min_le_left _ _
      linarith
  refine ⟨⟨⟨hj, ?_⟩, (hj.continuous.isClosedEmbedding hjinj).isEmbedding⟩,
    fun c hc => ⟨hbound c hc, hlocal c hc⟩⟩
  intro x
  obtain ⟨c, hc, hx⟩ := hcover x
  change x ∈ chartNeighborhood I c (r c) at hx
  have ht := (extChartAt I c).map_source hx.1
  have hinj := (coordinateDerivative_injective_iff hj ht).1
    (injective_of_projected_derivative_bound
      (hbound c hc _ (coordinateBall_subset_closed c (r c) hx.2)))
  rwa [(extChartAt I c).left_inv hx.1] at hinj

end GeoEleven
