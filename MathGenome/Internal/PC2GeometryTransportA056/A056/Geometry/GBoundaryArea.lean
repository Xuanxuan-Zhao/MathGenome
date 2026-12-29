import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBoundaryArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ImageEstimate

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ENNReal Pointwise
namespace A056.Geometry
noncomputable section
variable {n : ℕ}

private lemma not_relative {P : Set (E n)} (ht : affineSpan ℝ P = ⊤)
    {x : E n} (hx : x ∉ interior P) : x ∉ intrinsicInterior ℝ P := by
  intro h
  have ho : IsOpen (↑(affineSpan ℝ P) : Set (E n)) := by rw [ht]; exact isOpen_univ
  exact hx (interior_maximal intrinsicInterior_subset
    (ho.isOpenMap_subtype_val _ isOpen_interior) h)

private lemma facet_cover {P : Set (E n)} (hp : IsPolyhedron P)
    (ht : affineSpan ℝ P = ⊤) :
    frontier P = ⋃ F : {F // IsFacet P F}, F.val := by
  ext x
  rw [frontier, hp.isClosed.closure_eq, mem_iUnion]
  constructor
  · rintro ⟨hx, hn⟩
    have h := not_relative ht hn
    obtain ⟨ι, hi, a, b, rfl⟩ := hp
    have ha := activeFace_interior hx
    have hm := intrinsicInterior_subset ha
    obtain ⟨G, hg, hs⟩ := exists_containing_facet ⟨ι, hi, a, b, rfl⟩
      (activeFace_isFace hx) ⟨x, hm⟩ (fun e => h (e ▸ ha))
    exact ⟨⟨G, hg⟩, hs hm⟩
  · rintro ⟨⟨F, hf, _, hne, _⟩, hx⟩
    have hh : IsFace P P := ⟨hp.convex, IsExtreme.rfl⟩
    exact ⟨hf.2.subset hx, fun hi => hne (Subset.antisymm hf.2.subset
      (hh.subset_of_intrinsicInterior_mem hf (interior_subset_intrinsicInterior hi) hx))⟩

private lemma finite_facets {P : Set (E n)} (hp : IsPolyhedron P) (hn : P.Nonempty) :
    {F | IsFacet P F}.Finite := by
  obtain ⟨ι, hi, a, b, rfl⟩ := hp
  obtain ⟨S, h⟩ := delete_redundant_rows (a := a) (b := b) (P := rowPolyhedron a b)
    (fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx, hx⟩, fun hx => hx.2⟩)
  rw [← (facet_bijection ⟨ι, hi, a, b, rfl⟩ hn h).image_eq]
  exact finite_univ.image _

private lemma facet_rank {P F : Set (E n)} (ht : affineSpan ℝ P = ⊤)
    (hf : IsFacet P F) : affineDim F = n - 1 := by
  have h := hf.2.2.2
  have hd : affineDim P = n := by unfold affineDim; rw [ht, AffineSubspace.direction_top, finrank_top]; simp [E]
  omega

private lemma facet_overlap {P F G : Set (E n)} (ht : affineSpan ℝ P = ⊤)
    (hf : IsFacet P F) (hg : IsFacet P G) (hne : F ≠ G) :
    H (↑(n - 1) : ℝ) (F ∩ G) = 0 := by
  rcases (F ∩ G).eq_empty_or_nonempty with h | h
  · simp [h]
  have hi : IsFace P (F ∩ G) := ⟨hf.1.1.inter hg.1.1, hf.1.2.inter hg.1.2⟩
  have hlt : affineDim (F ∩ G) < affineDim F := by
    apply (face_nested hf.1 hi inter_subset_left).dim_lt hf.1.1 h
    intro he
    have hs : F ⊆ G := inter_eq_left.mp he
    have := (face_nested hg.1 hf.1 hs).dim_lt hg.1.1 hf.2.1 hne
    rw [facet_rank ht hf, facet_rank ht hg] at this
    exact lt_irrefl _ this
  rw [facet_rank ht hf] at hlt
  have hd : dimH (F ∩ G) < ((↑(n - 1) : NNReal) : ℝ≥0∞) := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hi.1 h, ENNReal.coe_natCast]
    rw [affineDim, direction_affineSpan] at hlt
    exact Nat.cast_lt.mpr hlt
  have hz := hausdorffMeasure_of_dimH_lt hd
  simp only [NNReal.coe_natCast] at hz
  simp [H, hz]

private lemma facet_mass {F : Set (E n)} {x : E n} (hx : x ∈ F) :
    H (affineDim F) F = volume {v : affineDirection F | x + v.val ∈ F} := by
  let f : affineDirection F → E n := fun v => x + v.val
  let S := f ⁻¹' F
  have hi : Isometry f := (isometry_add_left x).comp (affineDirection F).subtypeₗᵢ.isometry
  have he : f '' S = F := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro y hy
    let v : affineDirection F := ⟨y - x, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ F hy) (subset_affineSpan ℝ F hx)⟩
    have hv : f v = y := add_sub_cancel _ _
    exact ⟨v, show f v ∈ F from hv.symm ▸ hy, hv⟩
  let e := (stdOrthonormalBasis ℝ (affineDirection F)).repr
  have hm : euclideanVolume (affineDim F) (e '' S) = volume S := by
    change volume (e '' S) = volume S
    have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [← e.measurePreserving.map_eq, hemb.map_apply,
      preimage_image_eq _ e.injective]
  rw [← H_eq_euclideanVolume] at hm
  change H (affineDim F) F = volume S
  rw [← hm]
  unfold H
  rw [Measure.smul_apply, Measure.smul_apply]
  have hi1 := hi.hausdorffMeasure_image (d := (affineDim F : ℝ)) (Or.inl (by positivity)) S
  rw [he] at hi1
  exact congrArg (fun z : ℝ≥0∞ => c (affineDim F) * z)
    (hi1.trans (e.isometry.hausdorffMeasure_image (Or.inl (by positivity)) S).symm)

theorem polytope_boundary_area : GBoundaryAreaSpec.polytope_boundary_area := by
  intro n _ K hp hn
  have ht := K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hn
  have hf := finite_facets hp.1 K.nonempty
  refine ⟨hf, ?_⟩
  intro x hx
  have : Finite {F // IsFacet (K : Set (E n)) F} := hf.to_subtype
  rw [facet_cover hp.1 ht, measure_iUnion₀]
  · apply tsum_congr
    intro F
    rw [← facet_rank ht F.property]
    exact facet_mass (hx F)
  · exact fun F G h => facet_overlap ht F.property G.property (fun e => h (Subtype.ext e))
  · exact fun F => (face_polyhedral hp.1 F.property.1).isClosed.measurableSet.nullMeasurableSet

private lemma ray_exit (L : ConvexBody (E n)) {x u : E n} (hx : x ∈ L) (hu : ‖u‖ = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∈ frontier (L : Set (E n)) := by
  let f := fun t : ℝ => x + t • u
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨r, hr⟩ := L.isCompact.isBounded.subset_closedBall x
  have hr0 := dist_nonneg.trans (mem_closedBall.mp (hr hx))
  by_contra! h
  have hi (t : ℝ) (ht : 0 ≤ t) (hm : f t ∈ L) : f t ∈ interior (L : Set (E n)) :=
    by_contra fun hn => h t ht ⟨subset_closure hm, hn⟩
  have he : f (r + 1) ∉ L := by
    intro hm
    have hh := mem_closedBall.mp (hr hm)
    rw [dist_eq_norm, show f (r+1) - x = (r+1) • u from add_sub_cancel_left _ _,
      norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at hh
    linarith
  obtain ⟨t, _, ht, hn⟩ := isPreconnected_Ici (a := (0 : ℝ))
    (f ⁻¹' interior (L : Set (E n))) (f ⁻¹' (L : Set (E n))ᶜ)
    (isOpen_interior.preimage hc) (L.isCompact.isClosed.isOpen_compl.preimage hc)
    (fun t ht => (em (f t ∈ L)).imp (hi t ht) id)
    ⟨0, mem_Ici.mpr le_rfl, hi 0 le_rfl (by simpa [f] using hx)⟩
    ⟨r+1, show 0 ≤ r+1 by linarith, he⟩
  exact hn (interior_subset ht)

private lemma projection_lip (K : ConvexBody (E n)) (p : E n → E n)
    (hp : ∀ z, p z ∈ K ∧ ∀ x ∈ K, ⟪z - p z, x - p z⟫ ≤ 0) :
    LipschitzWith 1 p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have a := (hp x).2 _ (hp y).1
  have b := (hp y).2 _ (hp x).1
  rw [← neg_sub (p x) (p y), inner_neg_right] at a
  have h : ‖p x - p y‖ ^ 2 ≤ ‖x - y‖ * ‖p x - p y‖ := by
    apply le_trans _ (real_inner_le_norm (x - y) (p x - p y))
    rw [← real_inner_self_eq_norm_sq]
    rw [inner_sub_left] at a b
    simp only [inner_sub_left]
    linarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (p x - p y)]

theorem boundary_area_mono : GBoundaryAreaSpec.boundary_area_mono := by
  intro n _ K L hK _ hKL
  have h := existsUnique_nearest K.nonempty K.isCompact.isClosed K.convex
  choose p hp using fun z => (h z).exists
  have hv := fun z => (nearest_iff K.convex z _).mp (hp z)
  have hl := projection_lip K p hv
  have hs : frontier (K : Set (E n)) ⊆ p '' frontier (L : Set (E n)) := by
    intro x hx
    have hxK := K.isCompact.isClosed.closure_eq ▸ hx.1
    obtain ⟨u, _, hu, hux, _⟩ := relativeBoundary_unit_support K.nonempty K.convex x
      ⟨hx.1, not_relative (K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hK) hx.2⟩
    obtain ⟨t, ht, he⟩ := ray_exit L (hKL hxK) hu
    refine ⟨_, he, (h _).unique (hp _) ((nearest_iff K.convex _ _).mpr ⟨hxK, ?_⟩)⟩
    intro y hy
    rw [add_sub_cancel_left, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hux y hy)
  have heq : frontier (K : Set (E n)) = p '' frontier (L : Set (E n)) := by
    refine Subset.antisymm hs ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨subset_closure (hv z).1, fun hi => ?_⟩
    have hne : z ≠ p z := fun e => hz.2 (interior_mono hKL (e.symm ▸ hi))
    have hc : Continuous (fun t : ℝ => p z + t • (z - p z)) := by fun_prop
    have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, p z + t • (z - p z) ∈ K :=
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (show ∀ᶠ x in 𝓝 (p z + (0 : ℝ) • (z - p z)), x ∈ K by
          rw [zero_smul, add_zero]; exact mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨t, ht, hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and h0).exists
    have hle := (hv z).2 _ hm
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    exact (mul_pos (show 0 < t from ht) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)).not_ge hle
  rw [heq]
  simpa using H_image_le_lipschitz (hl.lipschitzOnWith (s := frontier (L : Set (E n))))
    (s := (↑(n-1) : ℝ)) (by positivity)

theorem boundary_area_lt_top : GBoundaryAreaSpec.boundary_area_lt_top := by
  intro n hn K hK
  obtain ⟨P, hp, ht⟩ := exists_polytopes_withInterior (K + unitBody (E n))
  obtain ⟨i, hi⟩ := (ht.eventually (ball_mem_nhds _ (show (0:ℝ) < 1 by norm_num))).exists
  have hs : K ≤ P i := by
    apply (body_le_iff_unit_support _ _).mpr
    intro u hu
    have h := (abs_le.mp (((dist_le_iff_support _ _ 1 zero_le_one).mp
      (mem_ball.mp hi).le) u hu)).1
    rw [support_add, support_unitBody u hu] at h
    linarith
  apply lt_of_le_of_lt (boundary_area_mono hn K (P i) hK (hp i).2 hs)
  obtain ⟨hf, he⟩ := polytope_boundary_area hn (P i) (hp i).1 (hp i).2
  let ι := {F // IsFacet (P i : Set (E n)) F}
  let : Fintype ι := hf.fintype
  choose x hx using fun F : ι => F.property.2.1
  rw [he x hx, tsum_fintype, ENNReal.sum_lt_top]
  intro F _
  have hc := (P i).isCompact.of_isClosed_subset
    (face_polyhedral (hp i).1.1 F.property.1).isClosed F.property.1.2.subset
  have his : Isometry (fun v : affineDirection F.val => x F + v.val) :=
    (isometry_add_left _).comp (affineDirection F.val).subtypeₗᵢ.isometry
  exact (his.isClosedEmbedding.isCompact_preimage hc).measure_lt_top

private def shiftBody (a : E n) : ConvexBody (E n) :=
  ⟨{a}, convex_singleton a, isCompact_singleton, singleton_nonempty _⟩

private def scaleAt (a : E n) (r : ℝ) (K : ConvexBody (E n)) :=
  shiftBody ((1-r) • a) + r • K

private lemma scale_support (a u : E n) {r : ℝ} (hr : 0 < r) (K : ConvexBody (E n)) :
    bodySupport (scaleAt a r K) u =
      ⟪a,u⟫ + r * (bodySupport K u - ⟪a,u⟫) := by
  have hs (b : E n) : bodySupport (shiftBody b) u = ⟪b,u⟫ := by
    change sSup ((fun x => ⟪x,u⟫) '' {b}) = _
    simp
  rw [scaleAt, support_add, hs, support_smul _ _ hr.le, real_inner_smul_left]
  ring

private def dilation (a : E n) {r : ℝ} (hr : 0 < r) : E n ≃ₜ E n :=
  (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft ((1-r) • a))

private lemma scale_image (a : E n) {r : ℝ} (hr : 0 < r) (K : ConvexBody (E n)) :
    (scaleAt a r K : Set (E n)) = dilation a hr '' (K : Set (E n)) := by
  change {(1-r) • a} + r • (K : Set (E n)) = _
  rw [singleton_add, ← Set.image_smul, image_image]
  rfl

private lemma scale_area (a : E n) {r : ℝ} (hr : 0 < r) (K : ConvexBody (E n)) :
    H (↑(n-1) : ℝ) (frontier (scaleAt a r K : Set (E n))) =
      ENNReal.ofReal r ^ (n-1) * H (↑(n-1) : ℝ) (frontier (K : Set (E n))) := by
  rw [scale_image a hr, ← Homeomorph.image_frontier]
  have he (S : Set (E n)) : dilation a hr '' S =
      (fun x => (1-r) • a + x) '' (r • S) := by rw [← Set.image_smul, image_image]; rfl
  rw [he, H, Measure.smul_apply, (isometry_add_left _).hausdorffMeasure_image (Or.inl (by positivity)),
    Measure.hausdorffMeasure_smul₀ (by positivity) hr.ne', Measure.smul_apply]
  simp only [NNReal.rpow_natCast, ENNReal.smul_def, smul_eq_mul, NNReal.coe_pow, ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr]
  ring

private lemma scale_bounds (K L : ConvexBody (E n)) {a : E n} {r : ℝ} (hr : 0 < r)
    (hb : closedBall a r ⊆ (K : Set (E n))) (hd : dist L K < r) :
    scaleAt a (1 - dist L K / r) K ≤ L ∧ L ≤ scaleAt a (1 + dist L K / r) K := by
  have h0 := div_nonneg (dist_nonneg (x := L) (y := K)) hr.le
  have h1 := (div_lt_one hr).mpr hd
  have h (u : E n) (hu : ‖u‖ = 1) :
      dist L K ≤ dist L K / r * (bodySupport K u - ⟪a,u⟫) := by
    have hm : a + r • u ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_pos hr]
    have hi := inner_le_bodySupport (K := K) (hb hm) u
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at hi
    calc
      _ = dist L K / r * r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h0
  have hs := (dist_le_iff_support L K _ dist_nonneg).mp le_rfl
  constructor
  · apply (body_le_iff_unit_support _ _).mpr
    intro u hu
    rw [scale_support _ _ (by linarith : 0 < 1 - dist L K / r)]
    linarith [(abs_le.mp (hs u hu)).1, h u hu]
  · apply (body_le_iff_unit_support _ _).mpr
    intro u hu
    rw [scale_support _ _ (by linarith : 0 < 1 + dist L K / r)]
    linarith [(abs_le.mp (hs u hu)).2, h u hu]

theorem continuousAt_boundary_area : GBoundaryAreaSpec.continuousAt_boundary_area := by
  intro n hn K hK
  obtain ⟨a, ha⟩ := hK
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let A := fun L : ConvexBody (E n) => H (↑(n-1) : ℝ) (frontier (L : Set (E n)))
  have hA : A K ≠ ∞ := (boundary_area_lt_top hn K ⟨a, ha⟩).ne
  have hscale {t : ℝ} (ht : 0 < t) :
      (interior (scaleAt a t K : Set (E n))).Nonempty := by
    rw [scale_image a ht, ← Homeomorph.image_interior]
    exact Nonempty.image _ ⟨a, ha⟩
  have ht (f : ConvexBody (E n) → ℝ) (hf : ContinuousAt f K) (he : f K = 1) :
      Tendsto (fun L => ENNReal.ofReal (f L) ^ (n-1) * A K) (𝓝 K) (𝓝 (A K)) := by
    have h1 : Tendsto (fun L => ENNReal.ofReal (f L) ^ (n-1)) (𝓝 K) (𝓝 1) := by
      have hpos : ∀ᶠ L in 𝓝 K, 0 < f L := hf.eventually (lt_mem_nhds (by rw [he]; norm_num))
      have ht : Tendsto (fun L => ENNReal.ofReal (f L ^ (n-1))) (𝓝 K) (𝓝 1) := by
        simpa [he] using ENNReal.tendsto_ofReal (hf.tendsto.pow (n-1))
      exact ht.congr' (hpos.mono fun _ h => ENNReal.ofReal_pow h.le (n-1))
    simpa using ENNReal.Tendsto.mul h1 (Or.inr hA)
      (tendsto_const_nhds (x := A K)) (Or.inr ENNReal.one_ne_top)
  have bounds : ∀ᶠ L in 𝓝 K,
      ENNReal.ofReal (1 - dist L K / r) ^ (n-1) * A K ≤ A L ∧
      A L ≤ ENNReal.ofReal (1 + dist L K / r) ^ (n-1) * A K := by
    filter_upwards [ball_mem_nhds K hr] with L hL
    have hd := mem_ball.mp hL
    have hm := sub_pos.mpr ((div_lt_one hr).mpr hd)
    have hp : 0 < 1 + dist L K / r := by positivity
    obtain ⟨h₁, h₂⟩ := scale_bounds K L hr hb hd
    have hi := (hscale hm).mono (interior_mono h₁)
    unfold A
    rw [← scale_area a hm, ← scale_area a hp]
    exact ⟨boundary_area_mono hn _ _ (hscale hm) hi h₁,
      boundary_area_mono hn _ _ hi (hscale hp) h₂⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht (fun L => 1 - dist L K / r) (by fun_prop) (by simp))
    (ht (fun L => 1 + dist L K / r) (by fun_prop) (by simp))
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

end
end A056.Geometry
