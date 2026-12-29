import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyVolumeInduction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetDerivative
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_03
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.MvPolynomial

noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open scoped Pointwise RealInnerProductSpace NNReal
universe u v
namespace A056.Geometry
open private sum_identities full_dir normals_eq from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type v} [Fintype ι]

omit [FiniteDimensional ℝ V] [Fintype ι] in
private lemma coe_sum (P : ι → ConvexBody V) (s : Finset ι) :
    ((∑ i ∈ s, P i : ConvexBody V) : Set V) = ∑ i ∈ s, (P i : Set V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ConvexBody.coe_add, ih]

private def projected (K : ConvexBody V) (w : V) : ConvexBody (ℝ ∙ w)ᗮ :=
  let f := (ℝ ∙ w)ᗮ.orthogonalProjectionOnto
  ⟨f '' supportFace K w, (supportFace_isFace K w).1.linear_image f.toLinearMap,
    (K.isCompact.inter_right (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const)).image f.continuous, (supportFace_nonempty K w).image f⟩

private lemma projected_poly (K : ConvexBody V) (h : IsPolytope (K : Set V)) (w : V) :
    IsPolytope (projected K w : Set (ℝ ∙ w)ᗮ) :=
  IsPolytope.affineImage (ℝ ∙ w)ᗮ.orthogonalProjectionOnto.toLinearMap.toAffineMap
    (P := supportFace K w) ⟨face_polyhedral h.1 (supportFace_isFace K w),
      h.2.subset (supportFace_isFace K w).2.subset⟩

private lemma projected_sum (P : ι → ConvexBody V) (w : V) (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    projected (∑ i, t i • P i) w = ∑ i, t i • projected (P i) w := by
  let f := (ℝ ∙ w)ᗮ.orthogonalProjectionOnto
  apply SetLike.coe_injective
  change f '' supportFace _ _ = _
  rw [(sum_identities Finset.univ P t ht w).1, coe_sum]
  suffices ∀ s : Finset ι, f '' (∑ i ∈ s, t i • supportFace (P i) w) =
      ∑ i ∈ s, ((t i • projected (P i) w : ConvexBody _) : Set _) from this _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Set.image_add, ih, ConvexBody.coe_smul,
      Set.image_smul_comm f _ _ (fun x => map_smul f _ x)]
    rfl

private lemma projected_slice (K : ConvexBody V) (w : V) (hw : ‖w‖ = 1) :
    (projected K w : Set (ℝ ∙ w)ᗮ) =
      {y : (ℝ ∙ w)ᗮ | (y : V) + bodySupport K w • w ∈ K} := by
  have e (x : V) (hx : x ∈ supportFace K w) :
      ((ℝ ∙ w)ᗮ.orthogonalProjectionOnto x : V) = x - bodySupport K w • w := by
    change (ℝ ∙ w)ᗮ.starProjection x = _
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
      real_inner_comm, hx.2, hw]
    simp
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simp only [Set.mem_ofPred_eq, e x hx, sub_add_cancel]
    exact hx.1
  · intro hy
    have h : (y : V) + bodySupport K w • w ∈ supportFace K w := by
      refine ⟨hy, ?_⟩
      rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
      simp
    exact ⟨_, h, Subtype.ext ((e _ h).trans (add_sub_cancel_right _ _))⟩

private def linSupport (P : ι → ConvexBody V) (w : V) : MvPolynomial ι ℝ :=
  ∑ i, C (bodySupport (P i) w) * X i

omit [FiniteDimensional ℝ V] in
private lemma linHom (P : ι → ConvexBody V) (w : V) :
    (linSupport P w).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

private lemma linEval (P : ι → ConvexBody V) (w : V) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    eval t (linSupport P w) = bodySupport (∑ i, t i • P i) w := by
  classical
  unfold linSupport
  rw [map_sum]
  suffices ∀ s : Finset ι, ∑ i ∈ s, eval t (C (bodySupport (P i) w) * X i) =
      bodySupport (∑ i ∈ s, t i • P i) w from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    obtain ⟨x,hx,e⟩ := (support_max (0 : ConvexBody V) w).1
    have : x = 0 := hx
    simpa [this] using e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, support_add, support_smul _ _ (ht i),
      ih, map_mul, eval_C, eval_X, mul_comm]

variable [MeasurableSpace V] [BorelSpace V]

private lemma pointVol (hd : Module.finrank ℝ V = 0) (K : ConvexBody V) :
    volume.real (K : Set V) = 1 := by
  let e : V ≃ₗᵢ[ℝ] E 0 := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  have h := e.symm.measurePreserving.measure_preimage K.isCompact.measurableSet.nullMeasurableSet
  change euclideanVolume 0 _ = _ at h
  obtain ⟨x,hx⟩ := K.nonempty
  have hz : (0 : E 0) ∈ e.symm ⁻¹' (K : Set V) := by
    rw [Subsingleton.elim (0 : E 0) (e x)]
    simpa using hx
  rw [euclideanVolume_zero, Measure.dirac_apply_of_mem hz] at h
  simp [Measure.real, ← h]

private lemma intervalVol (e : V ≃ₗᵢ[ℝ] ℝ) (K : ConvexBody V) :
    volume.real (K : Set V) = bodySupport K (e.symm 1) + bodySupport K (-e.symm 1) := by
  let w := e.symm 1
  have hw (x : V) : ⟪x,w⟫ = e x := by
    rw [← e.inner_map_map, show e w = 1 from e.apply_symm_apply _, Real.inner_apply, mul_one]
  obtain ⟨a,ha,ea⟩ := (support_max K (-w)).1
  obtain ⟨b,hb,eb⟩ := (support_max K w).1
  change ⟪a,-w⟫ = _ at ea
  change ⟪b,w⟫ = _ at eb
  rw [inner_neg_right, hw] at ea
  rw [hw] at eb
  have le (x : V) (hx : x ∈ K) : e x ∈ Set.Icc (e a) (e b) := by
    have h := inner_le_bodySupport hx (-w)
    rw [inner_neg_right, hw, ← ea] at h
    exact ⟨neg_le_neg_iff.mp h, by rw [eb, ← hw]; exact inner_le_bodySupport hx _⟩
  have he : (K : Set V) = e ⁻¹' Set.Icc (e a) (e b) := by
    ext x
    refine ⟨le x, fun hx => ?_⟩
    obtain ⟨y,hy,hyx⟩ := (K.convex.linear_image e.toLinearEquiv.toLinearMap).ordConnected.out
      (show e a ∈ e '' (K : Set V) from ⟨a,ha,rfl⟩) ⟨b,hb,rfl⟩ hx
    exact e.injective hyx ▸ hy
  change _ = bodySupport K w + bodySupport K (-w)
  rw [Measure.real, he, e.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (le b hb).1), ← eb, ← ea, sub_eq_add_neg]

private lemma radial (K : ConvexBody V) (hp : IsPolytope (K : Set V))
    (hd : 2 ≤ Module.finrank ℝ V) (hf : affineDirection (K : Set V) = ⊤)
    {J : Type} [Fintype J] (w : J → V) (hinj : Function.Injective w)
    (hw : Set.range w = facetNormals K) :
    (Module.finrank ℝ V : ℝ) * volume.real (K : Set V) =
      ∑ j, bodySupport K (w j) * volume.real (projected K (w j) : Set (ℝ ∙ w j)ᗮ) := by
  have hu (j : J) : ‖w j‖ = 1 :=
    (show w j ∈ facetNormals K by rw [← hw]; exact Set.mem_range_self _).1
  have hi : (interior (K : Set V)).Nonempty :=
    K.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        (K.nonempty.mono (subset_affineSpan ℝ (K : Set V)))).mp hf)
  have he : rowPolyhedron w (fun j => bodySupport K (w j)) = (K : Set V) := by
    ext x
    constructor
    · intro hx
      apply mem_of_facetNormals hp hf
      rw [← hw]
      rintro _ ⟨j,rfl⟩
      rw [real_inner_comm]
      exact hx j
    · intro hx j
      rw [real_inner_comm]
      exact inner_le_bodySupport hx _
  have h := (offsetDerivative w (fun j => bodySupport K (w j)) hd hinj hu
    (he.symm ▸ K.isBounded) (by rw [he]; exact hi)).2
  rw [he] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by rw [projected_slice K _ (hu j)]; rfl

omit [MeasurableSpace V] [BorelSpace V] in
private lemma weighted_poly (P : ι → ConvexBody V) (hp : ∀ i, IsPolytope (P i : Set V))
    (t : ι → ℝ) : IsPolytope ((∑ i, t i • P i : ConvexBody V) : Set V) := by
  rw [coe_sum]
  exact IsPolytope.sum _ _ fun i _ =>
    (hp i).affineImage (t i • (LinearMap.id : V →ₗ[ℝ] V)).toAffineMap

private lemma extend_weights (P : ι → ConvexBody V) (p : MvPolynomial ι ℝ)
    (h : ∀ t : ι → ℝ, (∀ i, 0 < t i) →
      volume.real ((∑ i, t i • P i : ConvexBody V) : Set V) = eval t p)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    volume.real ((∑ i, t i • P i : ConvexBody V) : Set V) = eval t p := by
  classical
  let r (x : ℝ) (i : ι) : ℝ≥0 := (t i + x).toNNReal
  let a (x : ℝ) (i : ι) : ℝ := r x i
  have hr (i : ι) : Continuous (fun x => r x i) :=
    continuous_real_toNNReal.comp (continuous_const.add continuous_id)
  have ha : Continuous a := continuous_pi fun i => NNReal.continuous_coe.comp (hr i)
  let K (x : ℝ) := ∑ i, a x i • P i
  have hc (s : Finset ι) : Continuous (fun x => ∑ i ∈ s, a x i • P i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ConvexBody V)))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact continuous_body_add.comp ((continuous_body_smul.comp
        ((hr i).prodMk (continuous_const (y := P i)))).prodMk ih)
  have hv : Tendsto (fun x => volume.real (K x : Set V)) (𝓝[>] 0)
      (𝓝 (volume.real (K 0 : Set V))) :=
    (ENNReal.tendsto_toReal (K 0).isCompact.measure_lt_top.ne).comp
      ((continuous_body_volume.comp (show Continuous K from hc _)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  have he : (fun x => volume.real (K x : Set V)) =ᶠ[𝓝[>] 0] fun x => eval (a x) p := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply h
    intro i
    have pos := add_pos_of_nonneg_of_pos (ht i) (show 0 < x from hx)
    simpa [a,r,Real.coe_toNNReal _ pos.le] using pos
  have eq := tendsto_nhds_unique (hv.congr' he)
    (((continuous_eval p).comp ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h0 : a 0 = t := funext fun i => by simp [a,r,ht i]
  change volume.real (K 0 : Set V) = eval (a 0) p at eq
  unfold K at eq
  rwa [h0] at eq

private lemma positive_polynomial (n : ℕ) (hd : Module.finrank ℝ V = n)
    (P : ι → ConvexBody V) (hp : ∀ i, IsPolytope (P i : Set V)) :
    ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous n ∧
      ∀ t : ι → ℝ, (∀ i, 0 < t i) →
        volume.real ((∑ i, t i • P i : ConvexBody V) : Set V) = eval t p := by
  classical
  induction n generalizing V with
  | zero =>
    exact ⟨1, isHomogeneous_one _ _, fun t _ => (pointVol hd _).trans (map_one _).symm⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      let e : V ≃ₗᵢ[ℝ] ℝ := ((stdOrthonormalBasis ℝ V).reindex
        (finCongr (hd.trans (Module.finrank_self ℝ).symm))).repr.trans
          (stdOrthonormalBasis ℝ ℝ).repr.symm
      refine ⟨linSupport P (e.symm 1) + linSupport P (-e.symm 1),
        (linHom _ _).add (linHom _ _), fun t ht => ?_⟩
      rw [map_add, linEval _ _ _ (fun i => (ht i).le), linEval _ _ _ (fun i => (ht i).le)]
      exact intervalVol e _
    let K (t : ι → ℝ) := ∑ i, t i • P i
    let b : ι → ℝ := fun _ => 1
    have hb (i : ι) : 0 < b i := one_pos
    have dir (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
        affineDirection (K t : Set V) = affineDirection (K b : Set V) :=
      (sum_identities Finset.univ P t ht 0).2.2.trans
        (sum_identities Finset.univ P b hb 0).2.2.symm
    by_cases hf : affineDirection (K b : Set V) = ⊤
    · have hfinit := facetNormals_finite (weighted_poly P hp b) hf
      let S := facetNormals (K b)
      let : Fintype S := hfinit.fintype
      let J := Fin (Fintype.card S)
      let e : J ≃ S := (Fintype.equivFin S).symm
      let w : J → V := fun j => (e j).val
      have hu (j : J) : ‖w j‖ = 1 := (e j).property.1
      have : Fact (Module.finrank ℝ V = n + 1) := ⟨hd⟩
      have step (j : J) := ih (V := ↥(ℝ ∙ w j)ᗮ)
        (Submodule.finrank_orthogonal_span_singleton (show w j ≠ 0 by
          intro h0; simpa [h0] using hu j))
        (fun i => projected (P i) (w j)) (fun i => projected_poly _ (hp i) _)
      choose q hq ev using step
      let d : ℝ := Module.finrank ℝ V
      refine ⟨C d⁻¹ * ∑ j, q j * linSupport P (w j),
        (IsHomogeneous.sum _ _ _ fun j _ => (hq j).mul (linHom _ _)).C_mul _, ?_⟩
      intro t ht
      have hw : Set.range w = facetNormals (K t) := by
        rw [normals_eq (P := K t) (Q := K b) (dir t ht) (fun z =>
          (sum_identities Finset.univ P t ht z).2.1.trans
            (sum_identities Finset.univ P b hb z).2.1.symm)]
        exact Set.Subset.antisymm (Set.range_subset_iff.mpr fun j => (e j).property)
          (fun x hx => ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩)
      have hrad := radial (K t) (weighted_poly P hp t) (by omega) ((dir t ht).trans hf)
        w (Subtype.val_injective.comp e.injective) hw
      rw [map_mul, eval_C, map_sum]
      have hd0 : d ≠ 0 := by unfold d; rw [hd]; positivity
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hd0]
      change _ = (Module.finrank ℝ V : ℝ) * volume.real (K t : Set V)
      rw [hrad]
      apply Finset.sum_congr rfl
      intro j _
      unfold K
      rw [map_mul, linEval _ _ _ (fun i => (ht i).le), projected_sum P _ t ht,
        ev j t ht, mul_comm]
    · refine ⟨0, isHomogeneous_zero _ _ _, ?_⟩
      intro t ht
      have hz : volume (K t : Set V) = 0 := by
        by_contra h
        exact hf ((dir t ht).symm.trans (full_dir
          ((volume_pos_iff_interior_nonempty _ (K t).isCompact (K t).convex).mp
            (pos_iff_ne_zero.mpr h))))
      change volume.real (K t : Set V) = _
      rw [Measure.real, hz, ENNReal.toReal_zero, map_zero]

/-- The volume polynomial for a finite family of polytopes, including lower-dimensional sums. -/
theorem polytope_volume_polynomial {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ι : Type v} [Fintype ι]
    (P : ι → ConvexBody V)
    (hp : ∀ i, IsPolytope (P i : Set V)) :
    ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous (Module.finrank ℝ V) ∧
      ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) →
        volume.real ((∑ i, t i • P i : ConvexBody V) : Set V) = eval t p := by
  obtain ⟨p, hhom, h⟩ := positive_polynomial _ rfl P hp
  exact ⟨p, hhom, extend_weights P p h⟩

end A056.Geometry
