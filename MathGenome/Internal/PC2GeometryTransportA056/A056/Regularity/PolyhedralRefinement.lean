import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralRefinement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GTriangulateComplex
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeCuts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeHull

noncomputable section
open MeasureTheory A056.Geometry Metric
open scoped RealInnerProductSpace ENNReal NNReal
namespace A056.Refinement
variable {N k : ℕ} {D : Set (Set (E N))} {S T : Set (E N)}

theorem dim_eq (hc : Convex ℝ S) (hn : S.Nonempty) : dimH S = affineDim S := by
  rw [affineDim, direction_affineSpan, Real.Convex.dimH_eq_finrank_vectorSpan hc hn]

theorem support : Spec.support := by
  intro N k f P hp
  have h : IsPolytope P := by
    obtain ⟨s, hs, he⟩ := hp.1
    rw [he]
    exact isPolytope_convexHull hs
  have hi : IsPolytope (f '' P) := h.affineImage f.toAffineMap
  refine ⟨hi, ?_⟩
  have hd := dim_eq hi.1.convex ((hp.2.mono interior_subset).image f)
  rw [f.isometry.dimH_image, Real.dimH_of_nonempty_interior hp.2] at hd
  simpa [E] using hd.symm

theorem null : Spec.null := by
  intro N k S hc hd
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  have hz := hausdorffMeasure_of_dimH_lt (s := S) (d := (k : ℝ≥0)) (by
    rw [dim_eq hc hn]
    exact_mod_cast hd)
  rw [H, Measure.smul_apply]
  simp only [NNReal.coe_natCast] at hz
  rw [hz, smul_zero]

theorem overlap : Spec.overlap := by
  intro N k D hc S hs T ht ne ds dt
  rcases (S ∩ T).eq_empty_or_nonempty with he | hn
  · simp [he]
  have a := Pulling.meet hc hs ht
  have b := Pulling.meet hc ht hs
  rw [Set.inter_comm] at b
  apply null a.1
  by_cases e : S ∩ T = S
  · exact (b.dim_lt (hc.2.1 T ht).1.1.convex hn
      (fun h => ne (e.symm.trans h))).trans_eq dt
  exact (a.dim_lt (hc.2.1 S hs).1.1.convex hn e).trans_eq ds

theorem disjoint (hc : IsPolytopeComplex D) :
    D.PairwiseDisjoint (intrinsicInterior ℝ) := by
  intro S hs T ht ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h : x ∈ S ∩ T := ⟨intrinsicInterior_subset hx, intrinsicInterior_subset hy⟩
  have a : IsFace S S := ⟨(hc.2.1 S hs).1.1.convex, IsExtreme.rfl⟩
  have b : IsFace T T := ⟨(hc.2.1 T ht).1.1.convex, IsExtreme.rfl⟩
  exact ne (Set.Subset.antisymm
    ((a.subset_of_intrinsicInterior_mem (Pulling.meet hc hs ht) hx h).trans Set.inter_subset_right)
    ((b.subset_of_intrinsicInterior_mem (Pulling.meet hc ht hs) hy
      ⟨h.2,h.1⟩).trans Set.inter_subset_right))

theorem restriction (hd : IsTriangulation D T) (hs : ∀ x ∈ S, ∃ P ∈ D, P ⊆ S ∧ x ∈ P) :
    IsTriangulation (Pulling.cells D S) S := by
  refine ⟨⟨hd.1.1.subset (fun _ h => h.1), fun P h => hd.1.2.1 P h.1,
    fun P h F hf hn => ⟨hd.1.2.2.1 P h.1 F hf hn, hf.2.subset.trans h.2⟩,
    fun P h Q g => hd.1.2.2.2 P h.1 Q g.1⟩, fun P h => hd.2.1 P h.1, ?_⟩
  exact Set.Subset.antisymm (by rintro x ⟨P,hp,hx⟩; exact hp.2 hx)
    (by intro x hx; obtain ⟨P,hp,sub,h⟩ := hs x hx; exact ⟨P,⟨hp,sub⟩,h⟩)

theorem common : Spec.common := by
  intro N C L hc hp hl
  obtain ⟨R,hr,pres,_⟩ := GPolytopeCuts.common hc hp
  have ref := GPolytopeCuts.of_presentations hc hp (hr.union hl) (by
    intro P h
    obtain ⟨B,hb,e⟩ := pres P h
    exact ⟨B,hb.trans Set.subset_union_left,e⟩)
  classical
  have ord : ∀ (X : Type), ∃ r : X → X → Prop, (∀ x y, r x y ∨ r y x) ∧
      (∀ x y, r x y → r y x → x = y) ∧ (∀ x y z, r x y → r y z → r x z) := by
    intro X
    let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
    exact ⟨(· ≤ ·),le_total,fun _ _ => le_antisymm,fun _ _ _ => le_trans⟩
  obtain ⟨r,a,b,c⟩ := ord (E N)
  obtain ⟨D,hd,_,sub,tr⟩ := Pulling.triangulate r ref.1
    ⟨fun x _ y _ => a x y, fun x _ y _ => b x y, fun x _ y _ z _ => c x y z⟩
  refine ⟨D, ref.2.1 ▸ hd, ?_, ?_, ?_, disjoint hd.1⟩
  · intro S hs
    obtain ⟨F,⟨P,hp',A,_,hf,_⟩,h⟩ := sub S hs
    exact ⟨P,hp',fun x hx => (hf.2.subset (h hx)).1⟩
  · intro S hs l hl'
    obtain ⟨F,⟨P,_,A,_,hf,_⟩,h⟩ := sub S hs
    by_cases ha : l ∈ A
    · exact Or.inl fun x hx => ((hf.2.subset (h hx)).2 l (Or.inr hl')).1 ha
    exact Or.inr fun x hx => ((hf.2.subset (h hx)).2 l (Or.inr hl')).2 ha
  · intro P h F hf
    obtain ⟨B,hb,e⟩ := ref.2.2 P h F hf
    apply restriction hd
    intro x hx
    rw [← e] at hx ⊢
    obtain ⟨Q,hq,hx⟩ := hx
    have eq := (tr Q (hb.2.2 hq)).1.2.2
    obtain ⟨S,hs,hy⟩ := (show x ∈ complexSupport (Pulling.cells D Q) by rw [eq]; exact hx)
    exact ⟨S,hs.1,hs.2.trans (Set.subset_sUnion_of_mem hq),hy⟩

theorem point : Spec.point := by
  intro N x D hd
  have hx : x ∈ complexSupport (Pulling.cells D {x}) := by rw [hd.2.2]; simp
  obtain ⟨S,hs,hx⟩ := hx
  have e := Set.Subset.antisymm hs.2 (Set.singleton_subset_iff.mpr hx)
  refine ⟨Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨S,hs.1,hs.2,?_⟩,?_⟩, by simp⟩
  · simp [e,affineDim]
  · intro T ht
    exact Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨(hd.1.2.1 T ⟨ht.1,ht.2.1⟩).2, fun _ h => ht.2.1 h⟩

theorem pullback (f : E k →ᵃⁱ[ℝ] E N) (hs : IsSimplex S)
    (sub : S ⊆ Set.range f) (hd : affineDim S = k) :
    FullPolytope (f ⁻¹' S) ∧ f '' (f ⁻¹' S) = S := by
  have he := Set.image_preimage_eq_of_subset sub
  obtain ⟨A,ha,hn,_,eq⟩ := hs
  have hc : Convex ℝ S := eq.symm ▸ convex_convexHull ℝ A
  have ne : S.Nonempty := hn.mono ((subset_convexHull ℝ A).trans eq.ge)
  have np : (f ⁻¹' S).Nonempty := Set.image_nonempty.mp (he.symm ▸ ne : (f '' (f ⁻¹' S)).Nonempty)
  have cp : Convex ℝ (f ⁻¹' S) := hc.affine_preimage f.toAffineMap
  refine ⟨⟨⟨f ⁻¹' A,ha.preimage f.injective.injOn,?_⟩,?_⟩,he⟩
  · have hA : A ⊆ Set.range f := (subset_convexHull ℝ A).trans (eq.ge.trans sub)
    apply Set.image_injective.mpr f.injective
    rw [he]
    change S = f.toAffineMap '' convexHull ℝ (f ⁻¹' A)
    rw [AffineMap.image_convexHull]
    change S = convexHull ℝ (f '' (f ⁻¹' A))
    rw [Set.image_preimage_eq_of_subset hA,eq]
  · have h := f.isometry.dimH_image (f ⁻¹' S)
    rw [he,dim_eq hc ne,hd,dim_eq cp np] at h
    have e : affineDim (f ⁻¹' S) = Module.finrank ℝ (E k) := by simpa [E] using h.symm
    apply cp.interior_nonempty_iff_affineSpan_eq_top.mpr
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ (np.mono (subset_affineSpan ℝ _)) le_top
    rw [AffineSubspace.direction_top]
    exact Submodule.eq_top_of_finrank_eq e

theorem integrate (hc : IsPolytopeComplex D) (hd : ∀ S ∈ D, affineDim S ≤ k)
    (g : E N → ℝ) (hi : IntegrableOn g (complexSupport D) (H k)) :
    (∫ x in complexSupport D, g x ∂H k) =
      ∑ S ∈ hc.1.toFinset with affineDim S = k, ∫ x in S, g x ∂H k := by
  classical
  let _ := hc.1.fintype
  have hz : ∀ S ∈ D, affineDim S ≠ k → H k S = 0 :=
    fun S h ne => null (hc.2.1 S h).1.1.convex (lt_of_le_of_ne (hd S h) ne)
  have ha : Pairwise (fun S T : D => AEDisjoint (H k) S.val T.val) := by
    intro S T ne
    by_cases hs : affineDim S.val = k
    · by_cases ht : affineDim T.val = k
      · exact overlap hc _ S.property _ T.property (mt Subtype.ext ne) hs ht
      exact measure_mono_null Set.inter_subset_right (hz _ T.property ht)
    exact measure_mono_null Set.inter_subset_left (hz _ S.property hs)
  have hm : ∀ S : D, NullMeasurableSet S.val (H k) :=
    fun S => (hc.2.1 _ S.property).1.1.isClosed.measurableSet.nullMeasurableSet
  have hu : complexSupport D = ⋃ S : D, S.val := Set.sUnion_eq_iUnion
  rw [hu] at hi ⊢
  rw [integral_iUnion_ae hm ha hi, tsum_fintype]
  symm
  rw [Finset.sum_filter_of_ne, Finset.sum_subtype (p := fun S => S ∈ D)
    _ (fun _ => hc.1.mem_toFinset)]
  intro S h ne
  exact of_not_not fun b => ne (setIntegral_measure_zero g (hz S (hc.1.mem_toFinset.mp h) b))

set_option maxHeartbeats 800000 in
theorem oriented : Spec.oriented := by
  classical
  intro N k f P hp D _ tr
  let B := Pulling.cells D (f '' P)
  have hc : IsPolytopeComplex B := tr.1
  have he : complexSupport B = f '' P := tr.2.2
  obtain ⟨poly,dim⟩ := support f hp
  have bound : ∀ S ∈ B, affineDim S ≤ k := by
    intro S h
    rw [← dim]
    exact Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ h.2))
  let s := hc.1.toFinset.filter fun S => affineDim S = k
  have mem : ∀ S, S ∈ s ↔ S ∈ B ∧ affineDim S = k := by
    intro S
    simp [s]
  have pieces : ∀ S ∈ s, FullPolytope (f ⁻¹' S) ∧ f '' (f ⁻¹' S) = S := by
    intro S h
    obtain ⟨hb,hd⟩ := (mem S).mp h
    exact pullback f (tr.2.1 S hb) (hb.2.trans (Set.image_subset_range _ _)) hd
  refine ⟨s,?_,pieces,?_⟩
  · ext S
    exact (mem S).trans and_assoc
  apply ContinuousLinearMap.ext
  intro α
  let v := fun i => f.linearIsometry (EuclideanSpace.basisFun (Fin k) ℝ i)
  let g : E N → ℝ := fun x => α x v
  have cg : Continuous g := (frameVector v).continuous.comp α.continuous
  have compact : IsCompact (f '' P) :=
    isCompact_iff_isClosed_bounded.mpr ⟨poly.1.isClosed,poly.2⟩
  have hi : IntegrableOn g (complexSupport B) (H k) := by
    rw [he]
    exact cg.continuousOn.integrableOn_of_subset_isCompact compact compact.measurableSet
      Set.Subset.rfl (fullPolytope_measure_lt_top f hp).ne
  have hi' := integrate hc bound g hi
  rw [he] at hi'
  rw [polytopeCurrent_apply f P hp, ContinuousLinearMap.sum_apply]
  refine hi'.trans (Finset.sum_congr rfl ?_)
  intro S h
  rw [polytopeCurrent_apply f _ (pieces S h).1, (pieces S h).2]
  rfl

/-- The complex depends on geometric supports. The sum still uses the original
indices, including repeated supports with different frames or coefficients. -/
theorem indexed {ι : Type*} [Fintype ι] (f : ι → E k →ᵃⁱ[ℝ] E N)
    (P : ι → Set (E k)) (hp : ∀ i, FullPolytope (P i))
    {L : Set (E N × ℝ)} (hl : L.Finite) :
    ∃ D, IsTriangulation D (⋃ i, f i '' P i) ∧
      D.PairwiseDisjoint (intrinsicInterior ℝ) ∧
      (∀ S ∈ D, ∀ h ∈ L, (∀ x ∈ S, ⟪h.1, x⟫ ≤ h.2) ∨ (∀ x ∈ S, h.2 ≤ ⟪h.1, x⟫)) ∧
      (∀ i F, IsFace (f i '' P i) F → IsTriangulation (Pulling.cells D F) F) ∧
      ∃ s : ι → Finset (Set (E N)), (∀ i, (s i : Set _) = topCells D (f i '' P i) k) ∧
        (∀ i, ∀ S ∈ s i, FullPolytope (f i ⁻¹' S) ∧ f i '' (f i ⁻¹' S) = S) ∧
        ∀ n : ι → ℤ, (∑ i, n i • polytopeCurrent (f i) (P i)) =
          ∑ i, ∑ S ∈ s i, n i • polytopeCurrent (f i) (f i ⁻¹' S) := by
  let A := fun i => f i '' P i
  have poly : ∀ i, IsPolytope (A i) := fun i => (support (f i) (hp i)).1
  obtain ⟨D,tr,_,cuts,faces,disj⟩ := common (Set.finite_range A)
    (by rintro _ ⟨i,rfl⟩; exact poly i) hl
  have res := fun i => faces (A i) (Set.mem_range_self i)
  have split := fun i => oriented (f i) (hp i) tr.1.1
    (res i (A i) ⟨(poly i).1.convex,IsExtreme.rfl⟩)
  choose s hs full eq using split
  refine ⟨D,?_,disj,cuts,res,s,hs,full,?_⟩
  · simpa only [complexSupport,Set.sUnion_range,A] using tr
  intro n
  exact Finset.sum_congr rfl fun i _ => by rw [eq i,Finset.smul_sum]

end A056.Refinement
