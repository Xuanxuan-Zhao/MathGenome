import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Subdivision
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Nerve
open Set Topology Convexity P202.Cellular P202.Cellular.AbstractSimplicialComplex P202.Topology

namespace Geo0702.Spin.Subdivision

universe u v

private theorem image_support {ι : Type v} {K : AbstractSimplicialComplex ι}
    (x : K.barycentricSubdivision.Realization) {s : K.Simplex}
    (hs : s ∈ x.1.weights.support) (hmax : ∀ t ∈ x.1.weights.support, t.1 ⊆ s.1) :
    (K.subdivisionMap x).1.weights.support = s.1 := by
  rw [subdivisionMap_weights_linear]
  exact barycentricEvalWeights_support K x.1.weights x.1.nonneg x.2 hs hmax

private theorem support_eq_of_interior {ι : Type v} (L : AbstractSimplicialComplex ι)
    (c : L.Simplex) (p : L.GeometricSimplex c) (hp : p ∈ L.simplexInterior c) :
    (L.simplexChart c p).1.weights.support = c.1 := by
  apply Finset.Subset.antisymm
  · exact (mem_simplexChart_iff_support_subset L c _).mp ⟨p, rfl⟩
  · intro i hi
    apply Finsupp.mem_support_iff.mpr
    change (p.map (Subtype.val : c.1 → ι)).weights i ≠ 0
    rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective Subtype.val_injective
      p.weights (⟨i, hi⟩ : c.1)]
    exact (hp ⟨i, hi⟩).ne'

theorem chainEndpoints_conditional : Expected.chainEndpoints.{u,v} := by
  intro M ι _ _ _ U K c
  constructor
  · obtain ⟨s, hs, hmin⟩ := c.1.exists_min_image (fun t => t.1.card) c.2.1
    refine ⟨s, hs, fun t ht => ?_⟩
    rcases c.2.2 s hs t ht with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin t ht)).symm.subset
  · exact chain_has_largest c.2

theorem openChainCoordinates_conditional : Expected.openChainCoordinates.{u,v} := by
  intro M ι _ _ _ U K Sd c s hs p hp i
  let x := K.barycentricSubdivision.simplexChart c p
  have hc : x.1.weights.support = c.1 := support_eq_of_interior _ c p hp
  have he := image_support x (s := s) (by rw [hc]; exact hs.1)
    (fun t ht => hs.2 t (hc ▸ ht))
  change 0 < (K.subdivisionMap x).1.weights i ↔ i ∈ s.1
  rw [← he, Finsupp.mem_support_iff]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne ((K.subdivisionMap x).1.nonneg i) h.symm⟩

theorem closedChainCarrier_conditional : Expected.closedChainCarrier.{u,v} := by
  intro M ι _ _ _ U K Sd c d s hs hd
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (mem_simplexChart_iff_support_subset K.barycentricSubdivision d x).mp hx
  obtain ⟨t, ht, hmax⟩ := chain_has_largest x.2
  exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨hs.2 t (hd (hx' ht)),
    (mem_simplexChart_iff_support_subset K t _).mpr (image_support x ht hmax).subset⟩⟩

theorem faceStarInclusion_conditional : Expected.faceStarInclusion.{u,v} := by
  intro M ι _ _ _ U K c d s t hs ht hd x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  obtain ⟨hta, hxa⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨(hs.2 t (hd ht.1)).trans hta, hxa⟩⟩

open private restrictVertices restrictVertices_finite from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation

/-- Over one closed simplex, the preimages are carried by a finite subcomplex. -/
private theorem subdivision_inverse_continuous {V : Type v} (K : AbstractSimplicialComplex V)
    (e : K.barycentricSubdivision.Realization ≃ K.Realization)
    (he : (e : K.barycentricSubdivision.Realization → K.Realization) = K.subdivisionMap) :
    Continuous e.symm := by
  classical
  rw [realization_continuous_iff]
  intro s
  let Sd := K.barycentricSubdivision
  let F : Finset K.Simplex :=
    s.1.powerset.attach.biUnion (fun t => if h : t.1 ∈ K.simplices then {⟨t.1, h⟩} else ∅)
  have hF (t : K.Simplex) (ht : t.1 ⊆ s.1) : t ∈ F := by
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨t.1, Finset.mem_powerset.mpr ht⟩, Finset.mem_attach _ _, ?_⟩
    simp [t.2]
  let J := restrictVertices Sd F
  let : CompactSpace J.Realization :=
    ⟨finiteRealization_compact J (restrictVertices_finite Sd F)⟩
  let : T2Space K.Realization := simplicialHausdorff K
  let hi : J.simplices ⊆ Sd.simplices := fun _ ht => ht.1
  let i : J.Realization → Sd.Realization := inclusionRealization hi
  have hi' : Continuous i := inclusionRealization_continuous hi
  let f : K.GeometricSimplex s → J.Realization := fun p =>
    let x := e.symm (K.simplexChart s p)
    ⟨x.1, x.2, by
      obtain ⟨a, ha, hmax⟩ := chain_has_largest x.2
      have hx : K.subdivisionMap x = K.simplexChart s p := by
        rw [← he]
        exact e.apply_symm_apply _
      have hsub : (K.subdivisionMap x).1.weights.support ⊆ s.1 := by
        rw [hx]
        exact (mem_simplexChart_iff_support_subset K s _).mp ⟨p, rfl⟩
      rw [image_support x ha hmax] at hsub
      exact fun t ht => hF t ((hmax t ht).trans hsub)⟩
  have hEmb : IsClosedEmbedding (e ∘ i) := by
    apply Continuous.isClosedEmbedding
    · rw [he]
      exact (subdivisionMap_continuous K).comp hi'
    · exact e.injective.comp (fun _ _ h => Subtype.ext (congrArg (fun z : Sd.Realization => z.1) h))
  have hf : Continuous f := by
    apply hEmb.isEmbedding.continuous_iff.mpr
    have hcomp : (e ∘ i) ∘ f = K.simplexChart s := by
      funext p
      exact e.apply_symm_apply (K.simplexChart s p)
    rw [hcomp]
    exact continuous_simplexChart K s
  exact hi'.comp hf

theorem subdivisionHomeomorphism_conditional : Expected.subdivisionHomeomorphism.{u,v} := by
  intro M ι _ _ _ U
  let K := Nerve.nerve U.sets
  let e := Equiv.ofBijective K.subdivisionMap
    ⟨subdivisionMap_injective K, subdivisionMap_surjective K⟩
  exact ⟨⟨e, subdivisionMap_continuous K, subdivision_inverse_continuous K e rfl⟩, rfl⟩

private theorem closedStar_compact {V : Type v} (K : AbstractSimplicialComplex V)
    (s : K.Simplex) [Finite {t : K.Simplex // s.1 ⊆ t.1}] :
    IsCompact (closedStar K s) := by
  have he : closedStar K s =
      ⋃ t : {t : K.Simplex // s.1 ⊆ t.1}, range (K.simplexChart t.1) := by
    ext x
    simp only [closedStar, mem_iUnion]
    exact ⟨fun ⟨t, hst, hx⟩ => ⟨⟨t, hst⟩, hx⟩, fun ⟨t, hx⟩ => ⟨t.1, t.2, hx⟩⟩
  rw [he]
  exact isCompact_iUnion fun t => isCompact_range (continuous_simplexChart K t.1)

private theorem barycenter_support {V : Type v} (K : AbstractSimplicialComplex V)
    (s : K.Simplex) : (K.simplexBarycenter s).weights.support = s.1 := by
  ext i
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hi
    by_contra h
    exact hi (StdSimplex.subBarycenter_weights_apply_eq_zero s.1 (K.nonempty _ s.2) i h)
  · intro hi
    rw [simplexBarycenter_weight_of_mem K s hi]
    exact inv_ne_zero (by exact_mod_cast (K.nonempty _ s.2).card_ne_zero)

private noncomputable def interpolate {V : Type v} (p q : StdSimplex ℝ V) (t : unitInterval) :
    StdSimplex ℝ V :=
  convexCombPair (1 - (t : ℝ)) (t : ℝ) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 _) p q

private theorem interpolate_weight {V : Type v} (p q : StdSimplex ℝ V)
    (t : unitInterval) (i : V) :
    (interpolate p q t).weights i = (1 - (t : ℝ)) * p.weights i + (t : ℝ) * q.weights i := by
  simp only [interpolate, StdSimplex.weights_convexCombPair, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]

private theorem closedStar_linear_contraction {V : Type v} (K : AbstractSimplicialComplex V)
    (s : K.Simplex) [Finite {t : K.Simplex // s.1 ⊆ t.1}] :
    IsClosed (closedStar K s) ∧
    ∃ (b : closedStar K s) (H : C(unitInterval × closedStar K s, closedStar K s)),
      b.1.1 = K.simplexBarycenter s ∧
      (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = b) ∧
      ∀ t x i, (H (t, x)).1.1.weights i =
        (1 - (t : ℝ)) * x.1.1.weights i + (t : ℝ) * b.1.1.weights i := by
  let : T2Space K.Realization := simplicialHausdorff K
  have hcompact := closedStar_compact K s
  let : CompactSpace (closedStar K s) := isCompact_iff_compactSpace.mp hcompact
  let b₀ : K.Realization := ⟨K.simplexBarycenter s, by rw [barycenter_support]; exact s.2⟩
  let b : closedStar K s := ⟨b₀, mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨Finset.Subset.refl _,
    (mem_simplexChart_iff_support_subset K s b₀).mpr (barycenter_support K s).subset⟩⟩⟩
  let H : unitInterval × closedStar K s → closedStar K s := fun (t, x) => by
    let p := interpolate x.1.1 b.1.1 t
    have hcarrier : ∃ a : K.Simplex, s.1 ⊆ a.1 ∧ p.weights.support ⊆ a.1 := by
      obtain ⟨a, ha⟩ := mem_iUnion.mp x.2
      obtain ⟨hsa, hxa⟩ := mem_iUnion.mp ha
      have hx := (mem_simplexChart_iff_support_subset K a x.1).mp hxa
      refine ⟨a, hsa, fun i hi => ?_⟩
      by_contra h
      have hx₀ := Finsupp.notMem_support_iff.mp (fun h' => h (hx h'))
      have hb₀ : b.1.1.weights i = 0 := by
        apply Finsupp.notMem_support_iff.mp
        exact fun h' => h (hsa ((barycenter_support K s).subset h'))
      exact (Finsupp.mem_support_iff.mp hi) (by
        rw [show p = interpolate x.1.1 b.1.1 t from rfl, interpolate_weight, hx₀, hb₀]
        simp)
    have hp : p.weights.support ∈ K.simplices := by
      obtain ⟨a, _, ha⟩ := hcarrier
      exact K.face a.2 ha p.support_weights_nonempty
    refine ⟨⟨p, hp⟩, ?_⟩
    obtain ⟨a, hs, ha⟩ := hcarrier
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hs,
      (mem_simplexChart_iff_support_subset K a _).mpr ha⟩⟩
  have hweights (t : unitInterval) (x : closedStar K s) (i : V) :
      (H (t, x)).1.1.weights i =
        (1 - (t : ℝ)) * x.1.1.weights i + (t : ℝ) * b.1.1.weights i :=
    interpolate_weight _ _ _ _
  let coords : closedStar K s → (V → ℝ) := fun x i => x.1.1.weights i
  -- Compactness of the star lets us test continuity using barycentric coordinates.
  have hcoords : IsClosedEmbedding coords := by
    apply Continuous.isClosedEmbedding
    · exact continuous_pi (fun i => (continuous_realization_weight K i).comp continuous_subtype_val)
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      ext i
      exact congrFun h i
  have hH : Continuous H := by
    apply hcoords.isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro i
    have h : (fun z => (coords (H z)) i) = fun z : unitInterval × closedStar K s =>
        (1 - (z.1 : ℝ)) * z.2.1.1.weights i + (z.1 : ℝ) * b.1.1.weights i := by
      funext z
      exact hweights z.1 z.2 i
    change Continuous (fun z => coords (H z) i)
    rw [h]
    have ht : Continuous (fun z : unitInterval × closedStar K s => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : unitInterval × closedStar K s => z.2.1.1.weights i) :=
      (continuous_realization_weight K i).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  refine ⟨hcompact.isClosed, b, ⟨H, hH⟩, rfl, ?_, ?_, hweights⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simpa using hweights 0 x i
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simpa using hweights 1 x i

theorem closedStarContraction_conditional (h : Nerve.Expected.locallyFiniteNerve.{u,v}) :
    Expected.closedStarContraction.{u,v} := by
  intro M ι _ _ _ U K s
  obtain ⟨i, hi⟩ := K.nonempty s.1 s.2
  let : Finite {t : Finset ι | t ∈ K.simplices ∧ i ∈ t} := (h U i).to_subtype
  let : Finite {t : K.Simplex // s.1 ⊆ t.1} :=
    Finite.of_injective
      (fun t : {t : K.Simplex // s.1 ⊆ t.1} =>
        (⟨t.1.1, t.1.2, t.2 hi⟩ : {a : Finset ι | a ∈ K.simplices ∧ i ∈ a}))
      (fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun a : {a : Finset ι | a ∈ K.simplices ∧ i ∈ a} => a.1) hab)))
  exact closedStar_linear_contraction K s

end Geo0702.Spin.Subdivision

universe v8_closure_f627b434147a1285_u0 v8_closure_f627b434147a1285_u1
theorem _root_.«Geo0702».«Spin».«Subdivision».«chainEndpoints» : _root_.«Geo0702».«Spin».«Subdivision».«Expected».«chainEndpoints».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1} :=
  @_root_.«Geo0702».«Spin».«Subdivision».«chainEndpoints_conditional».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1}
theorem _root_.«Geo0702».«Spin».«Subdivision».«closedChainCarrier» : _root_.«Geo0702».«Spin».«Subdivision».«Expected».«closedChainCarrier».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1} :=
  @_root_.«Geo0702».«Spin».«Subdivision».«closedChainCarrier_conditional».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1}
theorem _root_.«Geo0702».«Spin».«Subdivision».«closedStarContraction» : _root_.«Geo0702».«Spin».«Subdivision».«Expected».«closedStarContraction».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1} :=
  @_root_.«Geo0702».«Spin».«Subdivision».«closedStarContraction_conditional».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1} (@_root_.«Geo0702».«Spin».«Nerve».«locallyFiniteNerve».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1})
theorem _root_.«Geo0702».«Spin».«Subdivision».«faceStarInclusion» : _root_.«Geo0702».«Spin».«Subdivision».«Expected».«faceStarInclusion».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1} :=
  @_root_.«Geo0702».«Spin».«Subdivision».«faceStarInclusion_conditional».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1}
theorem _root_.«Geo0702».«Spin».«Subdivision».«openChainCoordinates» : _root_.«Geo0702».«Spin».«Subdivision».«Expected».«openChainCoordinates».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1} :=
  @_root_.«Geo0702».«Spin».«Subdivision».«openChainCoordinates_conditional».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1}
theorem _root_.«Geo0702».«Spin».«Subdivision».«subdivisionHomeomorphism» : _root_.«Geo0702».«Spin».«Subdivision».«Expected».«subdivisionHomeomorphism».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1} :=
  @_root_.«Geo0702».«Spin».«Subdivision».«subdivisionHomeomorphism_conditional».{v8_closure_f627b434147a1285_u0, v8_closure_f627b434147a1285_u1}
