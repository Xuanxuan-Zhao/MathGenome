import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Nerve
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.LocallyFinite

open Set Filter Topology P202.Cellular Convexity

namespace Geo0702.Spin.Nerve

universe u v

theorem countableNerve : Expected.countableNerve.{u, v} := by
  intro M ι _ _ _ U
  obtain ⟨I, hI, hcov⟩ := isLindelof_univ.elim_countable_subcover U.sets U.isOpen
    U.covers.ge
  have hmeet (i : ι) : { j | (U.sets j ∩ closure (U.sets i)).Nonempty }.Finite :=
    U.locallyFinite.finite_nonempty_inter_compact (U.compact_closure i)
  have hi : (univ : Set ι).Countable := by
    refine (hI.biUnion fun i _ => (hmeet i).countable).mono ?_
    intro j _
    obtain ⟨x, hx⟩ := U.nonempty j
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    exact mem_iUnion₂.mpr ⟨i, hi, x, hx, subset_closure hxi⟩
  have : Countable ι := countable_univ_iff.mp hi
  exact ⟨inferInstance, Set.to_countable _⟩

theorem locallyFiniteNerve : Expected.locallyFiniteNerve.{u, v} := by
  classical
  intro M ι _ _ _ U i
  let F := (U.locallyFinite.finite_nonempty_inter_compact (U.compact_closure i)).toFinset
  refine (F.powerset.finite_toSet).subset ?_
  intro s hs
  apply Finset.mem_powerset.mpr
  intro j hj
  obtain ⟨x, hx⟩ := hs.1.2
  exact (Set.Finite.mem_toFinset _).mpr ⟨x, hx j hj, subset_closure (hx i hs.2)⟩

theorem nerveCW : Expected.nerveCW.{u, v} := by
  intro M ι _ _ _ U
  exact P202.Topology.simplicialRealizationCW (nerve U.sets)

theorem emptyNerve : Expected.emptyNerve.{u, v} := by
  intro M ι _ _ _ _ U
  refine ⟨⟨fun i => (U.nonempty i).elim fun x _ => isEmptyElim x⟩, ?_, ?_⟩
  · exact eq_empty_iff_forall_notMem.mpr fun _ hs => hs.2.elim fun x _ => isEmptyElim x
  · exact ⟨fun p => p.2.2.elim fun x _ => isEmptyElim x⟩

section Realization

variable {V : Type v} (K : AbstractSimplicialComplex V)

private def coordinates (x : K.Realization) : V → ℝ := x.1.weights

private theorem coordinates_injective : Function.Injective (coordinates K) := by
  intro x y h
  exact Subtype.ext (StdSimplex.ext (Finsupp.ext (congrFun h)))

private theorem continuous_coordinates : Continuous (coordinates K) := by
  change Continuous[⨆ s : K.Simplex,
    TopologicalSpace.coinduced (K.simplexChart s) inferInstance, _] (coordinates K)
  rw [continuous_iSup_dom]
  intro s
  rw [continuous_coinduced_dom]
  apply continuous_pi
  intro v
  exact (StdSimplex.continuous_weights_apply (R := ℝ) v).comp
    (StdSimplex.continuous_map ℝ (Subtype.val : s.1 → V))

private theorem mem_vertexStar_iff {i : V} {x : K.Realization} :
    x ∈ vertexStar K i ↔ i ∈ x.1.weights.support := by
  rw [Finsupp.mem_support_iff]
  exact (x.1.nonneg i).lt_iff_ne'

private theorem isOpen_vertexStar (i : V) : IsOpen (vertexStar K i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp (continuous_coordinates K))

private theorem star_cover : (⋃ i, vertexStar K i) = univ := by
  refine iUnion_eq_univ_iff.mpr fun x => ?_
  obtain ⟨i, hi⟩ := K.nonempty _ x.2
  exact ⟨i, (mem_vertexStar_iff K).2 hi⟩

private theorem support_subset_of_starIntersection {s : Finset V} {x : K.Realization}
    (hx : x ∈ starIntersection K s) : s ⊆ x.1.weights.support :=
  fun i hi => (mem_vertexStar_iff K).1 (hx i hi)

private theorem vertexStar_in_face_union (i : V) :
    vertexStar K i ⊆ ⋃ s : {s : K.Simplex // i ∈ s.1.1}, range (K.simplexChart s.1) := by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨⟨x.1.weights.support, x.2⟩, (mem_vertexStar_iff K).1 hx⟩,
    (P202.Topology.simplicialChart_range K _ x).2 Subset.rfl⟩

private theorem finite_incident
    (hK : ∀ i, {s ∈ K.simplices | i ∈ s}.Finite) (i : V) :
    Finite {s : K.Simplex // i ∈ s.1.1} :=
  letI := (hK i).to_subtype
  Finite.of_injective (fun s => (⟨s.1.1, s.1.2, s.2⟩ : {s ∈ K.simplices | i ∈ s}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : {s ∈ K.simplices | i ∈ s} => z.1) h)))

/-- Local finiteness lets the coordinate topology detect every weakly closed set. -/
private theorem coordinates_embedding
    (hK : ∀ i, {s ∈ K.simplices | i ∈ s}.Finite) : IsEmbedding (coordinates K) := by
  let e := rangeFactorization (coordinates K)
  have he : Continuous e := (continuous_coordinates K).rangeFactorization
  let piece (s : K.Simplex) := range (e ∘ K.simplexChart s)
  have hlf : LocallyFinite piece := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨i, hi⟩ := K.nonempty _ x.2
    let W : Set (range (coordinates K)) := {z | 0 < z.1 i}
    have hW : IsOpen W := isOpen_lt continuous_const
      ((continuous_apply i).comp continuous_subtype_val)
    let : Finite {s : K.Simplex // i ∈ s.1.1} := finite_incident K hK i
    refine ⟨W, hW.mem_nhds ((mem_vertexStar_iff K).2 hi),
      (finite_range (Subtype.val : {s : K.Simplex // i ∈ s.1.1} → K.Simplex)).subset ?_⟩
    rintro s ⟨_, ⟨y, rfl⟩, hy⟩
    have hy' : K.simplexChart s y ∈ vertexStar K i := hy
    have hsub := (P202.Topology.simplicialChart_range K s (K.simplexChart s y)).1
      (mem_range_self y)
    exact ⟨⟨s, hsub ((mem_vertexStar_iff K).1 hy')⟩, rfl⟩
  have hc : IsClosedMap e := by
    intro A hA
    let part (s : K.Simplex) := (e ∘ K.simplexChart s) '' ((K.simplexChart s) ⁻¹' A)
    have hp (s : K.Simplex) : IsCompact (part s) :=
      ((hA.preimage (P202.Topology.simplicialChartContinuous K s)).isCompact).image
        (he.comp (P202.Topology.simplicialChartContinuous K s))
    have hclosed := (hlf.subset (fun s => image_subset_range _ _ :
      ∀ s, part s ⊆ piece s)).isClosed_iUnion (fun s => (hp s).isClosed)
    have hEq : e '' A = ⋃ s, part s := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        let s : K.Simplex := ⟨x.1.weights.support, x.2⟩
        obtain ⟨t, ht⟩ := (P202.Topology.simplicialChart_range K s x).2 Subset.rfl
        exact mem_iUnion.mpr ⟨s, t, by simpa only [mem_preimage, ht] using hx, congrArg e ht⟩
      · intro hz
        obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.mp hz
        exact ⟨K.simplexChart s t, ht, rfl⟩
    exact hEq ▸ hclosed
  exact IsEmbedding.subtypeVal.comp
    (IsClosedEmbedding.of_continuous_injective_isClosedMap he
      (fun _ _ h => coordinates_injective K (congrArg Subtype.val h)) hc).isEmbedding

private theorem weaklyLocallyCompact
    (hK : ∀ i, {s ∈ K.simplices | i ∈ s}.Finite) : WeaklyLocallyCompactSpace K.Realization := by
  constructor
  intro x
  obtain ⟨i, hi⟩ := K.nonempty _ x.2
  let : Finite {s : K.Simplex // i ∈ s.1.1} := finite_incident K hK i
  exact ⟨_, isCompact_iUnion (fun s : {s : K.Simplex // i ∈ s.1.1} =>
    isCompact_range (P202.Topology.simplicialChartContinuous K s.1)),
    mem_of_superset ((isOpen_vertexStar K i).mem_nhds ((mem_vertexStar_iff K).2 hi))
      (vertexStar_in_face_union K i)⟩

private theorem locallyFinite_vertexStars
    (hK : ∀ i, {s ∈ K.simplices | i ∈ s}.Finite) : LocallyFinite (vertexStar K) := by
  intro x
  obtain ⟨i, hi⟩ := K.nonempty _ x.2
  let : Finite {s : K.Simplex // i ∈ s.1.1} := finite_incident K hK i
  refine ⟨vertexStar K i, (isOpen_vertexStar K i).mem_nhds ((mem_vertexStar_iff K).2 hi),
    (finite_iUnion (fun s : {s : K.Simplex // i ∈ s.1.1} => s.1.1.finite_toSet)).subset ?_⟩
  rintro j ⟨y, hj, hy⟩
  exact mem_iUnion.mpr ⟨⟨⟨y.1.weights.support, y.2⟩, (mem_vertexStar_iff K).1 hy⟩,
    (mem_vertexStar_iff K).1 hj⟩

private noncomputable def straight (x y : K.Realization)
    (hxy : y.1.weights.support ⊆ x.1.weights.support) (t : unitInterval) : K.Realization := by
  let w := convexCombPair (1 - (t : ℝ)) (t : ℝ) (sub_nonneg.mpr t.2.2)
    t.2.1 (sub_add_cancel 1 (t : ℝ)) x.1 y.1
  refine ⟨w, K.face x.2 ?_ (w.support_weights_nonempty)⟩
  intro i hi
  by_contra h
  have hx := Finsupp.notMem_support_iff.mp h
  have hy := Finsupp.notMem_support_iff.mp (fun h' => h (hxy h'))
  apply Finsupp.mem_support_iff.mp hi
  simp [w, hx, hy]

private theorem straight_weight {x y : K.Realization} (hxy) (t : unitInterval) (i : V) :
    (straight K x y hxy t).1.weights i =
      (1 - (t : ℝ)) * x.1.weights i + (t : ℝ) * y.1.weights i := by
  simp [straight]

private theorem continuous_straight {D : Type*} [TopologicalSpace D]
    (he : IsEmbedding (coordinates K)) {x y : D → K.Realization} {t : D → unitInterval}
    (hx : Continuous x) (hy : Continuous y) (ht : Continuous t)
    (hxy : ∀ d, (y d).1.weights.support ⊆ (x d).1.weights.support) :
    Continuous (fun d => straight K (x d) (y d) (hxy d) (t d)) := by
  rw [he.isInducing.continuous_iff]
  apply continuous_pi
  intro i
  have hcx : Continuous (fun d => (x d).1.weights i) :=
    (continuous_apply i).comp ((continuous_coordinates K).comp hx)
  have hcy : Continuous (fun d => (y d).1.weights i) :=
    (continuous_apply i).comp ((continuous_coordinates K).comp hy)
  have hct : Continuous (fun d => (t d : ℝ)) := continuous_subtype_val.comp ht
  simp only [Function.comp_apply, coordinates, straight_weight]
  exact ((continuous_const.sub hct).mul hcx).add (hct.mul hcy)

private theorem straight_zero {x y : K.Realization} (hxy) :
    straight K x y hxy 0 = x := by
  apply coordinates_injective K
  funext i
  simp [coordinates, straight_weight]

private theorem straight_one {x y : K.Realization} (hxy) :
    straight K x y hxy 1 = y := by
  apply coordinates_injective K
  funext i
  simp [coordinates, straight_weight]

private theorem isOpen_starIntersection (s : Finset V) :
    IsOpen (starIntersection K s) := by
  convert (isOpen_biInter_finset (s := s) (fun i _ => isOpen_vertexStar K i)) using 1
  ext x
  exact mem_iInter₂.symm

private theorem straight_mem_starIntersection {s : Finset V} {x y : K.Realization}
    (hx : x ∈ starIntersection K s) (hy : y ∈ starIntersection K s) (hxy) (t : unitInterval) :
    straight K x y hxy t ∈ starIntersection K s := by
  intro i hi
  change 0 < (straight K x y hxy t).1.weights i
  rw [straight_weight]
  have hxi : 0 < x.1.weights i := hx i hi
  have hyi : 0 < y.1.weights i := hy i hi
  rcases lt_or_eq_of_le t.2.2 with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hxi) (mul_nonneg t.2.1 hyi.le)
  · simpa [ht] using hyi

private theorem locallyPathConnected (he : IsEmbedding (coordinates K)) :
    LocallyPathConnectedSpace K.Realization := by
  constructor
  intro x
  rw [hasBasis_self]
  intro U hU
  have hBasis := he.isInducing.basis_nhds (x := x)
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (coordinates K x))
  obtain ⟨W, ⟨hW, hconv⟩, hWU⟩ := hBasis.mem_iff.mp hU
  let s := x.1.weights.support
  have hxs : x ∈ starIntersection K s := fun i hi => (mem_vertexStar_iff K).2 hi
  have hN := inter_mem (hBasis.mem_of_mem ⟨hW, hconv⟩)
    ((isOpen_starIntersection K s).mem_nhds hxs)
  refine ⟨coordinates K ⁻¹' W ∩ starIntersection K s, hN, ?_,
    inter_subset_left.trans hWU⟩
  refine ⟨x, mem_of_mem_nhds hN, ?_⟩
  intro y hy
  have hsub := support_subset_of_starIntersection K hy.2
  refine (show JoinedIn _ y x from ?_).symm
  refine ⟨⟨⟨straight K y x hsub, continuous_straight K he
    continuous_const continuous_const continuous_id (fun _ => hsub)⟩,
    straight_zero K hsub, straight_one K hsub⟩, ?_⟩
  intro t
  refine ⟨?_, straight_mem_starIntersection K hy.2 hxs hsub t⟩
  have hcx : coordinates K x ∈ W := mem_of_mem_nhds hW
  have hb := hconv hy.1 hcx (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  have heq : coordinates K (straight K y x hsub t) =
      (1 - (t : ℝ)) • coordinates K y + (t : ℝ) • coordinates K x := by
    funext i
    exact straight_weight K hsub t i
  change coordinates K (straight K y x hsub t) ∈ W
  rw [heq]
  exact hb

private noncomputable def faceBarycenter (s : K.Simplex) : K.Realization := by
  let : Nonempty s.1 := (K.nonempty s.1 s.2).coe_sort
  exact K.simplexChart s StdSimplex.barycenter

private theorem faceBarycenter_weight (s : K.Simplex) (i : V) :
    letI := Classical.decEq V
    (faceBarycenter K s).1.weights i = (if i ∈ s.1 then (s.1.card : ℝ)⁻¹ else 0) := by
  classical
  let : Nonempty s.1 := (K.nonempty s.1 s.2).coe_sort
  by_cases hi : i ∈ s.1
  · rw [ite_eq_left hi]
    change (Finsupp.mapDomain (Subtype.val : s.1 → V) StdSimplex.barycenter.weights) i = _
    rw [← show (⟨i, hi⟩ : s.1).1 = i from rfl,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    simp [StdSimplex.weights_barycenter_apply]
  · rw [ite_eq_right hi]
    exact Finsupp.notMem_support_iff.mp (fun h => hi
      ((P202.Topology.simplicialChart_range K s _).1 (mem_range_self _) h))

private theorem faceBarycenter_mem (s : K.Simplex) :
    faceBarycenter K s ∈ starIntersection K s.1 := by
  classical
  intro i hi
  change 0 < (faceBarycenter K s).1.weights i
  rw [faceBarycenter_weight, ite_eq_left hi]
  exact inv_pos.mpr (Nat.cast_pos.mpr (K.nonempty s.1 s.2).card_pos)

private theorem faceBarycenter_support_subset (s : K.Simplex) :
    (faceBarycenter K s).1.weights.support ⊆ s.1 :=
  (P202.Topology.simplicialChart_range K s _).1 (mem_range_self _)

private theorem contraction (he : IsEmbedding (coordinates K)) (s : K.Simplex) :
    letI := Classical.decEq V
    ∃ (b : starIntersection K s.1) (H : C(unitInterval × starIntersection K s.1,
        starIntersection K s.1)),
      (∀ i, b.1.1.weights i = (if i ∈ s.1 then (s.1.card : ℝ)⁻¹ else 0)) ∧
      ∀ t x i, (H (t, x)).1.1.weights i =
        (1 - (t : ℝ)) * x.1.1.weights i + (t : ℝ) * b.1.1.weights i := by
  classical
  let b : starIntersection K s.1 := ⟨faceBarycenter K s, faceBarycenter_mem K s⟩
  have hsub (x : starIntersection K s.1) :=
    (faceBarycenter_support_subset K s).trans (support_subset_of_starIntersection K x.2)
  let H (p : unitInterval × starIntersection K s.1) : starIntersection K s.1 :=
    ⟨straight K p.2.1 b.1 (hsub p.2) p.1,
      straight_mem_starIntersection K p.2.2 b.2 (hsub p.2) p.1⟩
  have hc : Continuous H := (continuous_straight K he
    (continuous_subtype_val.comp continuous_snd) continuous_const continuous_fst
    (fun p => hsub p.2)).subtype_mk _
  exact ⟨b, ⟨H, hc⟩, faceBarycenter_weight K s, fun t x i => straight_weight K (hsub x) t i⟩

end Realization

theorem realizationTopology : Expected.realizationTopology.{u, v} := by
  intro M ι _ _ _ U
  let K := nerve U.sets
  have : Countable ι := (countableNerve U).1
  have he := coordinates_embedding K (locallyFiniteNerve U)
  have : TopologicalSpace.MetrizableSpace K.Realization := he.metrizableSpace
  have : WeaklyLocallyCompactSpace K.Realization := weaklyLocallyCompact K (locallyFiniteNerve U)
  exact ⟨inferInstance, inferInstance, he.secondCountableTopology, locallyPathConnected K he⟩

theorem barycenterContraction : Expected.barycenterContraction.{u, v} := by
  intro M ι _ _ _ U K s hs
  exact contraction K (coordinates_embedding K (locallyFiniteNerve U)) ⟨s, hs⟩

theorem vertexStarCover : Expected.vertexStarCover.{u, v} := by
  intro M ι _ _ _ U K
  refine ⟨isOpen_vertexStar K, locallyFinite_vertexStars K (locallyFiniteNerve U),
    star_cover K, ?_⟩
  intro s hs
  have hface (h : (starIntersection K s).Nonempty) : s ∈ K.simplices := by
    obtain ⟨x, hx⟩ := h
    exact K.face x.2 (support_subset_of_starIntersection K hx) hs
  refine ⟨⟨hface, fun h => ⟨_, faceBarycenter_mem K ⟨s, h⟩⟩⟩, ?_⟩
  intro h
  obtain ⟨b, H, _, hH⟩ := contraction K (coordinates_embedding K (locallyFiniteNerve U))
    ⟨s, hface h⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨b, ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro x
    apply Subtype.ext
    apply coordinates_injective K
    funext i
    change (H (0, x)).1.1.weights i = x.1.1.weights i
    simpa using hH 0 x i
  · intro x
    apply Subtype.ext
    apply coordinates_injective K
    funext i
    change (H (1, x)).1.1.weights i = b.1.1.weights i
    simpa using hH 1 x i

end Geo0702.Spin.Nerve
