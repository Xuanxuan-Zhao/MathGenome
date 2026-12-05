import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CWCoveringHypotheses
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubcomplexNeighborhoods
import Mathlib.Analysis.Convex.Contractible

open Set P202.Cellular P202.Topology P202Specs.Topology
open scoped unitInterval

universe u

namespace Top03.CWCoveringHypotheses

noncomputable section

variable {X : Type u} [TopologicalSpace X] [CWStructure X]

/-- The weak topology presents the space as a quotient of locally
path-connected characteristic disks. -/
private theorem locallyPathConnected : LocallyPathConnectedSpace X := by
  let (n : ℕ) : LocallyPathConnectedSpace (Disk n) := by
    apply LocallyPathConnectedSpace.of_bases
      (fun z => Topology.IsInducing.subtypeVal.basis_nhds (Metric.nhds_basis_ball (x := z.val)))
    intro z r hr
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
    change IsPathConnected (Subtype.val '' (Subtype.val ⁻¹' Metric.ball z.val r))
    rw [Subtype.image_preimage_val]
    exact ((convex_closedBall _ _).inter (convex_ball _ _)).isPathConnected
      ⟨z.val, z.property, Metric.mem_ball_self hr⟩
  exact (characteristicProjectionQuotient (X := X)).locallyPathConnectedSpace

/-- A skeleton selects precisely the cells below its dimension cutoff. -/
private def skeletonSubcomplex (k : ℕ) : Subcomplex X where
  cells n := { c | n < k }
  contains_closures n c hc := by
    rw [closureOpenCell n c]
    rintro y ⟨z, rfl⟩
    have hy := skeletonLT_mono (Nat.succ_le_of_lt hc)
      (characteristic_mem_skeletonLT n c z)
    obtain ⟨m, hm, d, hd⟩ := by simpa only [skeletonLT, mem_iUnion] using hy
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨⟨d, hm⟩, hd⟩⟩

private theorem skeletonSubcomplex_carrier (k : ℕ) :
    (skeletonSubcomplex (X := X) k).carrier = skeletonLT X k := by
  ext y
  simp [skeletonSubcomplex, Subcomplex.carrier, skeletonLT, exists_and_left]

private theorem openCell_isOpen_in_skeleton (n : ℕ) (c : Cell X n) :
    IsOpen ((Subtype.val : skeletonLT X (n + 1) → X) ⁻¹' openCell X n c) := by
  classical
  rw [← (CWStructure.attachment_quotient (X := X) n).isOpen_preimage, isOpen_sum_iff]
  constructor
  · have h : Sum.inl ⁻¹' (attachmentProjection X CWStructure.boundary_lands n ⁻¹'
        (Subtype.val ⁻¹' openCell X n c)) = ∅ := by
      ext z
      exact ⟨fun hz => openCell_not_mem_skeletonLT hz z.property, False.elim⟩
    rw [h]
    exact isOpen_empty
  · rw [isOpen_sigma_iff]
    intro d
    by_cases h : c = d
    · subst d
      convert Metric.isOpen_ball.preimage
        (continuous_subtype_val : Continuous (Subtype.val : Disk n → _)) using 1
      ext z
      constructor
      · rintro ⟨q, hq⟩
        have hz := (characteristic_interior_fiber q z hq).2
        exact (congrArg Subtype.val hz) ▸ q.property
      · intro hz
        exact ⟨⟨z.val, hz⟩, rfl⟩
    · convert isOpen_empty using 1
      ext z
      exact ⟨fun ⟨q, hq⟩ => h (characteristic_interior_fiber q z hq).1, False.elim⟩

private theorem semilocallySimplyConnected : SemilocallySimplyConnected X := by
  intro x
  obtain ⟨n, c, hx⟩ : ∃ (n : ℕ) (c : Cell X n), x ∈ openCell X n c := by
    have h : x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := by
      rw [CWStructure.cover]
      exact mem_univ _
    simpa only [mem_iUnion] using h
  let A := skeletonSubcomplex (X := X) (n + 1)
  have hA : A.carrier = skeletonLT X (n + 1) := skeletonSubcomplex_carrier _
  have hxA : x ∈ A.carrier := by
    rw [hA]
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Nat.lt_succ_self n, mem_iUnion.mpr ⟨c, hx⟩⟩⟩
  obtain ⟨N, hN, hAN, H, h₀, h₁, hfix⟩ := subcomplexNeighborhood A
  let r : N → A := fun z => ⟨(H (z, 1)).val, h₁ z⟩
  have hr : Continuous r :=
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  have hcell : IsOpen ((Subtype.val : A.carrier → X) ⁻¹' openCell X n c) := by
    rw [hA]
    exact openCell_isOpen_in_skeleton n c
  let V := r ⁻¹' (Subtype.val ⁻¹' openCell X n c)
  let xN : N := ⟨x, hAN hxA⟩
  have hrx : (r xN).val = x := congrArg Subtype.val (hfix xN 1 hxA)
  refine ⟨Subtype.val '' V, hN.isOpenMap_subtype_val _ (hcell.preimage hr),
    ⟨xN, ?_, rfl⟩, ?_⟩
  · change (r xN).val ∈ openCell X n c
    rwa [hrx]
  · intro a ha
    have haN (t : I) : a t ∈ N := by
      obtain ⟨z, _, hz⟩ := ha t
      exact hz ▸ z.property
    let lift (t : I) : N := ⟨a t, haN t⟩
    have hlift : Continuous lift := a.continuous.subtype_mk _
    have hliftEnds (t : I) (ht : t ∈ ({0, 1} : Set I)) : lift t = xN := by
      rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl
      · exact Subtype.ext a.source
      · exact Subtype.ext a.target
    have hend (t : I) : (r (lift t)).val ∈ openCell X n c := by
      obtain ⟨z, hz, hza⟩ := ha t
      have he : z = lift t := Subtype.ext hza
      exact he ▸ hz
    let xCell : openCell X n c := ⟨x, hx⟩
    let b : Path xCell xCell :=
      { toFun := fun t => ⟨(r (lift t)).val, hend t⟩
        continuous_toFun := (continuous_subtype_val.comp (hr.comp hlift)).subtype_mk _
        source' := Subtype.ext ((congrArg (fun z => (r z).val)
          (hliftEnds 0 (Or.inl rfl))).trans hrx)
        target' := Subtype.ext ((congrArg (fun z => (r z).val)
          (hliftEnds 1 (Or.inr rfl))).trans hrx) }
    let incl : C(openCell X n c, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hab : a.Homotopic (b.map incl.continuous) := by
      refine ⟨{
        toFun := fun p => (H (lift p.2, p.1)).val
        continuous_toFun := continuous_subtype_val.comp
          (H.continuous.comp ((hlift.comp continuous_snd).prodMk continuous_fst))
        map_zero_left := fun t => congrArg Subtype.val (h₀ (lift t))
        map_one_left := fun _ => rfl
        prop' := ?_ }⟩
      intro s t ht
      change (H (lift t, s)).val = a t
      exact congrArg Subtype.val
        (show H (lift t, s) = lift t by rw [hliftEnds t ht]; exact hfix xN s hxA)
    let : ContractibleSpace (OpenDisk n) :=
      (convex_ball _ _).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let : ContractibleSpace (openCell X n c) :=
      (cellHomeomorph n c).symm.contractibleSpace
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic b (Path.refl xCell)
    have hb : (b.map incl.continuous).Homotopic (Path.refl x) :=
      ⟨(F.map incl).cast rfl (by ext t; rfl)⟩
    have h := hab.trans hb
    exact congrArg ofClass (Path.Homotopic.Quotient.eq.mpr h)

theorem localCoveringConditions : Top03Specs.CWCoveringHypotheses.localCoveringConditions.{u} :=
  fun _ _ _ => ⟨locallyPathConnected, semilocallySimplyConnected⟩

theorem coveringNeighborhoodBasis : Top03Specs.CWCoveringHypotheses.coveringNeighborhoodBasis.{u} := by
  intro X _ _ x W hW hx
  let : LocallyPathConnectedSpace X := locallyPathConnected
  obtain ⟨V, hV, hxV, hloops⟩ := semilocallySimplyConnected x
  let U := pathComponentIn (W ∩ V) x
  have hxWV : x ∈ W ∩ V := ⟨hx, hxV⟩
  refine ⟨U, (hW.inter hV).pathComponentIn x, mem_pathComponentIn_self hxWV,
    pathComponentIn_subset.trans inter_subset_left, isPathConnected_pathComponentIn hxWV, ?_⟩
  exact fun a ha => hloops a (fun t => (pathComponentIn_subset (ha t)).2)

theorem joinedOfPreconnected : Top03Specs.CWCoveringHypotheses.joinedOfPreconnected.{u} := by
  intro X _ _ _ x y
  let : LocallyPathConnectedSpace X := locallyPathConnected
  rw [← mem_pathComponent_iff, pathComponent_eq_connectedComponent,
    PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ y

end

end Top03.CWCoveringHypotheses
