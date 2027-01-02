import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.PunctureConnectivity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

noncomputable section
namespace IndexGeometry.TOP08.Puncture
open IndexGeometry.TOP08.Geometry Set Metric P202.Cellular P202.Topology P202Specs.Topology
open scoped unitInterval
set_option maxHeartbeats 800000
variable {n : ℕ} {M : Geometry.Space}

/-- Stop a path to the frontier at its first contact with the closed set. -/
private lemma exteriorPath {X : Type} [TopologicalSpace X] {A B : Set X}
    (ha : IsPathConnected A) (hb : IsClosed B) (hi : B ⊆ A)
    (hf : IsPathConnected (frontier B)) : IsPathConnected (A \ interior B) := by
  have sub : frontier B ⊆ A \ interior B :=
    fun _ h => ⟨hi (hb.frontier_subset h), h.2⟩
  obtain ⟨z,hz⟩ := hf.nonempty
  refine ⟨z, sub hz, ?_⟩
  intro x hx
  obtain ⟨p,hp⟩ := ha.joinedIn x hx.1 z (sub hz).1
  obtain ⟨t,ht,hle⟩ := (hb.preimage p.continuous).isCompact.exists_isLeast
    (show (p ⁻¹' B).Nonempty from ⟨1, by simpa using hb.frontier_subset hz⟩)
  have h0 : (0 : I) ≤ t := bot_le
  have hs : Icc 0 t ⊆ p ⁻¹' (interior B)ᶜ := by
    by_cases he : 0 = t
    · subst t
      simp [singleton_subset_iff, hx.2]
    rw [← closure_Ico he]
    apply closure_minimal _ (isOpen_interior.isClosed_compl.preimage p.continuous)
    intro u hu h
    exact hu.2.not_ge (hle (show p u ∈ B from interior_subset h))
  have hpt : p t ∈ frontier B := ⟨subset_closure ht, hs ⟨h0,le_rfl⟩⟩
  apply ((hf.joinedIn z hz _ hpt).mono sub).trans
  apply JoinedIn.symm
  suffices JoinedIn (A \ interior B) (p 0) (p t) by simpa using this
  refine ⟨p.subpath 0 t, fun u => ?_⟩
  have hu : p.subpath 0 t u ∈ range (p.subpath 0 t) := ⟨u,rfl⟩
  rw [p.range_subpath_of_le 0 t h0] at hu
  obtain ⟨v,hv,hvu⟩ := hu
  rw [← hvu]
  exact ⟨hp v, hs hv⟩

private lemma scBase {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (hn : 3 ≤ n) (a : C(Sphere n, X)) (h : SimplyConnectedSpace (DiskAttachment.Space a)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x p => ?_⟩
  obtain ⟨e, _⟩ := attachedHigherCell n hn a x
  have hs : Subsingleton (Pi1 X x) := e.injective.subsingleton
  apply Path.Homotopic.Quotient.eq.mp
  exact congrArg pathClass (Subsingleton.elim (loopClass p) (loopClass (Path.refl x)))

open DiskAttachmentProof

/-- Recover the compact ambient subspace by attaching the coordinate disk along its sphere. -/
private lemma deleteDisk (hn : 3 ≤ n) (D : Disk n M) {A : Set M}
    (hc : IsCompact A) (hi : D.body ⊆ A) (ha : SimplyConnectedSpace A)
    (hf : SimplyConnectedSpace (frontier D.body)) :
    SimplyConnectedSpace ↥(A \ interior D.body) := by
  have closed : IsClosed D.body :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (D.chart.continuousOn.mono D.contains)).isClosed
  have target : D.body ⊆ D.chart.target :=
    image_subset_iff.mpr (D.contains.trans D.chart.mapsTo)
  have im : D.chart.IsImage (closedBall 0 1) D.body := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [inter_eq_self_of_subset_right D.contains, inter_eq_self_of_subset_right target]
    rfl
  have bi : D.chart '' ball 0 1 = interior D.body := by
    have h := im.interior.image_eq
    rw [interior_closedBall _ one_ne_zero,
      inter_eq_self_of_subset_right (ball_subset_closedBall.trans D.contains),
      inter_eq_self_of_subset_right (interior_subset.trans target)] at h
    exact h
  have si : D.chart '' sphere 0 1 = frontier D.body := by
    have h := im.frontier.image_eq
    rw [frontier_closedBall _ one_ne_zero,
      inter_eq_self_of_subset_right (sphere_subset_closedBall.trans D.contains),
      inter_eq_self_of_subset_right (closed.frontier_subset.trans target)] at h
    exact h
  let B := A \ interior D.body
  let : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp
    (exteriorPath (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) closed hi
      (isPathConnected_iff_pathConnectedSpace.mpr inferInstance))
  have bd (z : Sphere n) : D.chart z.val ∈ B := by
    have h : D.chart z.val ∈ frontier D.body := si ▸ mem_image_of_mem _ z.property
    exact ⟨hi (closed.frontier_subset h), h.2⟩
  let a : C(Sphere n, B) := ⟨fun z => ⟨_, bd z⟩,
    (D.chart.continuousOn.mono (sphere_subset_closedBall.trans D.contains)).domRestrict.subtype_mk _⟩
  let i : C(B, A) := ⟨fun x => ⟨x.val,x.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let g : C(P202.Cellular.Disk n, A) :=
    ⟨fun z => ⟨D.chart z.val, hi ⟨_, z.property, rfl⟩⟩,
      (D.chart.continuousOn.mono D.contains).domRestrict.subtype_mk _⟩
  let F := descend a i g (fun _ => rfl)
  have inj : Function.Injective (fun p => F (insertNormalForm a p)) := by
    intro p q e
    have he := congrArg Subtype.val e
    have inside (z : OpenDisk n) : D.chart z.val ∈ interior D.body := by
      rw [← bi]
      exact ⟨_, z.property, rfl⟩
    cases p with
    | inl x =>
      cases q with
      | inl y => exact congrArg Sum.inl (Subtype.ext he)
      | inr y =>
        change x.val = D.chart y.val at he
        exact (x.property.2 (he.symm ▸ inside y)).elim
    | inr x =>
      cases q with
      | inl y =>
        change D.chart x.val = y.val at he
        exact (y.property.2 (he ▸ inside x)).elim
      | inr y =>
        exact congrArg Sum.inr (Subtype.ext (D.chart.injOn
          (D.contains (ball_subset_closedBall x.property))
          (D.contains (ball_subset_closedBall y.property)) he))
  have bij : Function.Bijective F := by
    constructor
    · intro p q h
      apply (normalFormEquiv a).injective
      apply inj
      change F (insertNormalForm a (normalForm a p)) = F (insertNormalForm a (normalForm a q))
      rwa [insertNormalForm_normalForm, insertNormalForm_normalForm]
    · intro y
      by_cases hy : y.val ∈ interior D.body
      · rw [← bi] at hy
        obtain ⟨z,hz,he⟩ := hy
        exact ⟨insertNormalForm a (.inr ⟨z,hz⟩), Subtype.ext he⟩
      exact ⟨DiskAttachment.inclusion a ⟨y.val,y.property,hy⟩, rfl⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp (hc.diff isOpen_interior)
  let : CompactSpace (P202.Cellular.Disk n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (DiskAttachment.Space a) :=
    @Quotient.compactSpace _ _ (DiskAttachment.setoid a) inferInstance
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F bij) F.continuous
  exact scBase hn a (e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr ha)

theorem connectivity : connectivityStatement := by
  intro n hn M hM hsc D E hd hD hE
  let : CompactSpace M := hM.2.1.1
  have hU : SimplyConnectedSpace (univ : Set M) :=
    (Homeomorph.Set.univ M).toHomotopyEquiv.simplyConnectedSpace_iff.mpr hsc
  have hA := deleteDisk hn D isCompact_univ (subset_univ _) hU hD
  have hi : E.body ⊆ univ \ interior D.body :=
    fun _ hy => ⟨mem_univ _, fun h => disjoint_left.mp hd (interior_subset h) hy⟩
  have eq : complement D E = (univ \ interior D.body) \ interior E.body := by
    ext x
    simp [complement]
  rw [eq]
  exact deleteDisk hn E (isCompact_univ.diff isOpen_interior) hi hA hE

end IndexGeometry.TOP08.Puncture
