import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialAxisInclusion
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialDiagonalSubdivision
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Combinatorics.SimpleGraph.Star
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.EdgePresentation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopicAttachments

noncomputable section

open Set Topology
open scoped unitInterval

universe u v w

namespace KTheoryFoundations.Topology

open P202.Cellular P202Specs.Topology
open P202.Topology (induced_comp inducedFormula pointedHomeomorphEquiv)
open EdgePresentationSpec

namespace DiskFamily

open P202.Attachments

variable {X : Type u} [TopologicalSpace X] {J : Type v}
  (n : J → ℕ) (a : ∀ j, C(Sphere (n j), X))

abbrev cellMap (j : J) : C(Disk (n j), Attached n a) :=
  cell (fun j ↦ diskBoundary (n j)) a j

private theorem diskNormLe {k : ℕ} (z : Disk k) : ‖z.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using z.property

private theorem onBoundary {k : ℕ} (z : Disk k) (hz : ¬ ‖z.val‖ < 1) :
    z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact le_antisymm (diskNormLe z) (le_of_not_gt hz)

private theorem normLt {k : ℕ} (z : OpenDisk k) : ‖z.val‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using z.property

abbrev NormalPoint := X ⊕ (Σ j, OpenDisk (n j))

private def normalizeDisk (j : J) (z : Disk (n j)) : NormalPoint (X := X) n :=
  if h : ‖z.val‖ < 1 then
    .inr ⟨j, ⟨z.val, by simpa only [Metric.mem_ball, dist_zero_right] using h⟩⟩
  else .inl (a j ⟨z.val, onBoundary z h⟩)

private theorem normalizeDisk_boundary (j : J) (s : Sphere (n j)) :
    normalizeDisk n a j (diskBoundary (n j) s) = .inl (a j s) := by
  have hs : ‖s.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using s.property
  have h : ¬ ‖(diskBoundary (n j) s).val‖ < 1 := by change ¬ ‖s.val‖ < 1; simp [hs]
  simp only [normalizeDisk, dite_eq_right h]
  rfl

private def normalPoint : Attached n a → NormalPoint (X := X) n :=
  Quot.lift (Sum.elim Sum.inl (fun p ↦ normalizeDisk n a p.1 p.2)) (by
    intro x y h
    cases h with
    | boundary j s =>
      exact (normalizeDisk_boundary n a j s).symm)

private def insertPoint : NormalPoint (X := X) n → Attached n a :=
  Sum.elim (inclusion n a) (fun p ↦ cellMap n a p.1 (interiorInclusion _ p.2))

private theorem normalPoint_insertPoint (p : NormalPoint (X := X) n) :
    normalPoint n a (insertPoint n a p) = p := by
  rcases p with x | ⟨j,z⟩
  · rfl
  change normalizeDisk n a j (interiorInclusion (n j) z) = Sum.inr ⟨j, z⟩
  have h : ‖(interiorInclusion (n j) z).val‖ < 1 := normLt z
  simp only [normalizeDisk, dite_eq_left h]
  rfl

private theorem insertPoint_normalPoint (p : Attached n a) :
    insertPoint n a (normalPoint n a p) = p := by
  refine Quot.inductionOn p ?_
  rintro (x | ⟨j,z⟩)
  · rfl
  change insertPoint n a (normalizeDisk n a j z) = cellMap n a j z
  by_cases h : ‖z.val‖ < 1
  · rw [normalizeDisk, dite_eq_left h]
    rfl
  · rw [normalizeDisk, dite_eq_right h]
    exact (cell_boundary (fun j ↦ diskBoundary (n j)) a j ⟨z.val, onBoundary z h⟩).symm

private def pointEquiv : Attached n a ≃ NormalPoint (X := X) n where
  toFun := normalPoint n a
  invFun := insertPoint n a
  left_inv := insertPoint_normalPoint n a
  right_inv := normalPoint_insertPoint n a

/-- The topology of the family adjunction is final for the old space and all disk charts. -/
theorem isClosed_iff (Y : Set (Attached n a)) :
    IsClosed Y ↔ IsClosed (inclusion n a ⁻¹' Y) ∧
      ∀ j, IsClosed (cellMap n a j ⁻¹' Y) := by
  constructor
  · exact fun h ↦ ⟨h.preimage (inclusion n a).continuous, fun j ↦
      h.preimage (cellMap n a j).continuous⟩
  · rintro ⟨hbase, hcell⟩
    exact isQuotientMap_quot_mk.isClosed_preimage.mp
      (isClosed_sum_iff.mpr ⟨hbase, isClosed_sigma_iff.mpr hcell⟩)

/-- Adjunction with the family restricted to an arbitrary subset. -/
abbrev Partial (S : Set J) := Attached (fun j : S ↦ n j.val) (fun j : S ↦ a j.val)

def partialInclusion (S : Set J) : C(Partial n a S, Attached n a) :=
  descend (fun j : S ↦ diskBoundary (n j.val)) (fun j : S ↦ a j.val)
    (inclusion n a) (fun j ↦ cellMap n a j.val)
    (fun j z ↦ (cell_boundary (fun j ↦ diskBoundary (n j)) a j.val z).symm)

@[simp] theorem partialInclusion_base (S : Set J) (x : X) :
    partialInclusion n a S (inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val) x) =
      inclusion n a x := rfl

@[simp] theorem partialInclusion_cell (S : Set J) (j : S) (z : Disk (n j.val)) :
    partialInclusion n a S (cellMap (fun j : S ↦ n j.val) (fun j ↦ a j.val) j z) =
      cellMap n a j.val z := rfl

private theorem partialInclusion_normal (S : Set J) (p : Partial n a S) :
    normalPoint n a (partialInclusion n a S p) =
      (normalPoint (fun j : S ↦ n j.val) (fun j ↦ a j.val) p).map id
        (fun q ↦ ⟨q.1.val, q.2⟩) := by
  refine Quot.inductionOn p ?_
  rintro (x | ⟨j,z⟩)
  · rfl
  change normalizeDisk n a j.val z =
    (normalizeDisk (fun j : S ↦ n j.val) (fun j ↦ a j.val) j z).map id _
  by_cases h : ‖z.val‖ < 1 <;> simp [normalizeDisk, h]

theorem partialInclusion_injective (S : Set J) : Function.Injective (partialInclusion n a S) := by
  intro p q hpq
  apply (pointEquiv (fun j : S ↦ n j.val) (fun j ↦ a j.val)).injective
  change normalPoint _ _ p = normalPoint _ _ q
  have h := congrArg (normalPoint n a) hpq
  rw [partialInclusion_normal, partialInclusion_normal] at h
  exact (Sum.map_injective.mpr ⟨Function.injective_id, fun ⟨j,z⟩ ⟨k,w⟩ e ↦ by
    have hjk : j = k := Subtype.ext (congrArg Sigma.fst e)
    subst k
    cases e
    rfl⟩) h

private theorem cellMap_away_preimage (S : Set J) (U : Set (Partial n a S))
    (j : J) (hj : j ∉ S) :
    cellMap n a j ⁻¹' (partialInclusion n a S '' U) =
      diskBoundary (n j) ''
        (a j ⁻¹' (inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val) ⁻¹' U)) := by
  ext z
  constructor
  · rintro ⟨p, hp, he⟩
    by_cases hz : ‖z.val‖ < 1
    · have h := congrArg (normalPoint n a) he
      rw [partialInclusion_normal] at h
      change _ = normalizeDisk n a j z at h
      rw [normalizeDisk, dite_eq_left hz] at h
      cases hf : normalPoint (fun j : S ↦ n j.val) (fun j ↦ a j.val) p with
      | inl x => simp [hf] at h
      | inr q =>
        rw [hf] at h
        have hq : q.1.val = j := congrArg Sigma.fst (Sum.inr.inj h)
        exact False.elim (hj (hq ▸ q.1.property))
    · let w : Sphere (n j) := ⟨z.val, onBoundary z hz⟩
      refine ⟨w, ?_, rfl⟩
      change inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val) (a j w) ∈ U
      have eq : partialInclusion n a S p =
          partialInclusion n a S (inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val) (a j w)) :=
        he.trans (cell_boundary (fun j ↦ diskBoundary (n j)) a j w)
      rwa [← partialInclusion_injective n a S eq]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, (cell_boundary (fun j ↦ diskBoundary (n j)) a j w).symm⟩

/-- A partial adjunction has the subspace topology in the full adjunction. -/
theorem partialInclusion_isClosedEmbedding (S : Set J) :
    IsClosedEmbedding (partialInclusion n a S) := by
  refine .of_continuous_injective_isClosedMap (partialInclusion n a S).continuous
    (partialInclusion_injective n a S) ?_
  intro U hU
  apply (isClosed_iff n a _).mpr
  refine ⟨?_, fun j ↦ ?_⟩
  · change IsClosed ((partialInclusion n a S ∘
      inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val)) ⁻¹' (partialInclusion n a S '' U))
    rw [preimage_comp, preimage_image_eq U (partialInclusion_injective n a S)]
    exact hU.preimage (inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val)).continuous
  · by_cases hj : j ∈ S
    · change IsClosed ((partialInclusion n a S ∘
        cellMap (fun j : S ↦ n j.val) (fun j ↦ a j.val) ⟨j,hj⟩) ⁻¹'
          (partialInclusion n a S '' U))
      rw [preimage_comp, preimage_image_eq U (partialInclusion_injective n a S)]
      exact hU.preimage (cellMap (fun j : S ↦ n j.val) (fun j ↦ a j.val) ⟨j,hj⟩).continuous
    · rw [cellMap_away_preimage n a S U j hj]
      let : CompactSpace (Sphere (n j)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      exact (diskBoundary (n j)).continuous.isClosedMap _
        ((hU.preimage (inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val)).continuous).preimage
          (a j).continuous)

private theorem isClosed_of_sparseInterior (U : Set (Attached n a))
    (hb : inclusion n a ⁻¹' U = ∅)
    (hd : ∀ j, (cellMap n a j ⁻¹' U).Subsingleton) : IsClosed U := by
  apply (isClosed_iff n a U).mpr
  exact ⟨by rw [hb]; exact isClosed_empty, fun j ↦ (hd j).finite.isClosed⟩

/-- Compact subsets of a disk adjunction meet only finitely many new open cells.
This does not require any closure-finiteness condition on the old space. -/
theorem compact_finite_disk_support (K : Set (Attached n a)) (hK : IsCompact K) :
    ∃ S : Set J, S.Finite ∧ K ⊆ Set.range (partialInclusion n a S) := by
  classical
  let S : Set J := {j | ∃ z : OpenDisk (n j), insertPoint n a (.inr ⟨j,z⟩) ∈ K}
  let y (j : S) : Attached n a := insertPoint n a (.inr ⟨j.val, j.property.choose⟩)
  have hyK (j : S) : y j ∈ K := j.property.choose_spec
  have hy (j : S) : normalPoint n a (y j) = .inr ⟨j.val, j.property.choose⟩ :=
    normalPoint_insertPoint n a _
  have hyinj : Function.Injective y := by
    intro j k h
    apply Subtype.ext
    have eq := congrArg (normalPoint n a) h
    rw [hy, hy] at eq
    exact congrArg Sigma.fst (Sum.inr.inj eq)
  have hclosed (U : Set (Attached n a)) (hU : U ⊆ Set.range y) : IsClosed U := by
    apply isClosed_of_sparseInterior n a U
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨j, eq⟩ := hU hx
      have h := congrArg (normalPoint n a) eq
      rw [hy] at h
      cases h
    · intro j z hz w hw
      obtain ⟨k, eq⟩ := hU hz
      obtain ⟨l, eq'⟩ := hU hw
      have identify (s : S) (t : Disk (n j)) (h : y s = cellMap n a j t) :
          s.val = j ∧ ‖t.val‖ < 1 := by
        have he := congrArg (normalPoint n a) h
        rw [hy] at he
        change _ = normalizeDisk n a j t at he
        by_cases ht : ‖t.val‖ < 1
        · rw [normalizeDisk, dite_eq_left ht] at he
          exact ⟨congrArg Sigma.fst (Sum.inr.inj he), ht⟩
        · rw [normalizeDisk, dite_eq_right ht] at he
          cases he
      obtain ⟨hk,hz'⟩ := identify k z eq
      obtain ⟨hl,hw'⟩ := identify l w eq'
      have e : k = l := Subtype.ext (hk.trans hl.symm)
      subst l
      have he := congrArg (normalPoint n a) (eq.symm.trans eq')
      change normalizeDisk n a j z = normalizeDisk n a j w at he
      rw [normalizeDisk, dite_eq_left hz', normalizeDisk, dite_eq_left hw'] at he
      have hz : (⟨z.val, by simpa only [Metric.mem_ball, dist_zero_right] using hz'⟩ :
          OpenDisk (n j)) =
          ⟨w.val, by simpa only [Metric.mem_ball, dist_zero_right] using hw'⟩ :=
        (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2 |> eq_of_heq
      exact Subtype.ext (congrArg (fun t : OpenDisk (n j) ↦ t.val) hz)
  have hc : IsCompact (Set.range y) :=
    hK.of_isClosed_subset (hclosed _ Subset.rfl) (by rintro _ ⟨j,rfl⟩; exact hyK j)
  have hd : IsDiscrete (Set.range y) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    exact fun U hU ↦ ⟨U, hclosed U hU, inter_eq_left.mpr hU⟩
  refine ⟨S, Set.finite_coe_iff.mp ((Set.finite_range_iff hyinj).mp (hc.finite hd)), ?_⟩
  intro p hp
  rcases he : normalPoint n a p with x | ⟨j,z⟩
  · refine ⟨inclusion (fun j : S ↦ n j.val) (fun j ↦ a j.val) x, ?_⟩
    exact (congrArg (insertPoint n a) he).symm.trans (insertPoint_normalPoint n a p)
  · have eq : insertPoint n a (.inr ⟨j,z⟩) = p :=
      (congrArg (insertPoint n a) he).symm.trans (insertPoint_normalPoint n a p)
    exact ⟨cellMap (fun j : S ↦ n j.val) (fun j ↦ a j.val)
      ⟨j, ⟨z, eq ▸ hp⟩⟩ (interiorInclusion (n j) z), eq⟩

abbrev partialBase (S : Set J) : C(X, Partial n a S) :=
  inclusion (fun j : S ↦ n j.val) (fun j : S ↦ a j.val)

abbrev partialCell (S : Set J) (j : S) : C(Disk (n j.val), Partial n a S) :=
  cellMap (fun j : S ↦ n j.val) (fun j : S ↦ a j.val) j

private theorem partialCell_boundary (S : Set J) (j : S) (z : Sphere (n j.val)) :
    partialCell n a S j (diskBoundary _ z) = partialBase n a S (a j.val z) :=
  cell_boundary (fun j : S ↦ diskBoundary (n j.val)) (fun j : S ↦ a j.val) j z

private def enlarge {S T : Set J} (h : S ⊆ T) : C(Partial n a S, Partial n a T) :=
  descend (fun j : S ↦ diskBoundary (n j.val)) (fun j : S ↦ a j.val)
    (partialBase n a T) (fun j ↦ partialCell n a T ⟨j.val,h j.property⟩)
    (fun j z ↦ (partialCell_boundary n a T ⟨j.val,h j.property⟩ z).symm)

private theorem enlarge_base {S T : Set J} (h : S ⊆ T) (x : X) :
    enlarge n a h (partialBase n a S x) = partialBase n a T x := rfl

private theorem enlarge_cell {S T : Set J} (h : S ⊆ T) (j : S) (z : Disk (n j.val)) :
    enlarge n a h (partialCell n a S j z) =
      partialCell n a T ⟨j.val,h j.property⟩ z := rfl

private def attachAt (S : Set J) (j : J) : C(Sphere (n j), Partial n a S) :=
  (partialBase n a S).comp (a j)

private def addDisk (S : Set J) (j : J) :
    C(DiskAttachment.Space (attachAt n a S j), Partial n a (insert j S)) :=
  P202.Topology.DiskAttachmentProof.descend (attachAt n a S j)
    (enlarge n a (subset_insert j S)) (partialCell n a (insert j S) ⟨j, mem_insert j S⟩)
    (fun z ↦ (partialCell_boundary n a _ ⟨j,mem_insert j S⟩ z).symm)

private def removeDisk (S : Set J) (j : J) :
    C(Partial n a (insert j S), DiskAttachment.Space (attachAt n a S j)) := by
  classical
  let A := attachAt n a S j
  let f := (DiskAttachment.inclusion A).comp (partialBase n a S)
  let g : ∀ k : (insert j S : Set J), C(Disk (n k.val), DiskAttachment.Space A) :=
    fun k ↦ if h : k.val = j then h.symm ▸ DiskAttachment.characteristic A
      else (DiskAttachment.inclusion A).comp
        (partialCell n a S ⟨k.val, (mem_insert_iff.mp k.property).resolve_left h⟩)
  refine descend (fun k : (insert j S : Set J) ↦ diskBoundary (n k.val)) (fun k ↦ a k.val)
    f g ?_
  rintro ⟨k,hk⟩ z
  by_cases h : k = j
  · subst k
    change f (a j z) = g ⟨j,hk⟩ (diskBoundary (n j) z)
    rw [show g ⟨j,hk⟩ = DiskAttachment.characteristic A by simp [g]]
    exact P202.Topology.DiskAttachmentProof.glue A z
  · change f (a k z) = g ⟨k,hk⟩ (diskBoundary (n k) z)
    simp [g, h, f]

private theorem removeDisk_base (S : Set J) (j : J) (x : X) :
    removeDisk n a S j (partialBase n a _ x) =
      DiskAttachment.inclusion (attachAt n a S j) (partialBase n a S x) := rfl

private theorem removeDisk_new (S : Set J) (j : J) (z : Disk (n j)) :
    removeDisk n a S j (partialCell n a _ ⟨j,mem_insert j S⟩ z) =
      DiskAttachment.characteristic (attachAt n a S j) z := by
  unfold removeDisk
  rw [show partialCell n a _ ⟨j, mem_insert j S⟩ =
    cell (fun k : (insert j S : Set J) ↦ diskBoundary (n k.val)) (fun k ↦ a k.val)
      ⟨j,mem_insert j S⟩ from rfl]
  simp [descend_cell]

private theorem removeDisk_old (S : Set J) (j : J) (hj : j ∉ S) (k : S)
    (z : Disk (n k.val)) :
    removeDisk n a S j (partialCell n a _ ⟨k.val,subset_insert j S k.property⟩ z) =
      DiskAttachment.inclusion (attachAt n a S j) (partialCell n a S k z) := by
  have h : k.val ≠ j := fun e ↦ hj (e ▸ k.property)
  unfold removeDisk
  change descend _ _ _ _ _ (cell (fun i : (insert j S : Set J) ↦ diskBoundary (n i.val))
    (fun i ↦ a i.val) ⟨k.val,subset_insert j S k.property⟩ z) = _
  rw [descend_cell]
  simp [h]

private theorem removeDisk_enlarge (S : Set J) (j : J) (hj : j ∉ S)
    (y : Partial n a S) :
    removeDisk n a S j (enlarge n a (subset_insert j S) y) =
      DiskAttachment.inclusion (attachAt n a S j) y := by
  refine Quot.inductionOn y ?_
  rintro (x | ⟨k,z⟩)
  · exact removeDisk_base n a S j x
  · exact removeDisk_old n a S j hj k z

/-- Adding one disk to a partial family agrees with the single-disk adjunction
via maps that preserve the old space and every characteristic map. -/
def addDiskHomeomorph (S : Set J) (j : J) (hj : j ∉ S) :
    DiskAttachment.Space (attachAt n a S j) ≃ₜ Partial n a (insert j S) where
  toFun := addDisk n a S j
  invFun := removeDisk n a S j
  continuous_toFun := (addDisk n a S j).continuous
  continuous_invFun := (removeDisk n a S j).continuous
  left_inv := by
    intro y
    refine Quotient.inductionOn y ?_
    rintro (x | z)
    · change removeDisk n a S j (enlarge n a (subset_insert j S) x) = _
      exact removeDisk_enlarge n a S j hj x
    · exact removeDisk_new n a S j z
  right_inv := by
    intro y
    refine Quot.inductionOn y ?_
    rintro (x | ⟨⟨k,hk⟩,z⟩)
    · change addDisk n a S j (removeDisk n a S j (partialBase n a _ x)) = _
      rw [removeDisk_base]
      rfl
    · rcases mem_insert_iff.mp hk with h | h
      · subst k
        change addDisk n a S j (removeDisk n a S j (partialCell n a _ ⟨j,hk⟩ z)) = _
        rw [removeDisk_new]
        rfl
      · change addDisk n a S j (removeDisk n a S j (partialCell n a _ ⟨k,hk⟩ z)) = _
        rw [removeDisk_old n a S j hj ⟨k,h⟩ z]
        rfl

@[simp] theorem addDiskHomeomorph_inclusion (S : Set J) (j : J) (hj : j ∉ S)
    (y : Partial n a S) :
    addDiskHomeomorph n a S j hj (DiskAttachment.inclusion (attachAt n a S j) y) =
      enlarge n a (subset_insert j S) y := rfl

private def emptyHomeomorph : X ≃ₜ Partial n a (∅ : Set J) where
  toFun := partialBase n a ∅
  invFun := descend (fun j : (∅ : Set J) ↦ diskBoundary (n j.val)) (fun j ↦ a j.val)
    (ContinuousMap.id _) (fun j ↦ (notMem_empty j.val j.property).elim)
    (fun j ↦ (notMem_empty j.val j.property).elim)
  left_inv _ := rfl
  right_inv y := by
    refine Quot.inductionOn y ?_
    rintro (x | ⟨j,z⟩)
    · rfl
    · exact (notMem_empty j.val j.property).elim
  continuous_toFun := (partialBase n a ∅).continuous
  continuous_invFun := ContinuousMap.continuous _

private theorem attached_pathConnected [PathConnectedSpace X]
    (z : ∀ j, Sphere (n j)) : PathConnectedSpace (Attached n a) := by
  let x : X := Classical.choice inferInstance
  apply pathConnectedSpace_iff_eq.mpr
  refine ⟨inclusion n a x, eq_univ_of_forall ?_⟩
  intro p
  refine Quot.inductionOn p ?_
  rintro (y | ⟨j,t⟩)
  · exact (PathConnectedSpace.joined x y).map (inclusion n a).continuous
  · change Joined (inclusion n a x) (cellMap n a j t)
    have hd : PathConnectedSpace (Disk (n j)) :=
      isPathConnected_iff_pathConnectedSpace.mp
        (Metric.isPathConnected_closedBall (by norm_num))
    let s := diskBoundary (n j) (z j)
    have h := (PathConnectedSpace.joined s t).map (cellMap n a j).continuous
    have e : cellMap n a j s = inclusion n a (a j (z j)) :=
      cell_boundary (fun j ↦ diskBoundary (n j)) a j (z j)
    rw [e] at h
    exact ((PathConnectedSpace.joined x (a j (z j))).map (inclusion n a).continuous).trans h

variable {n a}
private abbrev pointed {Y : Type w} [TopologicalSpace Y] (f : C(X,Y)) (x : X) :
    PointedMap X Y x (f x) := ⟨f,rfl⟩

private theorem inducedAttachingMap {Y : Type w} [TopologicalSpace Y] (f : C(X,Y))
    {k : ℕ} (b : C(Sphere k, X)) (z : Sphere k) {x : X} (d : Path x (b z))
    (g : Pi1 (Sphere k) z) :
    (pointed f x).induced (DiskAttachment.attachingHom b z d g) =
      DiskAttachment.attachingHom (f.comp b) z (d.map f.continuous) g := by
  change (pointed f x).induced (changeBasepoint d ((pointed b z).induced g)) =
    changeBasepoint (d.map f.continuous) ((pointed (f.comp b) z).induced g)
  rw [P202.Topology.inducedChangeBasepoint]
  congr 1
  exact (DFunLike.congr_fun (induced_comp (pointed b z) (pointed f (b z))) g).symm

variable (n a)
private theorem finiteFamilyFundamentalGroup [PathConnectedSpace X] (hn : ∀ j, 2 ≤ n j)
    (x : X) (z : ∀ j, Sphere (n j)) (d : ∀ j, Path x (a j (z j))) (S : Set J)
    (hS : S.Finite) :
    Function.Surjective (pointed (partialBase n a S) x).induced ∧
      (pointed (partialBase n a S) x).induced.ker =
        Subgroup.normalClosure (⋃ j : S, Set.range (DiskAttachment.attachingHom (a j.val)
          (z j.val) (d j.val))) := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    let E := pointedHomeomorphEquiv (emptyHomeomorph n a) x (partialBase n a ∅ x) rfl
    change Function.Surjective E ∧ E.toMonoidHom.ker = _
    exact ⟨E.surjective, by simp [MonoidHom.ker_eq_bot_iff, E.injective]⟩
  | @insert j S hj hS ih =>
    let F := partialBase n a S
    let G := enlarge n a (subset_insert j S)
    let A := attachAt n a S j
    let d' : Path (F x) (A (z j)) := (d j).map F.continuous
    let : PathConnectedSpace (Partial n a S) :=
      attached_pathConnected _ _ (fun k : S ↦ z k.val)
    obtain ⟨e,he⟩ := P202.Topology.attachedDiskQuotient (n j) (hn j) A (z j) (F x) d'
    let H := addDiskHomeomorph n a S j hj
    let E := pointedHomeomorphEquiv H (DiskAttachment.inclusion A (F x)) (G (F x)) rfl
    have hG := P202.Topology.surjectiveAndKernelOfQuotientEquiv
      (Set.range (DiskAttachment.attachingHom A (z j) d'))
      (pointed G (F x)).induced (e.trans E) (by
        intro g
        rw [MulEquiv.trans_apply, he]
        change (pointed ⟨H,H.continuous⟩ (DiskAttachment.inclusion A (F x))).induced
          ((DiskAttachment.pointedInclusion A (F x)).induced g) = _
        rw [← MonoidHom.comp_apply, ← induced_comp]
        rfl)
    have hc : (pointed (partialBase n a (insert j S)) x).induced =
        (pointed G (F x)).induced.comp (pointed F x).induced := by
      rw [← induced_comp]
      rfl
    rw [hc]
    refine ⟨hG.1.comp ih.1, ?_⟩
    calc
      _ = Subgroup.normalClosure
          ((⋃ k : S, Set.range (DiskAttachment.attachingHom (a k.val) (z k.val) (d k.val))) ∪
            Set.range (DiskAttachment.attachingHom (a j) (z j) (d j))) :=
        P202.Topology.kernelNormalClosure_comp_of_lifts _ _ ih.1 _
          (DiskAttachment.attachingHom (a j) (z j) (d j))
          (DiskAttachment.attachingHom A (z j) d') ih.2 hG.2
          (inducedAttachingMap F (a j) (z j) (d j))
      _ = _ := by
        congr 1
        ext b
        simp only [mem_union, mem_iUnion, mem_range]
        constructor
        · rintro (⟨k,g,rfl⟩ | ⟨g,rfl⟩)
          · exact ⟨⟨k.val,subset_insert j S k.property⟩,g,rfl⟩
          · exact ⟨⟨j,mem_insert j S⟩,g,rfl⟩
        · rintro ⟨⟨k,hk⟩,g,rfl⟩
          rcases mem_insert_iff.mp hk with hk' | hk'
          · subst k
            exact Or.inr ⟨g,rfl⟩
          · exact Or.inl ⟨⟨k,hk'⟩,g,rfl⟩

private theorem partialBase_comp_inclusion (S : Set J) (x : X) :
    (pointed (inclusion n a) x).induced =
      (pointed (partialInclusion n a S) (partialBase n a S x)).induced.comp
        (pointed (partialBase n a S) x).induced := by
  rw [← induced_comp]
  rfl

private def liftIntoEmbedding {A : Type*} {B : Type*} {D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {f : A → B} (hf : IsEmbedding f) (g : C(D,B)) (hg : range g ⊆ range f) : C(D,A) where
  toFun t := (hg (mem_range_self t)).choose
  continuous_toFun := hf.isInducing.continuous_iff.mpr (by
    convert g.continuous using 1
    ext t
    exact (hg (mem_range_self t)).choose_spec)

private theorem liftIntoEmbedding_apply {A : Type*} {B : Type*} {D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {f : A → B} (hf : IsEmbedding f) (g : C(D,B)) (hg : range g ⊆ range f) (t : D) :
    f (liftIntoEmbedding hf g hg t) = g t :=
  (hg (mem_range_self t)).choose_spec

private def liftPathHomotopy {A : Type*} {B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (hf : IsEmbedding f) {x y : A} {p q : Path x y}
    (H : (p.map f.continuous).Homotopy (q.map f.continuous))
    (hH : range H ⊆ range f) : p.Homotopy q where
  toContinuousMap := liftIntoEmbedding hf H.toContinuousMap hH
  map_zero_left t := hf.injective
    ((liftIntoEmbedding_apply hf H.toContinuousMap hH (0,t)).trans (H.apply_zero t))
  map_one_left t := hf.injective
    ((liftIntoEmbedding_apply hf H.toContinuousMap hH (1,t)).trans (H.apply_one t))
  prop' s t ht := hf.injective
    ((liftIntoEmbedding_apply hf H.toContinuousMap hH (s,t)).trans (H.prop' s t ht))

private theorem fullFamilyFundamentalGroup [PathConnectedSpace X] (hn : ∀ j, 2 ≤ n j)
    (x : X) (z : ∀ j, Sphere (n j)) (d : ∀ j, Path x (a j (z j))) :
    Function.Surjective (pointed (inclusion n a) x).induced ∧
      (pointed (inclusion n a) x).induced.ker =
        Subgroup.normalClosure (⋃ j, Set.range (DiskAttachment.attachingHom (a j) (z j) (d j))) := by
  constructor
  · intro g
    obtain ⟨p,rfl⟩ := P202.Topology.loopClass_surjective g
    obtain ⟨S,hS,hp⟩ := compact_finite_disk_support n a (range p)
      (isCompact_range p.continuous)
    let f := partialInclusion n a S
    let q : Path (partialBase n a S x) (partialBase n a S x) :=
      { toContinuousMap := liftIntoEmbedding (partialInclusion_isClosedEmbedding n a S).isEmbedding
          p.toContinuousMap hp
        source' := (partialInclusion_injective n a S)
          ((liftIntoEmbedding_apply _ p.toContinuousMap hp 0).trans p.source)
        target' := (partialInclusion_injective n a S)
          ((liftIntoEmbedding_apply _ p.toContinuousMap hp 1).trans p.target) }
    obtain ⟨b,hb⟩ := (finiteFamilyFundamentalGroup n a hn x z d S hS).1 (loopClass q)
    use b
    calc
      _ = (pointed f (partialBase n a S x)).induced
          ((pointed (partialBase n a S) x).induced b) :=
        DFunLike.congr_fun (partialBase_comp_inclusion n a S x) b
      _ = _ := by
        rw [hb, inducedFormula]
        congr 1
        ext t
        exact liftIntoEmbedding_apply (partialInclusion_isClosedEmbedding n a S).isEmbedding
          p.toContinuousMap hp t
  · apply le_antisymm
    · intro g hg
      obtain ⟨p,rfl⟩ := P202.Topology.loopClass_surjective g
      have hp : loopClass (p.map (inclusion n a).continuous) =
          loopClass (Path.refl (inclusion n a x)) := by
        change (pointed (inclusion n a) x).induced (loopClass p) = 1 at hg
        calc
          _ = (pointed (inclusion n a) x).induced (loopClass p) :=
            (inducedFormula X (Attached n a) x _ (pointed (inclusion n a) x) p).symm
          _ = _ := hg
      obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp (congrArg pathClass hp)
      obtain ⟨S,hS,hH⟩ := compact_finite_disk_support n a (range H)
        (isCompact_range H.continuous)
      let f := partialInclusion n a S
      let p' := p.map (partialBase n a S).continuous
      let K : (p'.map f.continuous).Homotopy
          ((Path.refl (partialBase n a S x)).map f.continuous) := H
      let L := liftPathHomotopy f (partialInclusion_isClosedEmbedding n a S).isEmbedding K hH
      have hk : loopClass p ∈ (pointed (partialBase n a S) x).induced.ker := by
        change (pointed (partialBase n a S) x).induced (loopClass p) = 1
        rw [inducedFormula]
        apply P202.Topology.pathClass_injective
        exact Path.Homotopic.Quotient.eq.mpr ⟨L⟩
      rw [(finiteFamilyFundamentalGroup n a hn x z d S hS).2] at hk
      exact Subgroup.normalClosure_mono
        (iUnion_subset fun j : S ↦ subset_iUnion
          (fun k ↦ range (DiskAttachment.attachingHom (a k) (z k) (d k))) j.val) hk
    · apply Subgroup.normalClosure_le_normal
      intro b hb
      obtain ⟨j,g,rfl⟩ := by simpa only [mem_iUnion, mem_range] using hb
      let S : Set J := {j}
      have hj : DiskAttachment.attachingHom (a j) (z j) (d j) g ∈
          (pointed (partialBase n a S) x).induced.ker := by
        rw [(finiteFamilyFundamentalGroup n a hn x z d S (finite_singleton j)).2]
        apply Subgroup.subset_normalClosure
        exact mem_iUnion.mpr ⟨⟨j,mem_singleton j⟩, mem_range_self g⟩
      change _ = 1
      calc
        _ = (pointed (partialInclusion n a S) (partialBase n a S x)).induced
            ((pointed (partialBase n a S) x).induced
              (DiskAttachment.attachingHom (a j) (z j) (d j) g)) :=
          DFunLike.congr_fun (partialBase_comp_inclusion n a S x) _
        _ = 1 := by
          rw [show (pointed (partialBase n a S) x).induced
            (DiskAttachment.attachingHom (a j) (z j) (d j) g) = 1 from hj, map_one]

end DiskFamily

open P202.Attachments in
theorem attachedDiskFamily : EdgePresentationSpec.attachedDiskFamily.{u,v} := by
  intro X _ _ J n hn a x z d
  let f := (PointedMap.mk (inclusion n a) (x := x) rfl).induced
  obtain ⟨hs,hk⟩ := DiskFamily.fullFamilyFundamentalGroup n a hn x z d
  let N := Subgroup.normalClosure (⋃ j, range (DiskAttachment.attachingHom (a j) (z j) (d j)))
  change f.ker = N at hk
  let q := QuotientGroup.lift N f (le_of_eq hk.symm)
  refine ⟨MulEquiv.ofBijective q ?_, fun _ ↦ rfl⟩
  constructor
  · intro g h e
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective h
    change f g = f h at e
    apply QuotientGroup.eq.mpr
    change g⁻¹ * h ∈ N
    rw [← hk]
    change f (g⁻¹ * h) = 1
    rw [map_mul, map_inv, e, inv_mul_cancel]
  · intro g
    obtain ⟨b,rfl⟩ := hs g
    exact ⟨QuotientGroup.mk b,rfl⟩


open P202.Attachments in
theorem attachedTwoCellFamily : EdgePresentationSpec.attachedTwoCellFamily.{u,v} := by
  intro X _ _ J a x z d η
  let n : J → ℕ := fun _ ↦ 2
  let R := fun j ↦ DiskAttachment.attachingHom (a j) z (d j)
  let g := η.symm (Multiplicative.ofAdd (1 : ℤ))
  obtain ⟨e,he⟩ := attachedDiskFamily n (fun _ ↦ le_rfl) a x (fun _ ↦ z) d
  have hN : Subgroup.normalClosure (⋃ j, range (R j)) =
      Subgroup.normalClosure (range fun j ↦ R j g) := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro b hb
      obtain ⟨j,s,rfl⟩ := by simpa only [mem_iUnion, mem_range] using hb
      have hs : s = g ^ (η s).toAdd := by
        apply η.injective
        rw [map_zpow, MulEquiv.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        simp
      rw [hs, map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (mem_range_self j)) _
    · apply Subgroup.normalClosure_mono
      rintro _ ⟨j,rfl⟩
      exact mem_iUnion.mpr ⟨j,mem_range_self g⟩
  change ∃ e : Pi1 X x ⧸ Subgroup.normalClosure (range fun j ↦ R j g) ≃*
      Pi1 (Attached n a) (inclusion n a x), ∀ b : Pi1 X x, e (QuotientGroup.mk b) =
        (PointedMap.mk (inclusion n a) rfl).induced b
  let h := QuotientGroup.quotientMulEquivOfEq hN.symm
  refine ⟨h.trans e, fun b ↦ ?_⟩
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk, he]

open P202.Attachments in
theorem attachedHigherCellFamily : EdgePresentationSpec.attachedHigherCellFamily.{u,v} := by
  intro X _ _ J n hn a x
  let z (j : J) : Sphere (n j) := P202.Topology.PartialSkeletonAttachment.spherePoint
    (n j) (by have := hn j; omega)
  let d (j : J) : Path x (a j (z j)) := PathConnectedSpace.somePath _ _
  let f := (PointedMap.mk (inclusion n a) (x := x) rfl).induced
  obtain ⟨hs,hk⟩ := DiskFamily.fullFamilyFundamentalGroup n a (fun j ↦ by have := hn j; omega) x z d
  have hbot : Subgroup.normalClosure (⋃ j, range (DiskAttachment.attachingHom (a j) (z j) (d j))) =
      (⊥ : Subgroup (Pi1 X x)) := by
    apply le_antisymm _ bot_le
    apply Subgroup.normalClosure_le_normal
    intro b hb
    obtain ⟨j,g,rfl⟩ := by simpa only [mem_iUnion, mem_range] using hb
    have hs := (P202.Topology.spheresSimplyConnected (n j - 1) (by have := hn j; omega)).2
    change SimplyConnectedSpace
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n j - 1 + 1))) 1) at hs
    have he : n j - 1 + 1 = n j := by have := hn j; omega
    rw [he] at hs
    have : SimplyConnectedSpace (Sphere (n j)) := hs
    rw [Subsingleton.elim g (1 : Pi1 (Sphere (n j)) (z j)), map_one]
    exact Subgroup.one_mem _
  change f.ker = _ at hk
  rw [hbot] at hk
  exact ⟨MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hk, hs⟩, fun _ ↦ rfl⟩

open P202.Attachments in
theorem attachedBasedLoopFamily : EdgePresentationSpec.attachedBasedLoopFamily.{u,v} := by
  intro X _ _ J x p
  let H := P202.Topology.euclideanBoundaryCircleHomeomorph
  let z := P202.Topology.boundarySpherePoint 0
  let a (j : J) : C(Sphere 2, X) :=
    (P202.Topology.SurfacePolygonProof.loopCircle (p j)).comp ⟨H,H.continuous⟩
  have ha (j : J) (t : I) : a j (twoDiskBoundaryPoint t) = p j t := by
    change P202.Topology.SurfacePolygonProof.loopCircle (p j)
      (H (P202.Topology.boundarySpherePoint t)) = p j t
    rw [P202.Topology.boundarySpherePoint_circle]
    exact P202.Topology.SurfacePolygonProof.loopCircle_cover (p j) t
  have hpoint (j : J) : a j z = x := (ha j 0).trans (p j).source
  let d (j : J) := (Path.refl x).cast rfl (hpoint j)
  obtain ⟨η,hη⟩ := P202.Topology.boundarySphereLoop_generator
  have hl (j : J) : DiskAttachment.attachingHom (a j) z (d j)
      (η.symm (Multiplicative.ofAdd 1)) = loopClass (p j) := by
    rw [hη]
    change changeBasepoint (d j) ((DiskAttachment.pointedAttachingMap (a j) z).induced
      (loopClass P202.Topology.boundarySphereLoop)) = _
    rw [inducedFormula]
    change changeBasepoint ((Path.refl x).cast rfl (hpoint j))
      (loopClass (P202.Topology.boundarySphereLoop.map (a j).continuous)) = _
    rw [P202.Topology.SurfacePolygonProof.changeBasepoint_constantPath]
    congr 1
    ext t
    exact ha j t
  refine ⟨a,ha,?_⟩
  have hR : range (fun j ↦ DiskAttachment.attachingHom (a j) z (d j)
      (η.symm (Multiplicative.ofAdd 1))) = range (fun j ↦ loopClass (p j)) :=
    congrArg Set.range (funext hl)
  obtain ⟨e,he⟩ := attachedTwoCellFamily a x z d η
  let h := QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure hR.symm)
  exact ⟨h.trans e, fun b ↦ (congrArg e (QuotientGroup.quotientMulEquivOfEq_mk _ b)).trans (he b)⟩

 
namespace Skeleton

open P202.Attachments
open P202.Topology
open P202.Topology.PartialSkeletonAttachment

private abbrev pointed := @DiskFamily.pointed

private theorem interval_pathConnected : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected
    ⟨0, by simp⟩)

/-- A map through an embedding onto a full path component induces an isomorphism
on the based fundamental group. Both the loops and the path homotopies lift. -/
private theorem component_induced_bijective {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (hf : IsEmbedding f) (x : A)
    (hr : range f = pathComponent (f x)) :
    Function.Bijective (pointed f x).induced := by
  let := interval_pathConnected
  constructor
  · intro g h he
    obtain ⟨p,rfl⟩ := loopClass_surjective g
    obtain ⟨q,rfl⟩ := loopClass_surjective h
    change (pointed f x).induced (loopClass p) = (pointed f x).induced (loopClass q) at he
    rw [inducedFormula, inducedFormula] at he
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp (congrArg pathClass he)
    have hH : range H ⊆ range f := by
      rw [hr]
      apply (isPathConnected_range H.continuous).subset_pathComponent
      exact ⟨(0,0), H.source 0⟩
    apply pathClass_injective
    exact Path.Homotopic.Quotient.eq.mpr ⟨DiskFamily.liftPathHomotopy f hf H hH⟩
  · intro g
    obtain ⟨p,rfl⟩ := loopClass_surjective g
    have hp : range p ⊆ range f := by
      rw [hr]
      apply (isPathConnected_range p.continuous).subset_pathComponent
      exact ⟨0,p.source⟩
    let q : Path x x :=
      { toContinuousMap := DiskFamily.liftIntoEmbedding hf p.toContinuousMap hp
        source' := hf.injective ((DiskFamily.liftIntoEmbedding_apply hf _ hp 0).trans p.source)
        target' := hf.injective ((DiskFamily.liftIntoEmbedding_apply hf _ hp 1).trans p.target) }
    refine ⟨loopClass q, ?_⟩
    rw [inducedFormula]
    congr 1
    ext t
    exact DiskFamily.liftIntoEmbedding_apply hf p.toContinuousMap hp t

open private cell_pathComponent_preimage from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations in
private theorem pathComponent_clopen {X : Type u} [TopologicalSpace X] [CWStructure X] (x : X) :
    IsClopen (pathComponent x) := by
  constructor
  · apply (CWStructure.weak_topology _).mpr
    intro n c
    rcases cell_pathComponent_preimage x n c with h | h
    · rw [h]; exact isClosed_empty
    · rw [h]; exact isClosed_univ
  · apply isClosed_compl_iff.mp
    apply (CWStructure.weak_topology _).mpr
    intro n c
    rw [preimage_compl]
    rcases cell_pathComponent_preimage x n c with h | h
    · rw [h, compl_empty]; exact isClosed_univ
    · rw [h, compl_univ]; exact isClosed_empty

private def componentRetraction {Y : Type u} [TopologicalSpace Y] (y : Y)
    (hc : IsClopen (pathComponent y)) : C(Y, pathComponent y) := by
  classical
  let R := (pathComponent y).piecewise id (fun _ ↦ y)
  have hR : ∀ t, R t ∈ pathComponent y := by
    intro t
    by_cases h : t ∈ pathComponent y <;> simp [R,h, mem_pathComponent_self]
  exact ⟨fun t ↦ ⟨R t,hR t⟩, (continuous_id.piecewise
    (by rw [hc.isOpen.frontier_eq, hc.isClosed.closure_eq, sdiff_self]; exact eqOn_empty _ _)
    continuous_const).subtype_mk _⟩

private theorem componentRetraction_apply {Y : Type u} [TopologicalSpace Y] (y : Y)
    (hc : IsClopen (pathComponent y)) {t : Y} (ht : t ∈ pathComponent y) :
    componentRetraction y hc t = ⟨t,ht⟩ := by
  apply Subtype.ext
  simp [componentRetraction, ht]

private theorem componentRetraction_apply_outside {Y : Type u} [TopologicalSpace Y] (y : Y)
    (hc : IsClopen (pathComponent y)) {t : Y} (ht : t ∉ pathComponent y) :
    componentRetraction y hc t = ⟨y,mem_pathComponent_self y⟩ := by
  apply Subtype.ext
  simp [componentRetraction, ht]

open private sphere_pathConnected from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations in
private theorem higherStep {X : Type u} [TopologicalSpace X] [CWStructure X]
    (n : ℕ) (hn : 3 ≤ n) (x : skeletonLT X n) :
    Function.Bijective (pointedSkeletonStep n x).induced := by
  classical
  let U := skeletonLT X n
  let V := skeletonLT X (n+1)
  let x' := skeletonStep n x
  let hc : IsClopen (pathComponent x) := by
    let := skeletalCWStructure (X := X) n
    exact pathComponent_clopen x
  let Cx := pathComponent x
  let x₀ : Cx := ⟨x,mem_pathComponent_self x⟩
  let inc : C(Cx, U) := ⟨Subtype.val,continuous_subtype_val⟩
  let R := componentRetraction x hc
  let z := spherePoint n (by omega)
  let b : Cell X n → C(Sphere n, U) := attachingMap n
  let S : Set (Cell X n) := {c | b c z ∈ Cx}
  let : PathConnectedSpace (Sphere n) := sphere_pathConnected n (by omega)
  have sel (c : Cell X n) (s : Sphere n) : b c s ∈ Cx ↔ c ∈ S := by
    constructor
    · intro h
      exact h.trans ((PathConnectedSpace.joined s z).map (b c).continuous)
    · intro h
      exact h.trans ((PathConnectedSpace.joined z s).map (b c).continuous)
  let d (c : S) : C(Sphere n, Cx) :=
    ⟨fun s ↦ ⟨b c.val s, (sel c.val s).mpr c.property⟩, (b c.val).continuous.subtype_mk _⟩
  let W := Attached (fun _ : S ↦ n) d
  let B : C(Cx,W) := inclusion (fun _ : S ↦ n) d
  let disk (c : Cell X n) : C(Disk n,V) :=
    ⟨diskToSkeleton X CWStructure.boundary_lands n c,
      (characteristic X n c).continuous.subtype_mk _⟩
  let f : C(W,V) := descend (fun _ : S ↦ diskBoundary n) d ((skeletonStep n).comp inc)
    (fun c ↦ disk c.val) (fun c s ↦ Subtype.ext rfl)
  let g (c : Cell X n) : C(Disk n,W) :=
    if h : c ∈ S then DiskFamily.cellMap (fun _ : S ↦ n) d ⟨c,h⟩
    else ContinuousMap.const _ (B x₀)
  have hg (c : Cell X n) (s : Sphere n) : g c (boundaryInclusion n s) = (B.comp R) (b c s) := by
    by_cases h : c ∈ S
    · simp only [g, dite_eq_left h, ContinuousMap.comp_apply]
      rw [componentRetraction_apply x hc ((sel c s).mpr h)]
      exact cell_boundary (fun _ : S ↦ diskBoundary n) d ⟨c,h⟩ s
    · simp only [g, dite_eq_right h, ContinuousMap.comp_apply, ContinuousMap.const_apply]
      rw [componentRetraction_apply_outside x hc (fun hs ↦ h ((sel c s).mp hs))]
  obtain ⟨G,⟨hGbase,hGdisk⟩,_⟩ := attachmentPushout n (B.comp R) g hg
  have hGf : Function.LeftInverse G f := by
    intro w
    refine Quot.inductionOn w ?_
    rintro (y | ⟨⟨c,hc'⟩,t⟩)
    · change G (oldSkeletonInclusion X n y.val) = B y
      rw [hGbase]
      change B (R y.val) = B y
      rw [componentRetraction_apply x hc y.property]
    · change G (diskToSkeleton X CWStructure.boundary_lands n c t) =
        DiskFamily.cellMap (fun _ : S ↦ n) d ⟨c,hc'⟩ t
      rw [hGdisk]
      simp [g,hc']
  have hf : IsEmbedding f := hGf.isEmbedding G.continuous f.continuous
  let k : C(U,Bool) :=
    ⟨fun y ↦ decide (y ∈ Cx), (continuous_bool_rng true).mpr (by
      rw [show (fun y : U ↦ decide (y ∈ Cx)) ⁻¹' ({true} : Set Bool) = Cx by ext y; simp]
      exact hc)⟩
  obtain ⟨K,⟨hKbase,hKdisk⟩,_⟩ := attachmentPushout n k
    (fun c ↦ ContinuousMap.const _ (decide (c ∈ S))) (fun c s ↦ by
      change decide (c ∈ S) = decide (b c s ∈ Cx)
      by_cases h : c ∈ S
      · rw [decide_eq_true h, decide_eq_true ((sel c s).mpr h)]
      · rw [decide_eq_false h, decide_eq_false (fun hs ↦ h ((sel c s).mp hs))])
  have hxK : K x' = true := by
    change K (oldSkeletonInclusion X n x) = true
    rw [hKbase]
    exact decide_eq_true (mem_pathComponent_self x)
  let : PathConnectedSpace Cx := isPathConnected_iff_pathConnectedSpace.mp
    isPathConnected_pathComponent
  have hW : PathConnectedSpace W := DiskFamily.attached_pathConnected _ _ (fun _ ↦ z)
  have hr : range f = pathComponent x' := by
    apply Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      have eq : f (B x₀) = x' := rfl
      rw [← eq]
      exact (PathConnectedSpace.joined (B x₀) y).map f.continuous
    · intro y hy
      let := interval_pathConnected
      have hyK : K y = true := by
        have eq := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
          (K.continuous.comp hy.somePath.continuous) (x := 1) (y := 0)
        change K (hy.somePath 1) = K (hy.somePath 0) at eq
        simpa [hxK] using eq
      obtain ⟨t,ht⟩ := (CWStructure.attachment_quotient n).surjective y
      cases t with
      | inl u =>
        change oldSkeletonInclusion X n u = y at ht
        have hu : u ∈ Cx := by simpa [← ht,hKbase,k] using hyK
        exact ⟨B ⟨u,hu⟩,ht⟩
      | inr p =>
        change diskToSkeleton X CWStructure.boundary_lands n p.1 p.2 = y at ht
        have hp : p.1 ∈ S := by simpa [← ht,hKdisk] using hyK
        exact ⟨DiskFamily.cellMap (fun _ : S ↦ n) d ⟨p.1,hp⟩ p.2,ht⟩
  let fc : PointedMap W V (B x₀) x' := pointed f (B x₀)
  let ic := pointed inc x₀
  let bc := pointed B x₀
  have hfc : Function.Bijective fc.induced := component_induced_bijective f hf (B x₀) hr
  have hic : Function.Bijective ic.induced :=
    component_induced_bijective inc IsEmbedding.subtypeVal x₀ Subtype.range_coe
  obtain ⟨e,he⟩ := attachedHigherCellFamily (fun _ : S ↦ n) (fun _ ↦ hn) d x₀
  have hbc : Function.Bijective bc.induced := by
    change ∀ b, e b = bc.induced b at he
    exact (funext he) ▸ e.bijective
  have hcomp : ((pointedSkeletonStep n x).induced).comp ic.induced =
      fc.induced.comp bc.induced := by
    rw [← induced_comp, ← induced_comp]
    rfl
  apply (Function.Bijective.of_comp_iff _ hic).mp
  change Function.Bijective (((pointedSkeletonStep n x).induced).comp ic.induced)
  rw [hcomp]
  exact hfc.comp hbc


/-- Recover an entire skeletal step as the family adjunction, with the old
skeleton and all the characteristic disks mapped by their actual inclusions. -/
def attachmentHomeomorph {X : Type u} [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    Attached (fun _ : Cell X n ↦ n) (attachingMap (X := X) n) ≃ₜ skeletonLT X (n+1) := by
  let a := P202.Cellular.attachingMap (X := X) n
  let c (j : Cell X n) : C(Disk n, skeletonLT X (n+1)) :=
    ⟨diskToSkeleton X CWStructure.boundary_lands n j,
      (characteristic X n j).continuous.subtype_mk _⟩
  let f := descend (fun _ : Cell X n ↦ diskBoundary n) a (skeletonStep n) c
    (fun _ _ ↦ Subtype.ext rfl)
  let b := inclusion (fun _ : Cell X n ↦ n) a
  let g := DiskFamily.cellMap (fun _ : Cell X n ↦ n) a
  let h : ∀ j z, g j (boundaryInclusion n z) = b (a j z) :=
    cell_boundary (fun _ : Cell X n ↦ diskBoundary n) a
  let P := attachmentPushout n b g h
  let f' := P.choose
  have hf' := P.choose_spec.1
  refine ⟨⟨f,f',?_,?_⟩,f.continuous,f'.continuous⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro (y | ⟨j,z⟩)
    · exact hf'.1 y
    · exact hf'.2 j z
  · intro x
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    rcases p with y | ⟨j,z⟩
    · change f (f' (oldSkeletonInclusion X n y)) = _
      rw [hf'.1]
      rfl
    · change f (f' (diskToSkeleton X CWStructure.boundary_lands n j z)) = _
      rw [hf'.2]
      rfl

@[simp] theorem attachmentHomeomorph_inclusion {X : Type u} [TopologicalSpace X] [CWStructure X]
    (n : ℕ) (x : skeletonLT X n) :
    attachmentHomeomorph (X := X) n
      (inclusion (fun _ : Cell X n ↦ n) (attachingMap (X := X) n) x) = skeletonStep n x := rfl

@[simp] theorem attachmentHomeomorph_cell {X : Type u} [TopologicalSpace X] [CWStructure X]
    (n : ℕ) (c : Cell X n) (z : Disk n) :
    attachmentHomeomorph (X := X) n
      (DiskFamily.cellMap (fun _ : Cell X n ↦ n) (attachingMap (X := X) n) c z) =
      diskToSkeleton X CWStructure.boundary_lands n c z := rfl

private theorem boundedHigher {X : Type u} [TopologicalSpace X] [CWStructure X]
    (k : ℕ) (x : skeletonLT X 3) :
    Function.Bijective (pointedBoundedSkeletonInclusion 3 (3+k)
      (Nat.le_add_right 3 k) x).induced := by
  induction k with
  | zero =>
    change Function.Bijective (PointedMap.id x).induced
    rw [P202.Topology.induced_id]
    exact Function.bijective_id
  | succ k ih =>
    let f := pointedBoundedSkeletonInclusion 3 (3+k) (Nat.le_add_right 3 k) x
    let g := pointedSkeletonStep (3+k) (f.map x)
    have h : (pointedBoundedSkeletonInclusion 3 (3+(k+1)) (Nat.le_add_right 3 (k+1)) x).induced =
        g.induced.comp f.induced := by
      exact induced_comp f g
    rw [h]
    exact (higherStep (3+k) (by omega) (f.map x)).comp ih

private theorem compactImage_boundedSkeleton {X : Type u} [TopologicalSpace X] [CWStructure X]
    {D : Type v} [TopologicalSpace D] [CompactSpace D] (f : C(D,X)) :
    ∃ k, range f ⊆ skeletonLT X (3+k) := by
  obtain ⟨A,hA,hf⟩ := compactImageFiniteSupport f
  obtain ⟨N,hN⟩ := (hA.image (fun a : Σ n, Cell X n ↦ a.1)).bddAbove
  refine ⟨N, hf.trans ?_⟩
  intro x hx
  obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
  have hn : n ≤ N := hN ⟨⟨n,c.val⟩,c.property,rfl⟩
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨c.val,hc⟩⟩⟩

private def ambient {X : Type u} [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    C(skeletonLT X n, X) := ⟨Subtype.val,continuous_subtype_val⟩

private theorem ambient_comp {X : Type u} [TopologicalSpace X] [CWStructure X]
    (k : ℕ) (x : skeletonLT X 3) :
    (pointed (ambient 3) x).induced =
      let f := pointedBoundedSkeletonInclusion 3 (3+k) (Nat.le_add_right 3 k) x
      (pointed (ambient (3+k)) (f.map x)).induced.comp f.induced := by
  let f := pointedBoundedSkeletonInclusion 3 (3+k) (Nat.le_add_right 3 k) x
  exact induced_comp f (pointed (ambient (3+k)) (f.map x))

private theorem ambient_twoSkeleton_bijective {X : Type u} [TopologicalSpace X] [CWStructure X]
    (x : skeletonLT X 3) :
    Function.Bijective (pointed (ambient 3) x).induced := by
  constructor
  · intro g h he
    obtain ⟨p,rfl⟩ := loopClass_surjective g
    obtain ⟨q,rfl⟩ := loopClass_surjective h
    change (pointed (ambient 3) x).induced (loopClass p) =
      (pointed (ambient 3) x).induced (loopClass q) at he
    rw [inducedFormula, inducedFormula] at he
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp (congrArg pathClass he)
    obtain ⟨k,hk⟩ := compactImage_boundedSkeleton H.toContinuousMap
    let f := pointedBoundedSkeletonInclusion 3 (3+k) (Nat.le_add_right 3 k) x
    let p' := p.map f.map.continuous
    let q' := q.map f.map.continuous
    let H' : (p'.map (ambient (3+k)).continuous).Homotopy
        (q'.map (ambient (3+k)).continuous) := H
    have hH' : range H' ⊆ range (ambient (X := X) (3+k)) := by
      rw [show range (ambient (X := X) (3+k)) = skeletonLT X (3+k) from Subtype.range_coe]
      exact hk
    let L := DiskFamily.liftPathHomotopy (ambient (3+k)) IsEmbedding.subtypeVal H' hH'
    apply (boundedHigher k x).1
    change f.induced (loopClass p) = f.induced (loopClass q)
    rw [inducedFormula, inducedFormula]
    apply pathClass_injective
    exact Path.Homotopic.Quotient.eq.mpr ⟨L⟩
  · intro g
    obtain ⟨p,rfl⟩ := loopClass_surjective g
    obtain ⟨k,hk⟩ := compactImage_boundedSkeleton p.toContinuousMap
    let f := pointedBoundedSkeletonInclusion 3 (3+k) (Nat.le_add_right 3 k) x
    let q : Path (f.map x) (f.map x) :=
      { toFun := fun t ↦ ⟨p t,hk (mem_range_self t)⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    obtain ⟨g,hg⟩ := (boundedHigher k x).2 (loopClass q)
    refine ⟨g,?_⟩
    calc
      _ = (pointed (ambient (3+k)) (f.map x)).induced (f.induced g) :=
        DFunLike.congr_fun (ambient_comp k x) g
      _ = _ := by
        change f.induced g = loopClass q at hg
        rw [hg, inducedFormula]
        congr 1


end Skeleton

theorem twoSkeletonFundamentalGroup : EdgePresentationSpec.twoSkeletonFundamentalGroup.{u} := by
  intro X _ _ x
  exact ⟨MulEquiv.ofBijective _ (Skeleton.ambient_twoSkeleton_bijective x), fun _ ↦ rfl⟩

open P202.Topology in
/-- A prescribed spanning tree gives a free basis for the fundamental group
of the actual graph, with each generator given by its tree-joined edge. -/
theorem chosenTreeBasis {X : Type u} [TopologicalSpace X] [CWStructure X]
    (hgraph : IsGraph X) (T : Set (Cell X 1)) (hT : (graphEndpoints X).IsSpanningTree T)
    (r : GraphVertex X) :
    ∃ (p : ∀ v : GraphVertex X, Path r.val v.val)
      (Φ : FreeGroup {e : Cell X 1 // e ∉ T} ≃* Pi1 X r.val),
      (∀ v t, p v t ∈ graphTreeCarrier T) ∧
      ∀ e : {e : Cell X 1 // e ∉ T},
        Φ (FreeGroup.of e) = loopClass
          (((p ((graphEndpoints X).source e.val)).trans (graphEdgePath e.val)).trans
            (p ((graphEndpoints X).target e.val)).symm) := by
  obtain ⟨p,hp⟩ := graph_tree_paths hT r
  obtain ⟨Φ,hΦ⟩ := bouquetFreeGroup {e : Cell X 1 // e ∉ T}
  let G := graphBouquetPointedMap hgraph T r
  let Ψ := MulEquiv.ofBijective G.induced
    (graphBouquetPointedMap_induced_bijective hgraph T r (treeContractibility T hT))
  refine ⟨p,Φ.trans Ψ.symm,hp,fun e ↦ Ψ.injective ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hΦ]
  exact (graphBouquetPointedMap_generator hgraph T r p hp e).symm


open P202.Attachments P202.Topology P202.Topology.PartialSkeletonAttachment in
/-- The CW presentation with a specified basis of the actual one-skeleton.
Every two-cell contributes its based attaching loop, with no cardinality bound. -/
theorem cwPresentationOfOneSkeletonData {X : Type u} [TopologicalSpace X] [CWStructure X]
    {x : X} (D : OneSkeletonPresentation X x) :
    ∃ e : PresentedGroup (Set.range D.relator) ≃* Pi1 X x,
      ∀ j, e (PresentedGroup.of j) = D.ambientGenerator j := by
  let B := OneSkeleton X
  let r := vertexInOneSkeleton D.root
  let W := Skeleton.attachmentHomeomorph (X := X) 2
  let n := fun _ : Cell X 2 ↦ 2
  let a := P202.Cellular.attachingMap (X := X) 2
  let i := inclusion n a
  let r' := skeletonStep 2 r
  let : CWStructure B := skeletalCWStructure 2
  let : ConnectedSpace B := D.connected
  let : PathConnectedSpace B := cw_pathConnectedSpace
  obtain ⟨E,hE⟩ := attachedTwoCellFamily a r D.sphereBasepoint D.cellPaths D.sphereEquiv
  let H := pointedHomeomorphEquiv W (i r) r' rfl
  let A := MulEquiv.ofBijective _ (Skeleton.ambient_twoSkeleton_bijective r')
  let E' := H.trans (A.trans (changeBasepoint D.basepath))
  let R := fun c : Cell X 2 ↦ DiskAttachment.attachingHom (a c) D.sphereBasepoint (D.cellPaths c)
    (D.sphereEquiv.symm (Multiplicative.ofAdd 1))
  have hR : D.freeEquiv '' Set.range D.relator = Set.range R := by
    rw [← Set.range_comp]
    congr 1
    funext c
    exact D.freeEquiv.apply_symm_apply (R c)
  let Q := QuotientGroup.congr
    (Subgroup.normalClosure (Set.range D.relator)) (Subgroup.normalClosure (Set.range R))
    D.freeEquiv ((Subgroup.map_normalClosure _ D.freeEquiv.toMonoidHom D.freeEquiv.surjective).trans
      (congrArg Subgroup.normalClosure hR))
  refine ⟨Q.trans (E.trans E'), fun j ↦ ?_⟩
  change E' (E (QuotientGroup.mk (D.freeEquiv (FreeGroup.of j)))) = D.ambientGenerator j
  rw [hE]
  have hcomp :
      (VanKampen.ambientMap (skeletonLT X 2) D.root.val r.property).induced =
        (Skeleton.pointed (Skeleton.ambient 3) r').induced.comp
          ((Skeleton.pointed ⟨W,W.continuous⟩ (i r)).induced.comp
            (Skeleton.pointed i r).induced) := by
    let f := Skeleton.pointed i r
    let g := Skeleton.pointed (⟨W,W.continuous⟩ : C(_,_)) (i r)
    let h := Skeleton.pointed (Skeleton.ambient 3) r'
    exact (induced_comp (g.comp f) h).trans
      (congrArg h.induced.comp (induced_comp f g))
  change changeBasepoint D.basepath
      ((Skeleton.pointed (Skeleton.ambient 3) r').induced
        ((Skeleton.pointed ⟨W,W.continuous⟩ (i r)).induced
          ((Skeleton.pointed i r).induced (D.freeEquiv (FreeGroup.of j))))) = _
  exact congrArg (changeBasepoint D.basepath) (DFunLike.congr_fun hcomp.symm _)


section SimplicialPaths

open CategoryTheory Opposite Convexity
open scoped Simplicial

private abbrev SimplexPoint (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

private def simplexChart {X : SSet.{u}} {n : SimplexCategory} (a : X.obj (op n)) :
    C(SimplexPoint n, realization.obj X) :=
  (simplexMap a).hom.comp ⟨ULift.up, continuous_uliftUp⟩

private def standardEdge {n : SimplexCategory} (f : ⦋1⦌ ⟶ n) :
    Path (StdSimplex.single (f.toOrderHom 0) : SimplexPoint n)
      (StdSimplex.single (f.toOrderHom 1)) where
  toFun t := (StdSimplex.homeomorphI.symm t).map f.toOrderHom
  continuous_toFun := (StdSimplex.continuous_map (R := ℝ) (fun i : Fin 2 ↦ f.toOrderHom i)).comp
    StdSimplex.homeomorphI.symm.continuous
  source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]
  target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]

private theorem simplexChart_edge {X : SSet.{u}} {n : SimplexCategory} (a : X.obj (op n))
    (f : ⦋1⦌ ⟶ n) {x y : X _⦋0⦌} (e : X.Edge x y) (h : X.map f.op a = e.edge) (t : I) :
    simplexChart a (standardEdge f t) = edgePath e t := by
  let q := StdSimplex.homeomorphI.symm t
  have H := congrArg (fun F : SimplexCategory.toTop.obj ⦋1⦌ ⟶ realization.obj X ↦
    F (ULift.up q)) (simplexOperators f a)
  rw [h] at H
  exact H.trans (by
    change (realization.map (SSet.yonedaEquiv.symm e.edge))
        (SSet.toTopSimplex.inv.app ⦋1⦌ (ULift.up q)) =
      (realization.map (SSet.yonedaEquiv.symm e.edge))
        (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))
    rfl)

private theorem triangle_simplyConnected : SimplyConnectedSpace (SimplexPoint ⦋2⦌) := by
  obtain ⟨h,_⟩ := P202.Topology.diskSimplexParametrization 2
  have : ContractibleSpace (Disk 2) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, by simp [Metric.mem_closedBall]⟩
  have : ContractibleSpace (SimplexPoint ⦋2⦌) := h.symm.contractibleSpace
  infer_instance

/-- The two consecutive realized paths of a simplex are homotopic,
relative to their endpoints, to its composite edge. -/
theorem realizedEdgeComposition {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}
    {e₀₁ : X.Edge x₀ x₁} {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}
    (c : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    ((edgePath e₀₁).trans (edgePath e₁₂)).Homotopic (edgePath e₀₂) := by
  let f := simplexChart c.simplex
  let V (i : Fin 3) : SimplexPoint ⦋2⦌ := StdSimplex.single i
  let p : Path (V 0) (V 1) := standardEdge (SimplexCategory.δ (2 : Fin 3))
  let q : Path (V 1) (V 2) := standardEdge (SimplexCategory.δ (0 : Fin 3))
  let r : Path (V 0) (V 2) := standardEdge (SimplexCategory.δ (1 : Fin 3))
  have xy : f (V 0) = vertex x₀ := calc
    f (V 0) = f (p 0) := congrArg f p.source.symm
    _ = edgePath e₀₁ 0 := simplexChart_edge c.simplex _ _ c.d₂ 0
    _ = _ := (edgePath e₀₁).source
  have yz : f (V 1) = vertex x₁ := calc
    f (V 1) = f (p 1) := congrArg f p.target.symm
    _ = edgePath e₀₁ 1 := simplexChart_edge c.simplex _ _ c.d₂ 1
    _ = _ := (edgePath e₀₁).target
  have zz : f (V 2) = vertex x₂ := calc
    f (V 2) = f (q 1) := congrArg f q.target.symm
    _ = edgePath e₁₂ 1 := simplexChart_edge c.simplex _ _ c.d₀ 1
    _ = _ := (edgePath e₁₂).target
  let := triangle_simplyConnected
  have H : (p.trans q).Homotopic r :=
    Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _)
  have p' : (p.map f.continuous).cast xy.symm yz.symm = edgePath e₀₁ := by
    ext t
    exact simplexChart_edge c.simplex _ _ c.d₂ t
  have q' : (q.map f.continuous).cast yz.symm zz.symm = edgePath e₁₂ := by
    ext t
    exact simplexChart_edge c.simplex _ _ c.d₀ t
  have r' : (r.map f.continuous).cast xy.symm zz.symm = edgePath e₀₂ := by
    ext t
    exact simplexChart_edge c.simplex _ _ c.d₁ t
  have H' : (((p.trans q).map f.continuous).cast xy.symm zz.symm).Homotopic
      ((r.map f.continuous).cast xy.symm zz.symm) := (H.map f).pathCast _ _
  rwa [Path.map_trans, Path.cast_trans _ _ xy.symm yz.symm zz.symm, p',q',r'] at H'

open CategoryTheory in
/-- In a realized nerve, a composable pair gives the concrete edge relation. -/
theorem classifyingEdgeComposition {D : Type u} [Category.{v} D] {a b c : D}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((classifyingEdge f).trans (classifyingEdge g)).Homotopic (classifyingEdge (f ≫ g)) :=
  realizedEdgeComposition (SSet.Edge.CompStruct.mk (ComposableArrows.mk₂ f g)
    (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g))

/-- The based loop of an oriented edge, with the two tree paths in the
conventions of the paper. -/
def basedEdgeLoop {Y : Type u} [TopologicalSpace Y] {r a b : Y}
    (p : Path r a) (q : Path r b) (e : Path a b) : FundamentalGroup Y r :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans e).trans q.symm))

theorem basedEdgeLoop_comp {Y : Type u} [TopologicalSpace Y] {r a b c : Y}
    (p : Path r a) (q : Path r b) (s : Path r c)
    {e : Path a b} {f : Path b c} {g : Path a c}
    (h : (e.trans f).Homotopic g) :
    basedEdgeLoop q s f * basedEdgeLoop p q e = basedEdgeLoop p s g := by
  let P := Path.Homotopic.Quotient.mk p
  let Q := Path.Homotopic.Quotient.mk q
  let S := Path.Homotopic.Quotient.mk s
  let E := Path.Homotopic.Quotient.mk e
  let F := Path.Homotopic.Quotient.mk f
  let G := Path.Homotopic.Quotient.mk g
  have hEF : E.trans F = G := Path.Homotopic.Quotient.eq.mpr h
  have eq : (((P.trans E).trans Q.symm).trans ((Q.trans F).trans S.symm)) =
      (P.trans G).trans S.symm := by
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc Q.symm Q,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc E F, hEF]
  exact congrArg FundamentalGroup.fromPath eq

/-- Triangle and degeneracy relations in the realized nerve hold for any
choices of paths from the root to the objects. -/
theorem basedClassifyingEdge_comp {D : Type u} [Category.{v} D] {d a b c : D}
    (p : ∀ a, Path (classifyingVertex d) (classifyingVertex a)) (f : a ⟶ b) (g : b ⟶ c) :
    basedEdgeLoop (p b) (p c) (classifyingEdge g) *
      basedEdgeLoop (p a) (p b) (classifyingEdge f) =
        basedEdgeLoop (p a) (p c) (classifyingEdge (f ≫ g)) :=
  basedEdgeLoop_comp _ _ _ (classifyingEdgeComposition f g)

theorem basedClassifyingEdge_id {D : Type u} [Category.{v} D] {r a : D}
    (p : ∀ a, Path (classifyingVertex r) (classifyingVertex a)) :
    basedEdgeLoop (p a) (p a) (classifyingEdge (𝟙 a)) = 1 := by
  have h := basedClassifyingEdge_comp p (𝟙 a) (𝟙 a)
  rw [Category.id_comp] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- The specified generators define the canonical homomorphism to the
actual fundamental group once the root paths along the tree are fixed. -/
def nervePresentationHom {D : Type u} [Category.{v} D] {r : D}
    (T : Set (Σ a b : D, a ⟶ b))
    (p : ∀ a, Path (classifyingVertex r) (classifyingVertex a))
    (ht : ∀ f ∈ T, basedEdgeLoop (p f.1) (p f.2.1) (classifyingEdge f.2.2) = 1) :
    PresentedGroup (nerveRelators D T) →*
      FundamentalGroup (classifyingSpace.obj (Cat.of D)) (classifyingVertex r) :=
  PresentedGroup.toGroup (f := fun f ↦ basedEdgeLoop (p f.1) (p f.2.1) (classifyingEdge f.2.2)) (by
    intro w hw
    rcases hw with (⟨f,hf,rfl⟩ | ⟨a,rfl⟩) | ⟨a,b,c,f,g,rfl⟩
    · exact FreeGroup.lift_apply_of.trans (ht f hf)
    · exact FreeGroup.lift_apply_of.trans (basedClassifyingEdge_id p)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [basedClassifyingEdge_comp, mul_inv_cancel])

@[simp] theorem nervePresentationHom_of {D : Type u} [Category.{v} D] {r : D}
    (T : Set (Σ a b : D, a ⟶ b))
    (p : ∀ a, Path (classifyingVertex r) (classifyingVertex a))
    (ht : ∀ f ∈ T, basedEdgeLoop (p f.1) (p f.2.1) (classifyingEdge f.2.2) = 1)
    (f : Σ a b : D, a ⟶ b) :
    nervePresentationHom T p ht (PresentedGroup.of f) =
      basedEdgeLoop (p f.1) (p f.2.1) (classifyingEdge f.2.2) :=
  PresentedGroup.toGroup.of _


/-- The rooted edge loop of an unlabelled one-simplex is formed using its two faces. -/
def simplexEdgeLoop {X : SSet.{u}} {r : X _⦋0⦌}
    (p : ∀ x, Path (vertex r) (vertex x)) (a : X _⦋1⦌) :
    FundamentalGroup (realization.obj X) (vertex r) :=
  basedEdgeLoop (p (X.δ 1 a)) (p (X.δ 0 a)) (edgePath (SSet.Edge.mk' a))

theorem simplexEdgeLoop_edge {X : SSet.{u}} {r : X _⦋0⦌}
    (p : ∀ x, Path (vertex r) (vertex x)) {x y : X _⦋0⦌} (e : X.Edge x y) :
    simplexEdgeLoop p e.edge = basedEdgeLoop (p x) (p y) (edgePath e) := by
  have q {a b : X _⦋0⦌} (h : a = b) : p a = (p b).cast rfl (congrArg vertex h) := by
    subst b
    rfl
  have hpath : edgePath (SSet.Edge.mk' e.edge) =
      (edgePath e).cast (congrArg vertex e.src_eq) (congrArg vertex e.tgt_eq) := by
    ext t
    rfl
  unfold simplexEdgeLoop basedEdgeLoop
  rw [q e.src_eq, q e.tgt_eq, hpath, ← Path.cast_symm,
    ← Path.cast_trans, ← Path.cast_trans]
  rfl

theorem simplexEdgeLoop_triangle {X : SSet.{u}} {r : X _⦋0⦌}
    (p : ∀ x, Path (vertex r) (vertex x)) (c : X _⦋2⦌) :
    simplexEdgeLoop p (X.δ 0 c) * simplexEdgeLoop p (X.δ 2 c) =
      simplexEdgeLoop p (X.δ 1 c) := by
  obtain ⟨x,y,z,e,f,g,A,rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex c
  rw [A.d₀, A.d₂, A.d₁, simplexEdgeLoop_edge, simplexEdgeLoop_edge, simplexEdgeLoop_edge]
  exact basedEdgeLoop_comp _ _ _ (realizedEdgeComposition A)


section FreeGroupRelations

private def eraseGenerators {E : Type*} (U : Set E) :
    FreeGroup E →* FreeGroup (↥(Uᶜ : Set E)) := by
  classical
  exact FreeGroup.lift fun e ↦ if h : e ∈ U then 1 else FreeGroup.of ⟨e,h⟩

open scoped Classical in
private theorem eraseGenerators_of {E : Type*} (U : Set E) (e : E) :
    eraseGenerators U (FreeGroup.of e) =
      if h : e ∈ U then 1 else FreeGroup.of ⟨e,h⟩ := by
  classical
  exact FreeGroup.lift_apply_of

private theorem eraseGenerators_surjective_ker {E : Type*} (U : Set E) :
    Function.Surjective (eraseGenerators U) ∧
      (eraseGenerators U).ker = Subgroup.normalClosure (FreeGroup.of '' U) := by
  classical
  let S := FreeGroup.of '' U
  let f := eraseGenerators U
  let g : PresentedGroup S →* FreeGroup (↥(Uᶜ : Set E)) := PresentedGroup.toGroup
    (f := fun e ↦ if h : e ∈ U then 1 else FreeGroup.of ⟨e,h⟩) (by
      rintro _ ⟨e,he,rfl⟩
      rw [FreeGroup.lift_apply_of, dite_eq_left he])
  let h : FreeGroup (↥(Uᶜ : Set E)) →* PresentedGroup S := FreeGroup.lift fun e ↦ PresentedGroup.of e.val
  have gh : g.comp h = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    have he : e.val ∉ U := e.property
    simp [g, h, he]
  have hg : h.comp g = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro e
    change h (g (PresentedGroup.of e)) = PresentedGroup.of e
    by_cases he : e ∈ U
    · have h₁ : g (PresentedGroup.of e) = 1 := by simp [g,he]
      rw [h₁,map_one]
      exact (QuotientGroup.eq_one_iff _ |>.mpr
        (Subgroup.subset_normalClosure (show FreeGroup.of e ∈ S from ⟨e,he,rfl⟩))).symm
    · simp [g,h,he]
  let e : PresentedGroup S ≃* FreeGroup (↥(Uᶜ : Set E)) :=
    { toFun := g
      invFun := h
      left_inv := fun a ↦ DFunLike.congr_fun hg a
      right_inv := fun a ↦ DFunLike.congr_fun gh a
      map_mul' := g.map_mul }
  exact P202.Topology.surjectiveAndKernelOfQuotientEquiv S f e (fun _ ↦ rfl)

/-- Simultaneously invert the free generators. This is used with the
opposite-group map when passing from first-path-first to later-path-first. -/
private def invertFreeGenerators (E : Type*) : FreeGroup E ≃* FreeGroup E := by
  let f : FreeGroup E →* FreeGroup E := FreeGroup.lift fun e ↦ (FreeGroup.of e)⁻¹
  have hf : f.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    have h : f (FreeGroup.of e) = (FreeGroup.of e)⁻¹ := FreeGroup.lift_apply_of
    change f (f (FreeGroup.of e)) = FreeGroup.of e
    rw [h,map_inv,h,inv_inv]
  exact { toFun := f
          invFun := f
          left_inv := fun a ↦ DFunLike.congr_fun hf a
          right_inv := fun a ↦ DFunLike.congr_fun hf a
          map_mul' := f.map_mul }

private theorem invertFreeGenerators_of {E : Type*} (e : E) :
    invertFreeGenerators E (FreeGroup.of e) = (FreeGroup.of e)⁻¹ := by
  change FreeGroup.lift (fun x : E ↦ (FreeGroup.of x)⁻¹) (FreeGroup.of e) = _
  exact FreeGroup.lift_apply_of

end FreeGroupRelations


section OrientedOneSkeleton

open P202.Topology

variable {Y : Type u} [TopologicalSpace Y] [K : CWStructure Y]

/-- Restrict a disk homeomorphism preserving its interior to a homeomorphism
of the open disk. -/
private def interiorHomeomorph {n : ℕ} (e : Disk n ≃ₜ Disk n)
    (he : ∀ z, ‖(e z).val‖ < 1 ↔ ‖z.val‖ < 1) : OpenDisk n ≃ₜ OpenDisk n where
  toFun z := ⟨(e (interiorInclusion n z)).val, by
    have h := (he (interiorInclusion n z)).mpr (DiskFamily.normLt z)
    simpa only [Metric.mem_ball, dist_zero_right] using h⟩
  invFun z := ⟨(e.symm (interiorInclusion n z)).val, by
    have hz : ‖(interiorInclusion n z).val‖ < 1 := DiskFamily.normLt z
    have h := (he (e.symm (interiorInclusion n z))).mp
      (by rw [e.apply_symm_apply]; exact hz)
    simpa only [Metric.mem_ball, dist_zero_right] using h⟩
  left_inv z := by
    apply Subtype.ext
    exact congrArg (fun p : Disk n ↦ p.val) (e.symm_apply_apply (interiorInclusion n z))
  right_inv z := by
    apply Subtype.ext
    exact congrArg (fun p : Disk n ↦ p.val) (e.apply_symm_apply (interiorInclusion n z))
  continuous_toFun :=
    (continuous_subtype_val.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

@[instance_reducible] private def reparametrizedCells (e : ∀ n, Disk n ≃ₜ Disk n) :
    CellStructure Y :=
  ⟨K.toCellStructure.Cell, fun n c ↦
    (K.toCellStructure.characteristic n c).comp ⟨e n,(e n).continuous⟩⟩

private theorem reparametrized_openCell (e : ∀ n, Disk n ≃ₜ Disk n)
    (he : ∀ n z, ‖(e n z).val‖ < 1 ↔ ‖z.val‖ < 1) (n : ℕ) (c : Cell Y n) :
    @openCell Y _ (reparametrizedCells e) n c = openCell Y n c := by
  change range (interiorMap Y n c ∘ interiorHomeomorph (e n) (he n)) = _
  exact (interiorHomeomorph (e n) (he n)).surjective.range_comp _

private theorem reparametrized_skeletonLT (e : ∀ n, Disk n ≃ₜ Disk n)
    (he : ∀ n z, ‖(e n z).val‖ < 1 ↔ ‖z.val‖ < 1) (n : ℕ) :
    @skeletonLT Y _ (reparametrizedCells e) n = skeletonLT Y n := by
  dsimp only [skeletonLT]
  apply iUnion_congr
  intro m
  apply iUnion_congr
  intro hm
  exact iUnion_congr (reparametrized_openCell e he m)

private theorem reparametrized_closedCell (e : ∀ n, Disk n ≃ₜ Disk n)
    (n : ℕ) (c : Cell Y n) :
    @closedCell Y _ (reparametrizedCells e) n c = closedCell Y n c := by
  change range ((characteristic Y n c) ∘ (e n)) = _
  exact (e n).surjective.range_comp _

/-- Reparametrizing each characteristic disk by an interior-preserving
homeomorphism retains the CW structure and all its cell carriers. -/
@[instance_reducible] private def reparametrizeCW
    (e : ∀ n, Disk n ≃ₜ Disk n) (he : ∀ n z, ‖(e n z).val‖ < 1 ↔ ‖z.val‖ < 1) :
    CWStructure Y := by
  letI S : CellStructure Y := reparametrizedCells e
  have hop (n : ℕ) (c : K.toCellStructure.Cell n) :
      @openCell Y _ S n c = @openCell Y _ K.toCellStructure n c :=
    @reparametrized_openCell Y _ K e he n c
  have hcl (n : ℕ) (c : K.toCellStructure.Cell n) :
      @closedCell Y _ S n c = @closedCell Y _ K.toCellStructure n c :=
    @reparametrized_closedCell Y _ K e n c
  refine cwStructureOfWeak (fun n c ↦ ?_) ?_ ?_ (fun n c z hz ↦ ?_) (fun n c ↦ ?_) (fun A ↦ ?_)
  · change IsEmbedding ((@interiorMap Y _ K.toCellStructure n c) ∘ interiorHomeomorph (e n) (he n))
    exact (K.interior_embedding n c).comp (interiorHomeomorph (e n) (he n)).isEmbedding
  · intro c hc d hd hcd
    change Disjoint (@openCell Y _ S c.1 c.2) (@openCell Y _ S d.1 d.2)
    rw [hop, hop]
    exact K.disjoint_interiors hc hd hcd
  · exact (iUnion_congr fun n ↦ iUnion_congr (hop n)).trans K.cover
  · change K.toCellStructure.characteristic n c (e n (boundaryInclusion n z)) ∈ _
    have h : ¬ ‖(e n (boundaryInclusion n z)).val‖ < 1 := by
      rw [he]
      have eq : ‖z.val‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using z.property
      change ¬ ‖z.val‖ < 1
      rw [eq]
      exact lt_irrefl _
    let z' : Sphere n := ⟨_, DiskFamily.onBoundary _ h⟩
    rw [@reparametrized_skeletonLT Y _ K e he n]
    exact K.boundary_lands n c (mem_univ z')
  · obtain ⟨F,hF⟩ := K.closure_finite n c
    refine ⟨F, ?_⟩
    change @closedCell Y _ S n c ⊆ ⋃ d ∈ F, @openCell Y _ S d.1 d.2
    have hun : (⋃ d ∈ F, @openCell Y _ S d.1 d.2) =
        ⋃ d ∈ F, @openCell Y _ K.toCellStructure d.1 d.2 :=
      iUnion_congr (fun d ↦ iUnion_congr (fun _ ↦ hop d.1 d.2))
    rwa [hcl, hun]
  · refine (K.weak_topology A).trans ?_
    apply forall_congr'
    intro n
    apply forall_congr'
    intro c
    change IsClosed (K.toCellStructure.characteristic n c ⁻¹' A) ↔
      IsClosed (e n ⁻¹' (K.toCellStructure.characteristic n c ⁻¹' A))
    exact ((e n).isQuotientMap.isClosed_preimage).symm


private def edgeDiskHomeomorph : I ≃ₜ Disk 1 where
  toFun := edgeDiskPoint
  invFun := edgeDiskParameter
  left_inv := edgeDiskParameter_point
  right_inv := edgeDiskPoint_parameter
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun t : I ↦ EuclideanSpace.single (0 : Fin 1) (2 * (t : ℝ) - 1))
    change Continuous (fun t : I ↦ WithLp.toLp 2
      (Pi.single (M := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) (2 * (t : ℝ) - 1)))
    exact (PiLp.continuous_toLp _ _).comp (continuous_pi fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simpa using (show Continuous (fun t : I ↦ 2 * (t : ℝ) - 1) by fun_prop))
  continuous_invFun := edgeDiskParameter_continuous

private theorem edgeDiskPoint_interior (t : I) : ‖(edgeDiskPoint t).val‖ < 1 ↔
    0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  change ‖EuclideanSpace.single (0 : Fin 1) (2 * (t : ℝ) - 1)‖ < 1 ↔ _
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_lt]
  constructor
  · intro ⟨h,k⟩
    constructor <;> linarith
  · intro ⟨h,k⟩
    constructor <;> linarith

private theorem edgeBarycentric_interior (t : I) :
    (∀ i, 0 < (StdSimplex.homeomorphI.symm t).weights i) ↔
      0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  let s := StdSimplex.homeomorphI.symm t
  have h₁ : s.weights 1 = (t : ℝ) := congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply t)
  have hsum : s.weights 0 + s.weights 1 = 1 := by
    have h := s.total
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  change (∀ i, 0 < s.weights i) ↔ _
  constructor
  · intro h
    refine ⟨h₁ ▸ h 1, ?_⟩
    linarith [h 0]
  · rintro ⟨h,k⟩ i
    fin_cases i
    · change 0 < s.weights 0
      linarith
    · change 0 < s.weights 1
      linarith

open private realizationDiskHomeomorph realizationDiskHomeomorph_positive realizationChart
  realizationChart_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private def orientedDiskParam (n : ℕ) : Disk n ≃ₜ Disk n := by
  by_cases h : n = 1
  · subst n
    exact edgeDiskHomeomorph.symm.trans
      (StdSimplex.homeomorphI.symm.trans (realizationDiskHomeomorph 1).symm)
  · exact Homeomorph.refl _

open private realizationDiskHomeomorph realizationDiskHomeomorph_positive realizationChart
  realizationChart_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem orientedDiskParam_interior (n : ℕ) (z : Disk n) :
    ‖(orientedDiskParam n z).val‖ < 1 ↔ ‖z.val‖ < 1 := by
  by_cases h : n = 1
  · subst n
    obtain ⟨t,rfl⟩ := edgeDiskHomeomorph.surjective z
    rw [show edgeDiskHomeomorph t = edgeDiskPoint t from rfl, edgeDiskPoint_interior]
    rw [← realizationDiskHomeomorph_positive 1 (orientedDiskParam 1 (edgeDiskPoint t))]
    rw [show realizationDiskHomeomorph 1 (orientedDiskParam 1 (edgeDiskPoint t)) =
        StdSimplex.homeomorphI.symm t by
      simp [orientedDiskParam, show edgeDiskHomeomorph.symm (edgeDiskPoint t) = t
        from edgeDiskParameter_point t]]
    exact edgeBarycentric_interior t
  · simp [orientedDiskParam, h]

/-- The adopted realization with its edge charts parametrized from the zero
face vertex to the one face vertex. Reparametrization keeps the same cells. -/
@[instance_reducible] private def orientedRealizationCW (X : SSet.{u}) :
    CWStructure (realization.obj X) :=
  @reparametrizeCW _ _ (realizationCWStructure X) orientedDiskParam orientedDiskParam_interior

namespace RealizedGraph

variable (X : SSet.{u})

local instance : CWStructure (realization.obj X) := orientedRealizationCW X

open private realizationDiskHomeomorph realizationDiskHomeomorph_positive realizationChart
  realizationChart_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem openCell_zero (x : X _⦋0⦌) :
    openCell (realization.obj X) 0 (⟨x,by simp⟩ : X.nonDegenerate 0) = {vertex x} := by
  let c : X.nonDegenerate 0 := ⟨x,by simp⟩
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact realizationChart_zero _ _
  · rintro rfl
    let z : OpenDisk 0 := ⟨0,by simp [Metric.mem_ball]⟩
    exact ⟨z, realizationChart_zero _ _⟩

private theorem vertex_mem_zeroSkeleton (x : X _⦋0⦌) :
    vertex x ∈ skeletonLT (realization.obj X) 1 :=
  mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by decide,
    mem_iUnion.mpr ⟨⟨x,by simp⟩, (openCell_zero X x).symm ▸ mem_singleton _⟩⟩⟩

private def vertexEquiv : X _⦋0⦌ ≃ GraphVertex (realization.obj X) := by
  refine Equiv.ofBijective (fun x ↦ ⟨vertex x, vertex_mem_zeroSkeleton X x⟩) ⟨?_,?_⟩
  · intro x y h
    by_contra hxy
    let a : X.nonDegenerate 0 := ⟨x,by simp⟩
    let b : X.nonDegenerate 0 := ⟨y,by simp⟩
    have hn : (⟨0,a⟩ : Σ n, Cell (realization.obj X) n) ≠ ⟨0,b⟩ :=
      fun e ↦ hxy (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp e).2 : a = b))
    have hd := CWStructure.disjoint_interiors (Set.mem_univ (⟨0,a⟩ : Σ n,
      Cell (realization.obj X) n)) (Set.mem_univ ⟨0,b⟩) hn
    have hx : vertex x ∈ openCell (realization.obj X) 0 a :=
      (openCell_zero X x).symm ▸ mem_singleton _
    have hy : vertex x ∈ openCell (realization.obj X) 0 b := by
      rw [show openCell (realization.obj X) 0 b = {vertex y} from openCell_zero X y]
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val h)
    exact disjoint_left.mp hd hx hy
  · intro y
    obtain ⟨n,hn,c,hc⟩ : ∃ (n : ℕ) (_ : n < 1) (c : Cell (realization.obj X) n),
        y.val ∈ openCell (realization.obj X) n c := by
      simpa only [skeletonLT,mem_iUnion] using y.property
    have eq : n = 0 := by omega
    subst n
    have hy := (openCell_zero X c.val ▸ hc : y.val ∈ ({vertex c.val} : Set _))
    exact ⟨c.val,Subtype.ext hy.symm⟩

@[simp] private theorem vertexEquiv_val (x : X _⦋0⦌) :
    (vertexEquiv X x).val = vertex x := rfl

open private realizationDiskHomeomorph realizationDiskHomeomorph_positive realizationChart
  realizationChart_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem edge_characteristic (a : X.nonDegenerate 1) (t : I) :
    characteristic (realization.obj X) 1 a (edgeDiskPoint t) = edgePath (SSet.Edge.mk' a.val) t := by
  have h : realizationDiskHomeomorph 1 (orientedDiskParam 1 (edgeDiskPoint t)) =
      StdSimplex.homeomorphI.symm t := by
    simp [orientedDiskParam, show edgeDiskHomeomorph.symm (edgeDiskPoint t) = t
      from edgeDiskParameter_point t]
  change realizationChart a.val (realizationDiskHomeomorph 1 (orientedDiskParam 1 (edgeDiskPoint t))) =
    edgePath (SSet.Edge.mk' a.val) t
  rw [h]
  let q := StdSimplex.homeomorphI.symm t
  change (realization.map (SSet.yonedaEquiv.symm a.val))
      (SSet.toTopSimplex.inv.app ⦋1⦌ (ULift.up q)) =
    (realization.map (SSet.yonedaEquiv.symm a.val))
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))
  rfl

private theorem graphEnds_source (a : X.nonDegenerate 1) :
    (graphEndpoints (realization.obj X)).source a = vertexEquiv X (X.δ 1 a.val) := by
  apply Subtype.ext
  exact (edge_characteristic X a 0).trans (edgePath (SSet.Edge.mk' a.val)).source

private theorem graphEnds_target (a : X.nonDegenerate 1) :
    (graphEndpoints (realization.obj X)).target a = vertexEquiv X (X.δ 0 a.val) := by
  apply Subtype.ext
  exact (edge_characteristic X a 1).trans (edgePath (SSet.Edge.mk' a.val)).target

private theorem degenerate_edge (a : X _⦋1⦌) (ha : a ∉ X.nonDegenerate 1) :
    ∃ x : X _⦋0⦌, a = X.σ 0 x := by
  obtain ⟨n,hn,f,_,x,rfl⟩ := (SSet.mem_degenerate_iff _ _).mp
    ((SSet.mem_degenerate_iff_notMem_nonDegenerate X a).mpr ha)
  have e : n = 0 := by omega
  subst n
  have hf : f = SimplexCategory.σ 0 := (SimplexCategory.eq_const_to_zero f).trans
    (SimplexCategory.eq_const_to_zero _).symm
  exact ⟨x, congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map g.op x) hf⟩

private theorem face_degenerate (x : X _⦋0⦌) :
    X.δ 1 (X.σ 0 x) = x ∧ X.δ 0 (X.σ 0 x) = x :=
  ⟨X.δ_comp_σ_succ_apply 0 x, X.δ_comp_σ_self_apply 0 x⟩

private theorem tree_edges_nondegenerate (T : Set (X _⦋1⦌))
    (hT : (simplicialEnds X).IsSpanningTree T) (a : T) : a.val ∈ X.nonDegenerate 1 := by
  by_contra h
  obtain ⟨x,hx⟩ := degenerate_edge X a.val h
  apply hT.1.1 _ a.property
  change X.δ 1 a.val = X.δ 0 a.val
  rw [hx, (face_degenerate X x).1, (face_degenerate X x).2]

open private realizationChart realizationChart_zero from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem edgePath_degenerate_apply (x : X _⦋0⦌) (t : I) :
    edgePath (SSet.Edge.mk' (X.σ 0 x)) t = vertex x := by
  let q := StdSimplex.homeomorphI.symm t
  have h := congrArg (fun F : SimplexCategory.toTop.obj ⦋1⦌ ⟶ realization.obj X ↦
    F (ULift.up q)) (simplexOperators (SimplexCategory.σ 0) x)
  refine h.symm.trans ?_
  exact realizationChart_zero _ _

private abbrev space := OneSkeleton (realization.obj X)

private def vtx (x : X _⦋0⦌) : space X :=
  vertexInOneSkeleton (vertexEquiv X x)

private theorem edge_mem (a : X _⦋1⦌) (t : I) :
    edgePath (SSet.Edge.mk' a) t ∈ skeletonLT (realization.obj X) 2 := by
  by_cases ha : a ∈ X.nonDegenerate 1
  · let c : X.nonDegenerate 1 := ⟨a,ha⟩
    rw [← edge_characteristic X c t]
    exact (diskToSkeleton (realization.obj X) CWStructure.boundary_lands 1 c (edgeDiskPoint t)).property
  · obtain ⟨x,rfl⟩ := degenerate_edge X a ha
    rw [edgePath_degenerate_apply X x t]
    exact (vtx X x).property

private def edge (a : X _⦋1⦌) :
    Path (vtx X (X.δ 1 a)) (vtx X (X.δ 0 a)) where
  toFun t := ⟨edgePath (SSet.Edge.mk' a) t, edge_mem X a t⟩
  continuous_toFun := (edgePath (SSet.Edge.mk' a)).continuous.subtype_mk _
  source' := Subtype.ext (edgePath (SSet.Edge.mk' a)).source
  target' := Subtype.ext (edgePath (SSet.Edge.mk' a)).target

private def skeletonLoop {r : X _⦋0⦌}
    (p : ∀ x, Path (vtx X r) (vtx X x)) (a : X _⦋1⦌) : Path (vtx X r) (vtx X r) :=
  (((p (X.δ 1 a)).trans (edge X a)).trans (p (X.δ 0 a)).symm)

private theorem skeletonLoop_degenerate {r : X _⦋0⦌}
    (p : ∀ x, Path (vtx X r) (vtx X x)) (x : X _⦋0⦌) :
    loopClass (skeletonLoop X p (X.σ 0 x)) = 1 := by
  let e := X.σ 0 x
  have h₁ := congrArg (vtx X) (face_degenerate X x).1
  have h₀ := congrArg (vtx X) (face_degenerate X x).2
  have h (i) (hi : X.δ i e = x) : p (X.δ i e) =
      (p x).cast rfl (congrArg (vtx X) hi) := by
    generalize X.δ i e = y at hi ⊢
    subst y
    rfl
  have he : edge X e = (Path.refl (vtx X x)).cast h₁ h₀ := by
    apply Path.ext
    funext t
    exact Subtype.ext (edgePath_degenerate_apply X x t)
  change loopClass (((p (X.δ 1 e)).trans (edge X e)).trans (p (X.δ 0 e)).symm) = 1
  rw [h 1 (face_degenerate X x).1, h 0 (face_degenerate X x).2, he,
    ← Path.cast_symm, ← Path.cast_trans, ← Path.cast_trans]
  apply pathClass_injective
  simp only [Path.cast_rfl_rfl, pathClass_loopClass, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm, pathClass_one]


private abbrev treeCells (T : Set (X _⦋1⦌)) : Set (X.nonDegenerate 1) :=
  Subtype.val ⁻¹' T

private theorem treeCells_spanning (T : Set (X _⦋1⦌))
    (hT : (simplicialEnds X).IsSpanningTree T) :
      (graphEndpoints (realization.obj X)).IsSpanningTree (treeCells X T) := by
  let E : T ≃ treeCells X T :=
    { toFun := fun a ↦ ⟨⟨a.val,tree_edges_nondegenerate X T hT a⟩,a.property⟩
      invFun := fun a ↦ ⟨a.val.val,a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact spanningTreeCongr (simplicialEnds X) (graphEndpoints (realization.obj X))
    (vertexEquiv X) E (fun a ↦ graphEnds_source X (E a).val)
    (fun a ↦ graphEnds_target X (E a).val) hT

private theorem treeCells_geometric (T : Set (X _⦋1⦌)) (z : realization.obj X)
    (hz : z ∈ graphTreeCarrier (treeCells X T)) :
    z ∈ Set.range (vertex (X := X)) ∪
      ⋃ a : T, Set.range (edgePathMap (SSet.Edge.mk' a.val)) := by
  rcases hz with hz | hz
  · obtain ⟨v,hv⟩ := (vertexEquiv X).surjective ⟨z,hz⟩
    exact Or.inl ⟨v,congrArg Subtype.val hv⟩
  · obtain ⟨c,hc,t,rfl⟩ := mem_iUnion₂.mp hz
    obtain ⟨s,hs⟩ := edgeDiskPoint_surjective (interiorInclusion 1 t)
    exact Or.inr (mem_iUnion.mpr ⟨⟨c.val,hc⟩,⟨ULift.up s,
      (edge_characteristic X c s).symm.trans (congrArg (characteristic _ _ c) hs)⟩⟩)


private theorem loopClass_in_contractible {Y : Type*} [TopologicalSpace Y]
    {r : Y} (p : Path r r) {U : Set Y} (hU : ContractibleSpace U) (h : ∀ t, p t ∈ U) :
    loopClass p = 1 := by
  let r' : U := ⟨r,p.source ▸ h 0⟩
  let q : Path r' r' :=
    { toFun := fun t ↦ ⟨p t,h t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let f : PointedMap U Y r' r := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  have : SimplyConnectedSpace U := inferInstance
  have he : loopClass q = (1 : Pi1 U r') := Subsingleton.elim _ _
  have hf : f.induced (loopClass q) = loopClass p :=
    inducedFormula _ _ _ _ f q
  rw [← hf,he,map_one]

private theorem pathConcat_apply_congr {Y : Type*} [TopologicalSpace Y]
    {a b c d e f : Y} (p₁ : Path a b) (p₂ : Path b c) (q₁ : Path d e) (q₂ : Path e f)
    (h₁ : ∀ t, p₁ t = q₁ t) (h₂ : ∀ t, p₂ t = q₂ t) (t : I) :
    (p₁.trans p₂) t = (q₁.trans q₂) t := by
  simp only [Path.trans_apply,h₁,h₂]

private theorem loop_in_set {Y : Type*} [TopologicalSpace Y] {r a b : Y}
    (p : Path r a) (q : Path r b) (e : Path a b) (U : Set Y)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) (he : ∀ t, e t ∈ U) (t : I) :
    ((p.trans e).trans q.symm) t ∈ U := by
  have ht := mem_range_self t (f := ((p.trans e).trans q.symm))
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
  rcases ht with (⟨s,hs⟩ | ⟨s,hs⟩) | ⟨s,hs⟩
  · exact hs ▸ hp s
  · exact hs ▸ he s
  · exact hs ▸ hq s

private abbrev OtherEdge (T : Set (X _⦋1⦌)) :=
  {c : X.nonDegenerate 1 // c.val ∉ T}

/-- The one-skeleton calculation on the actual realized graph. -/
private structure Basis (r : X _⦋0⦌) (T : Set (X _⦋1⦌)) where
  paths : ∀ a, Path (vtx X r) (vtx X a)
  in_tree : ∀ a t, (paths a t).val ∈ graphTreeCarrier (treeCells X T)
  trivial : ∀ a ∈ T, loopClass (skeletonLoop X paths a) = 1
  freeEquiv : FreeGroup (OtherEdge X T) ≃* Pi1 (space X) (vtx X r)
  on_generator : ∀ e, freeEquiv (FreeGroup.of e) = loopClass (skeletonLoop X paths e.val.val)

private theorem basis (r : X _⦋0⦌) (T : Set (X _⦋1⦌))
    (hT : (simplicialEnds X).IsSpanningTree T) : Nonempty (Basis X r T) := by
  let G := space X
  let : CWStructure G := skeletalCWStructure 2
  let V := OneSkeletonGraph.vertexEquiv (X := realization.obj X)
  let E := OneSkeletonGraph.edgeEquiv (X := realization.obj X)
  let U : Set (Cell G 1) := E.symm ⁻¹' treeCells X T
  have hS := treeCells_spanning X T hT
  have hU : (graphEndpoints G).IsSpanningTree U :=
    ⟨(OneSkeletonGraph.forest_iff U).mpr hS.1,
      (OneSkeletonGraph.supportIso U).connected_iff.mpr hS.2⟩
  let root : GraphVertex G := V.symm (vertexEquiv X r)
  obtain ⟨p,F,hp,hF⟩ := chosenTreeBasis oneSkeleton_isGraph U hU root
  let p' (a : X _⦋0⦌) : Path (vtx X r) (vtx X a) := p (V.symm (vertexEquiv X a))
  have hpath (a : X _⦋0⦌) (t : I) : (p' a t).val ∈ graphTreeCarrier (treeCells X T) :=
    (OneSkeletonGraph.carrier_iff U _).mp (hp _ t)
  let E' : OtherEdge X T ≃ {c : Cell G 1 // c ∉ U} :=
    OneSkeletonGraph.complementEquiv U
  have source (c : X.nonDegenerate 1) :
      (graphEndpoints G).source (E c) = V.symm (vertexEquiv X (X.δ 1 c.val)) :=
    V.injective (graphEnds_source X c)
  have target (c : X.nonDegenerate 1) :
      (graphEndpoints G).target (E c) = V.symm (vertexEquiv X (X.δ 0 c.val)) :=
    V.injective (graphEnds_target X c)
  have edgeVal (c : X.nonDegenerate 1) (t : I) :
      graphEdgePath (E c) t = edge X c.val t :=
    Subtype.ext (edge_characteristic X c t)
  have loopEq (c : X.nonDegenerate 1) :
      ((p ((graphEndpoints G).source (E c))).trans (graphEdgePath (E c))).trans
          (p ((graphEndpoints G).target (E c))).symm =
        skeletonLoop X p' c.val := by
    have h₁ (t : I) : p ((graphEndpoints G).source (E c)) t = p' (X.δ 1 c.val) t := by
      exact congrArg (fun a : GraphVertex G ↦ p a t) (source c)
    have h₀ (t : I) : p ((graphEndpoints G).target (E c)) t = p' (X.δ 0 c.val) t := by
      exact congrArg (fun a : GraphVertex G ↦ p a t) (target c)
    apply Path.ext
    funext t
    exact pathConcat_apply_congr _ _ _ _ (pathConcat_apply_congr _ _ _ _ h₁ (edgeVal c))
      (fun s ↦ h₀ _) t

  refine ⟨⟨p',hpath,?_,(FreeGroup.freeGroupCongr E').trans F,?_⟩⟩
  · intro a ha
    let c : X.nonDegenerate 1 := ⟨a,tree_edges_nondegenerate X T hT ⟨a,ha⟩⟩
    rw [← show c.val = a from rfl, ← loopEq c]
    apply loopClass_in_contractible _ (treeContractibility U hU)
    exact loop_in_set _ _ _ _ (hp _) (hp _) (graphEdgePath_mem_tree (show E c ∈ U from ha))
  · intro c
    change F (FreeGroup.of (E' c)) = _
    rw [hF]
    exact congrArg loopClass (loopEq c.val)


private abbrev treeSpace (T : Set (X _⦋1⦌)) : Set (space X) :=
  Subtype.val ⁻¹' graphTreeCarrier (treeCells X T)

private theorem treeSpace_contractible (T : Set (X _⦋1⦌))
    (hT : (simplicialEnds X).IsSpanningTree T) : ContractibleSpace (treeSpace X T) := by
  let G := space X
  let : CWStructure G := skeletalCWStructure 2
  let U : Set (Cell G 1) := OneSkeletonGraph.edgeEquiv.symm ⁻¹' treeCells X T
  have hS := treeCells_spanning X T hT
  have hU : (graphEndpoints G).IsSpanningTree U :=
    ⟨(OneSkeletonGraph.forest_iff U).mpr hS.1,
      (OneSkeletonGraph.supportIso U).connected_iff.mpr hS.2⟩
  have h : graphTreeCarrier U = treeSpace X T :=
    Set.ext (OneSkeletonGraph.carrier_iff U)
  exact h ▸ treeContractibility U hU

private theorem vertex_in_treeSpace (T : Set (X _⦋1⦌)) (a : X _⦋0⦌) :
    vtx X a ∈ treeSpace X T := Or.inl (vertexEquiv X a).property

private theorem edge_in_treeSpace (T : Set (X _⦋1⦌)) (a : X _⦋1⦌)
    (hT : (simplicialEnds X).IsSpanningTree T) (ha : a ∈ T) (t : I) :
    edge X a t ∈ treeSpace X T := by
  let c : X.nonDegenerate 1 := ⟨a,tree_edges_nondegenerate X T hT ⟨a,ha⟩⟩
  change edgePath (SSet.Edge.mk' c.val) t ∈ graphTreeCarrier (treeCells X T)
  rw [← edge_characteristic X c t]
  exact graphEdgePath_mem_tree (show c ∈ treeCells X T from ha) t

private theorem tree_paths_same_class {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (p q : Path a b) {U : Set Y} (hU : ContractibleSpace U)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have hmem (t : I) : p.trans q.symm t ∈ U := by
    rw [Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  have eq := congrArg pathClass (loopClass_in_contractible _ hU hmem)
  simp only [pathClass_loopClass, pathClass_one, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at eq
  let P := Path.Homotopic.Quotient.mk p
  let Q := Path.Homotopic.Quotient.mk q
  calc
    P = P.trans (Q.symm.trans Q) := by
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    _ = (P.trans Q.symm).trans Q := (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    _ = Q := by rw [show P.trans Q.symm = .refl _ from eq, Path.Homotopic.Quotient.refl_trans]


private theorem space_cases (y : space X) :
    (∃ a, y = vtx X a) ∨ (∃ a t, y = edge X a t) := by
  obtain ⟨n,hn,c,t,ht⟩ : ∃ (n : ℕ) (_ : n < 2) (c : Cell (realization.obj X) n),
      ∃ t : OpenDisk n, interiorMap (realization.obj X) n c t = y.val := by
    simpa only [skeletonLT,mem_iUnion,openCell,mem_range] using y.property
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · left
    have h : y.val ∈ openCell (realization.obj X) 0 c := ⟨t,ht⟩
    have hy := openCell_zero X c.val ▸ h
    exact ⟨c.val,Subtype.ext hy⟩
  · right
    obtain ⟨s,hs⟩ := edgeDiskPoint_surjective (interiorInclusion 1 t)
    refine ⟨c.val,s,Subtype.ext ?_⟩
    change y.val = edgePath (SSet.Edge.mk' c.val) s
    rw [← edge_characteristic X c s, hs]
    exact ht.symm

private theorem space_pathConnected {r : X _⦋0⦌} {T : Set (X _⦋1⦌)} (B : Basis X r T) :
    PathConnectedSpace (space X) := by
  refine pathConnectedSpace_iff_eq.mpr ⟨vtx X r,Set.eq_univ_of_forall ?_⟩
  intro y
  rcases space_cases X y with ⟨a,rfl⟩ | ⟨a,t,rfl⟩
  · exact ⟨B.paths a⟩
  · let p := edge X a
    let q : Path (vtx X (X.δ 1 a)) (p t) := (p.truncate 0 t).cast
      (by rw [min_eq_left t.property.1]; exact p.extend_zero.symm)
      (p.extend_extends' t).symm
    exact ⟨(B.paths (X.δ 1 a)).trans q⟩

private theorem edge_natural {Y : SSet.{u}} (f : X ⟶ Y) (a : X _⦋1⦌) (t : I) :
    realization.map f (edgePath (SSet.Edge.mk' a) t) =
      edgePath (SSet.Edge.mk' (f.app _ a)) t := by
  change realization.map f (realization.map (SSet.yonedaEquiv.symm a) _) =
    realization.map (SSet.yonedaEquiv.symm (f.app _ a)) _
  rw [← TopCat.comp_app, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]

private def oneSkeletonMap {Y : SSet.{u}} (f : X ⟶ Y) : C(space X, space Y) := by
  let F := (realization.map f).hom
  have h (y : space X) : F y.val ∈ skeletonLT (realization.obj Y) 2 := by
    rcases space_cases X y with ⟨a,rfl⟩ | ⟨a,t,rfl⟩
    · change realization.map f (vertex a) ∈ _
      rw [vertexNaturality]
      exact (vtx Y (f.app _ a)).property
    · change realization.map f (edgePath (SSet.Edge.mk' a) t) ∈ _
      rw [edge_natural X f]
      exact edge_mem Y (f.app _ a) t
  exact ⟨fun y ↦ ⟨F y.val,h y⟩, (F.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem oneSkeletonMap_vtx {Y : SSet.{u}} (f : X ⟶ Y) (a : X _⦋0⦌) :
    oneSkeletonMap X f (vtx X a) = vtx Y (f.app _ a) :=
  Subtype.ext (vertexNaturality f a)

private theorem oneSkeletonMap_edge {Y : SSet.{u}} (f : X ⟶ Y) (a : X _⦋1⦌) (t : I) :
    oneSkeletonMap X f (edge X a t) = edge Y (f.app _ a) t :=
  Subtype.ext (edge_natural X f a t)


section StandardTriangle

private abbrev triangleSimplex := (Δ[2] : SSet.{u})

private def triV : Fin 3 ≃ triangleSimplex _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm

private def triE (i : Fin 3) : triangleSimplex _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)

private theorem triE_source (i : Fin 3) : triangleSimplex.δ 1 (triE i) =
    triV ((SimplexCategory.δ i).toOrderHom 0) := by
  apply SSet.stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

private theorem triE_target (i : Fin 3) : triangleSimplex.δ 0 (triE i) =
    triV ((SimplexCategory.δ i).toOrderHom 1) := by
  apply SSet.stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

private theorem triE_nondegenerate (i : Fin 3) : triE i ∈ triangleSimplex.nonDegenerate 1 := by
  apply (SSet.stdSimplex.mem_nonDegenerate_iff_mono _).mpr
  rw [triE, Equiv.apply_symm_apply]
  infer_instance

private theorem triE_surjective (c : triangleSimplex.nonDegenerate 1) :
    ∃ i : Fin 3, c.val = triE i := by
  let f := SSet.stdSimplex.objEquiv c.val
  have h : StrictMono f.toOrderHom :=
    (SSet.stdSimplex.mem_nonDegenerate_iff_strictMono c.val).mp c.property
  have hlt : f.toOrderHom 0 < f.toOrderHom 1 := h (by decide)
  have hcases : (f.toOrderHom 0 = 0 ∧ f.toOrderHom 1 = 1) ∨
      (f.toOrderHom 0 = 0 ∧ f.toOrderHom 1 = 2) ∨
      (f.toOrderHom 0 = 1 ∧ f.toOrderHom 1 = 2) := by
    change f.toOrderHom 0 < f.toOrderHom 1 at hlt
    have t (x y : Fin 3) (h : x < y) : (x = 0 ∧ y = 1) ∨
        (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) := by
      fin_cases x <;> fin_cases y <;> omega
    exact t _ _ hlt
  have eq (i : Fin 3) (h₀ : f.toOrderHom 0 = (SimplexCategory.δ i).toOrderHom 0)
      (h₁ : f.toOrderHom 1 = (SimplexCategory.δ i).toOrderHom 1) : c.val = triE i := by
    apply SSet.stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext_one_left _ _ h₀ h₁
  rcases hcases with h | h | h
  · exact ⟨2,eq 2 h.1 h.2⟩
  · exact ⟨1,eq 1 h.1 h.2⟩
  · exact ⟨0,eq 0 h.1 h.2⟩

private def triTree : Set (triangleSimplex _⦋1⦌) := {triE 0,triE 2}

private theorem triE_injective : Function.Injective triE.{u} := by
  intro i j h
  have heq := congrArg SSet.stdSimplex.objEquiv h
  change SimplexCategory.δ i = SimplexCategory.δ j at heq
  exact SimplexCategory.δ_injective heq

private theorem triTree_spanning : (simplicialEnds triangleSimplex).IsSpanningTree triTree := by
  let d := simplicialEnds triangleSimplex
  have h0 : d.source (triE 0) = triV 1 := triE_source 0
  have h1 : d.target (triE 0) = triV 2 := triE_target 0
  have h2 : d.source (triE 2) = triV 0 := triE_source 2
  have h3 : d.target (triE 2) = triV 1 := triE_target 2
  let iso : SimpleGraph.starGraph (1 : Fin 3) ≃g d.support triTree :=
    { toEquiv := triV
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [SimpleGraph.starGraph_adj, EdgeEndpoints.support, triTree, h0,h1,h2,h3,
            triV.injective.eq_iff] }
  refine ⟨⟨?_,?_,iso.isAcyclic_iff.mp (SimpleGraph.isAcyclic_starGraph _)⟩,
    iso.connected_iff.mp (SimpleGraph.connected_starGraph _)⟩
  · intro a ha
    rcases show a = triE 0 ∨ a = triE 2 by simpa [triTree] using ha with rfl | rfl
    · change d.source (triE 0) ≠ d.target (triE 0)
      rw [h0,h1]
      exact fun e ↦ (by decide : (1 : Fin 3) ≠ 2) (triV.injective e)
    · change d.source (triE 2) ≠ d.target (triE 2)
      rw [h2,h3]
      exact fun e ↦ (by decide : (0 : Fin 3) ≠ 1) (triV.injective e)
  · intro a ha b hb h
    rcases show a = triE 0 ∨ a = triE 2 by simpa [triTree] using ha with rfl | rfl <;>
      rcases show b = triE 0 ∨ b = triE 2 by simpa [triTree] using hb with rfl | rfl
    · rfl
    · exfalso
      change d.ends (triE 0) = d.ends (triE 2) at h
      simp [EdgeEndpoints.ends, h0,h1,h2,h3,triV.injective.eq_iff] at h
    · exfalso
      change d.ends (triE 2) = d.ends (triE 0) at h
      simp [EdgeEndpoints.ends, h0,h1,h2,h3,triV.injective.eq_iff] at h
    · rfl

private def triOtherEdge : OtherEdge triangleSimplex triTree :=
  ⟨⟨triE 1,triE_nondegenerate 1⟩, by
    simp only [triTree,Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    constructor <;> intro h
    · exact (by decide : (1 : Fin 3) ≠ 0) (triE_injective h)
    · exact (by decide : (1 : Fin 3) ≠ 2) (triE_injective h)⟩

private theorem triOtherEdge_unique (a : OtherEdge triangleSimplex triTree) : a = triOtherEdge := by
  obtain ⟨i,he⟩ := triE_surjective a.val
  fin_cases i
  · exact False.elim (a.property (by simp [triTree,he]))
  · exact Subtype.ext (Subtype.ext he)
  · exact False.elim (a.property (by simp [triTree,he]))

private def triPath (i : Fin 3) :
    Path (vtx triangleSimplex (triV ((SimplexCategory.δ i).toOrderHom 0)))
      (vtx triangleSimplex (triV ((SimplexCategory.δ i).toOrderHom 1))) :=
  (edge triangleSimplex (triE i)).cast
    (congrArg (vtx triangleSimplex) (triE_source i).symm)
    (congrArg (vtx triangleSimplex) (triE_target i).symm)

private abbrev tri01 : Path (vtx triangleSimplex (triV 0)) (vtx triangleSimplex (triV 1)) :=
  triPath 2

private abbrev tri12 : Path (vtx triangleSimplex (triV 1)) (vtx triangleSimplex (triV 2)) :=
  triPath 0

private abbrev tri02 : Path (vtx triangleSimplex (triV 0)) (vtx triangleSimplex (triV 2)) :=
  triPath 1

private def triLoop :
    Path (vtx triangleSimplex (triV 0)) (vtx triangleSimplex (triV 0)) :=
  (tri01.trans tri12).trans tri02.symm

private theorem triLoop_zpowers (g : Pi1 (space triangleSimplex.{u}) (vtx triangleSimplex (triV 0))) :
    g ∈ Subgroup.zpowers (loopClass triLoop) := by
  obtain ⟨B⟩ := basis triangleSimplex (triV 0) triTree triTree_spanning
  let U := treeSpace triangleSimplex triTree
  have hc := treeSpace_contractible triangleSimplex triTree triTree_spanning
  have h01 (t : I) : tri01.{u} t ∈ U :=
    edge_in_treeSpace triangleSimplex triTree _ triTree_spanning (by simp [triTree]) t
  have h12 (t : I) : tri12.{u} t ∈ U :=
    edge_in_treeSpace triangleSimplex triTree _ triTree_spanning (by simp [triTree]) t
  have h02 (t : I) : (tri01.trans tri12) t ∈ U := by
    rw [Path.trans_apply]
    split_ifs
    · exact h01 _
    · exact h12 _
  have hstart : Path.Homotopic.Quotient.mk (B.paths (triV 0)) = .refl _ :=
    tree_paths_same_class _ (Path.refl _) hc (B.in_tree _) (fun _ ↦ vertex_in_treeSpace _ _ _)
  have hend : Path.Homotopic.Quotient.mk (B.paths (triV 2)) =
      Path.Homotopic.Quotient.mk (tri01.trans tri12) :=
    tree_paths_same_class _ _ hc (B.in_tree _) h02
  have hl : B.freeEquiv (FreeGroup.of triOtherEdge) = (loopClass triLoop)⁻¹ := by
    rw [B.on_generator]
    have h : skeletonLoop triangleSimplex B.paths (triE 1) =
        ((B.paths (triV 0)).trans tri02).trans (B.paths (triV 2)).symm := by
      apply Path.ext
      funext t
      exact pathConcat_apply_congr _ _ _ _ (pathConcat_apply_congr _ _ _ _
        (fun s ↦ congrArg (fun a ↦ B.paths a s) (triE_source (1 : Fin 3))) (fun _ ↦ rfl))
        (fun s ↦ congrArg (fun a ↦ B.paths a (unitInterval.symm s)) (triE_target (1 : Fin 3))) t
    change loopClass (skeletonLoop triangleSimplex B.paths (triE 1)) = _
    rw [h]
    apply pathClass_injective
    simp only [pathClass_inv,pathClass_loopClass]
    rw [← Path.Homotopic.Quotient.mk_symm]
    unfold triLoop
    rw [Path.trans_symm, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hstart, hend, Path.Homotopic.Quotient.refl_trans]
  have hout (w : FreeGroup (OtherEdge triangleSimplex triTree)) : B.freeEquiv w ∈
      Subgroup.zpowers (loopClass triLoop) := by
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact Subgroup.one_mem _
    | of a =>
      rw [triOtherEdge_unique a,hl]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    | inv_of a =>
      rw [triOtherEdge_unique a,map_inv,hl,inv_inv]
      exact Subgroup.mem_zpowers _
    | mul a b ha hb =>
      rw [map_mul]
      exact Subgroup.mul_mem _ ha hb
  obtain ⟨w,rfl⟩ := B.freeEquiv.surjective g
  exact hout w


open private standardSimplex_boundary_range realizationDiskHomeomorph realizationDiskHomeomorph_positive
  realizationChart realizationChart_zero standardSimplex_chart realizationChart_naturality from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem triBoundary_mem (z : Sphere 2) :
    (SimplexCategory.toTopHomeo.{u} ⦋2⦌).symm
        (realizationDiskHomeomorph 2 (boundaryInclusion 2 z)) ∈
      skeletonLT (realization.obj triangleSimplex) 2 := by
  let H := SimplexCategory.toTopHomeo.{u} ⦋2⦌
  let x := realizationDiskHomeomorph 2 (boundaryInclusion 2 z)
  have hx : ¬ (∀ i, 0 < x.weights i) := by
    intro hx
    have h := (realizationDiskHomeomorph_positive 2 (boundaryInclusion 2 z)).mp hx
    change ‖z.val‖ < 1 at h
    have e : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    simp [e] at h
  have hr : x ∈ range (H ∘ realization.map (∂Δ[2] : triangleSimplex.Subcomplex).ι) :=
    (standardSimplex_boundary_range 2).symm ▸ hx
  have hB : (∂Δ[2] : triangleSimplex.Subcomplex) ≤ triangleSimplex.skeleton 2 := by
    rw [SSet.boundary_eq_iSup]
    apply iSup_le
    intro i
    rw [SSet.stdSimplex.face_singleton_compl]
    exact triangleSimplex.ofSimplex_le_skeleton _ (by decide)
  obtain ⟨v,hv⟩ := hr
  rw [@reparametrized_skeletonLT _ _ (realizationCWStructure triangleSimplex)
    orientedDiskParam orientedDiskParam_interior 2, ← realizationSkeletonRange]
  refine ⟨realization.map (SSet.Subcomplex.homOfLE hB) v, ?_⟩
  apply H.injective
  rw [H.apply_symm_apply]
  rw [← TopCat.comp_app, ← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
  exact hv

open private realizationDiskHomeomorph from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private def triBoundary : C(Sphere 2, space triangleSimplex.{u}) :=
  ⟨fun z ↦ ⟨(SimplexCategory.toTopHomeo.{u} ⦋2⦌).symm
      (realizationDiskHomeomorph 2 (boundaryInclusion 2 z)),triBoundary_mem z⟩,
    ((SimplexCategory.toTopHomeo.{u} ⦋2⦌).symm.continuous.comp
      ((realizationDiskHomeomorph 2).continuous.comp (continuous_subtype_val.subtype_mk _)))
      |>.subtype_mk _⟩

open private realizationDiskHomeomorph realizationDiskHomeomorph_positive from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private def triBoundaryBase : Sphere 2 := by
  let z := (realizationDiskHomeomorph 2).symm (StdSimplex.single 0)
  refine ⟨z.val, DiskFamily.onBoundary z ?_⟩
  intro h
  have hp := (realizationDiskHomeomorph_positive 2 z).mpr h
  change ∀ i, 0 < (realizationDiskHomeomorph 2 z).weights i at hp
  have h₁ := hp 1
  change 0 < (realizationDiskHomeomorph 2 ((realizationDiskHomeomorph 2).symm
    (StdSimplex.single 0))).weights 1 at h₁
  simp at h₁

open private realizationDiskHomeomorph realizationChart_zero standardSimplex_chart from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem triBoundary_point :
    triBoundary.{u} triBoundaryBase = vtx triangleSimplex (triV 0) := by
  apply Subtype.ext
  change (SimplexCategory.toTopHomeo.{u} ⦋2⦌).symm
    (realizationDiskHomeomorph 2 ((realizationDiskHomeomorph 2).symm (StdSimplex.single 0))) =
    vertex (triV 0)
  apply (SimplexCategory.toTopHomeo.{u} ⦋2⦌).injective
  rw [← realizationChart_zero _ (default : SimplexPoint ⦋0⦌), Homeomorph.apply_symm_apply,
    standardSimplex_chart]
  rw [Subsingleton.elim (default : SimplexPoint ⦋0⦌) (StdSimplex.single 0), StdSimplex.map_single,
    (realizationDiskHomeomorph 2).apply_symm_apply]
  rfl

open private realizationDiskHomeomorph realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem triBoundary_attach (a : X.nonDegenerate 2) (z : Sphere 2) :
    attachingMap (X := realization.obj X) 2 a z =
      oneSkeletonMap triangleSimplex (SSet.yonedaEquiv.symm a.val) (triBoundary.{u} z) := by
  apply Subtype.ext
  change realizationChart a.val (realizationDiskHomeomorph 2
    (orientedDiskParam 2 (boundaryInclusion 2 z))) =
      realization.map (SSet.yonedaEquiv.symm a.val)
        ((SimplexCategory.toTopHomeo.{u} ⦋2⦌).symm
          (realizationDiskHomeomorph 2 (boundaryInclusion 2 z)))
  simp [orientedDiskParam]
  rfl


private def rootedLoop {Y : Type*} [TopologicalSpace Y] {r a b : Y}
    (p : Path r a) (q : Path r b) (e : Path a b) : Path r r :=
  (p.trans e).trans q.symm

private theorem rootedLoop_triangle {Y : Type*} [TopologicalSpace Y] {r a b c : Y}
    (p : Path r a) (q : Path r b) (s : Path r c)
    (e : Path a b) (f : Path b c) (g : Path a c) :
    loopClass (rootedLoop p q e) * loopClass (rootedLoop q s f) *
        (loopClass (rootedLoop p s g))⁻¹ =
      loopClass (rootedLoop p p (((e.trans f).trans g.symm))) := by
  apply pathClass_injective
  let P := Path.Homotopic.Quotient.mk p
  let Q := Path.Homotopic.Quotient.mk q
  let S := Path.Homotopic.Quotient.mk s
  let E := Path.Homotopic.Quotient.mk e
  let F := Path.Homotopic.Quotient.mk f
  let G := Path.Homotopic.Quotient.mk g
  change ((((P.trans E).trans Q.symm).trans ((Q.trans F).trans S.symm)).trans
      (Path.Homotopic.Quotient.mk ((p.trans g).trans s.symm).symm)) =
    (P.trans ((E.trans F).trans G.symm)).trans P.symm
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc Q.symm Q, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc S.symm S, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

set_option maxHeartbeats 850000 in
private theorem fitting_triangle (f : triangleSimplex.{u} ⟶ X) {r : X _⦋0⦌}
    (p : ∀ a, Path (vtx X r) (vtx X a)) :
    let F := oneSkeletonMap triangleSimplex f
    ∃ d : Path (vtx X r) (F (vtx triangleSimplex (triV 0))),
      changeBasepoint d ((Skeleton.pointed F (vtx triangleSimplex (triV 0))).induced
        (loopClass triLoop)) =
        loopClass (skeletonLoop X p (f.app _ (triE 2))) *
          loopClass (skeletonLoop X p (f.app _ (triE 0))) *
          (loopClass (skeletonLoop X p (f.app _ (triE 1))))⁻¹ := by
  let F := oneSkeletonMap triangleSimplex f
  let P (i : Fin 3) : Path (vtx X r) (F (vtx triangleSimplex (triV i))) :=
    (p (f.app _ (triV i))).cast rfl (oneSkeletonMap_vtx triangleSimplex f (triV i))
  refine ⟨P 0,?_⟩
  have hside (i : Fin 3) :
      rootedLoop (P ((SimplexCategory.δ i).toOrderHom 0))
          (P ((SimplexCategory.δ i).toOrderHom 1)) ((triPath i).map F.continuous) =
        skeletonLoop X p (f.app _ (triE i)) := by
    let lo := (SimplexCategory.δ i).toOrderHom 0
    let hi := (SimplexCategory.δ i).toOrderHom 1
    let j := f.app (op ⦋1⦌) (triE i)
    let E : Path (F (vtx triangleSimplex (triV lo))) (F (vtx triangleSimplex (triV hi))) :=
      (triPath i).map F.continuous
    let A := P lo
    let B := P hi
    let a := p (X.δ 1 j)
    let b := p (X.δ 0 j)
    let e := edge X j
    have eqSrc : f.app (op ⦋0⦌) (triV lo) = X.δ 1 j :=
      (congrArg (f.app (op ⦋0⦌)) (triE_source i)).symm.trans
        (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) (triE i))
    have eqTgt : f.app (op ⦋0⦌) (triV hi) = X.δ 0 j :=
      (congrArg (f.app (op ⦋0⦌)) (triE_target i)).symm.trans
        (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) (triE i))
    have ha (t : I) : A t = a t := congrArg (fun j : X _⦋0⦌ ↦ p j t) eqSrc
    have hb (t : I) : B.symm t = b.symm t :=
      congrArg (fun j : X _⦋0⦌ ↦ p j (unitInterval.symm t)) eqTgt
    have he (t : I) : E t = e t := oneSkeletonMap_edge triangleSimplex f (triE i) t
    have h₁ := pathConcat_apply_congr A E a e ha he
    exact Path.ext (funext (pathConcat_apply_congr (A.trans E) B.symm (a.trans e) b.symm h₁ hb))
  let a : Path (F (vtx triangleSimplex (triV 0))) (F (vtx triangleSimplex (triV 1))) :=
    tri01.map F.continuous
  let b : Path (F (vtx triangleSimplex (triV 1))) (F (vtx triangleSimplex (triV 2))) :=
    tri12.map F.continuous
  let c : Path (F (vtx triangleSimplex (triV 0))) (F (vtx triangleSimplex (triV 2))) :=
    tri02.map F.continuous
  have h₂ : rootedLoop (P 0) (P 1) a = skeletonLoop X p (f.app _ (triE 2)) := hside 2
  have h₀ : rootedLoop (P 1) (P 2) b = skeletonLoop X p (f.app _ (triE 0)) := hside 0
  have h₁ : rootedLoop (P 0) (P 2) c = skeletonLoop X p (f.app _ (triE 1)) := hside 1
  rw [← h₂, ← h₀, ← h₁, rootedLoop_triangle]
  rw [inducedFormula]
  apply pathClass_injective
  rw [changeBasepoint_pathClass]
  change Path.Homotopic.Quotient.mk
      (rootedLoop (P 0) (P 0) (triLoop.map F.continuous)) =
    Path.Homotopic.Quotient.mk (rootedLoop (P 0) (P 0) ((a.trans b).trans c.symm))
  have eq : triLoop.map F.continuous = (a.trans b).trans c.symm := by
    unfold triLoop
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rw [eq]


end StandardTriangle


private def graphHom {r : X _⦋0⦌} {T : Set (X _⦋1⦌)} (B : Basis X r T) :
    FreeGroup (X _⦋1⦌) →* Pi1 (space X) (vtx X r) :=
  FreeGroup.lift (fun a ↦ (loopClass (skeletonLoop X B.paths a))⁻¹)

private theorem graphHom_surjective_ker {r : X _⦋0⦌} {T : Set (X _⦋1⦌)} (B : Basis X r T) :
    Function.Surjective (graphHom X B) ∧
      (graphHom X B).ker = Subgroup.normalClosure (FreeGroup.of '' deadEdges X T) := by
  classical
  let U := deadEdges X T
  let e : (↥(Uᶜ : Set (X _⦋1⦌))) ≃ OtherEdge X T :=
    { toFun := fun a ↦ ⟨⟨a.val,fun h ↦ a.property (Or.inr h)⟩,fun h ↦ a.property (Or.inl h)⟩
      invFun := fun a ↦ ⟨a.val.val,fun h ↦ h.elim a.property a.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let E := (FreeGroup.freeGroupCongr e).trans ((invertFreeGenerators _).trans B.freeEquiv)
  have hF : graphHom X B = E.toMonoidHom.comp (eraseGenerators U) := by
    apply FreeGroup.ext_hom
    intro a
    change FreeGroup.lift _ (FreeGroup.of a) = E (eraseGenerators U (FreeGroup.of a))
    rw [FreeGroup.lift_apply_of,eraseGenerators_of]
    by_cases ha : a ∈ U
    · rw [dite_eq_left ha,map_one]
      change a ∈ T ∨ a ∈ X.degenerate 1 at ha
      rcases ha with h | h
      · simp [B.trivial a h]
      · obtain ⟨v,rfl⟩ := degenerate_edge X a
          ((SSet.mem_degenerate_iff_notMem_nonDegenerate X a).mp h)
        simp [skeletonLoop_degenerate]
    · rw [dite_eq_right ha]
      change (loopClass (skeletonLoop X B.paths a))⁻¹ =
        B.freeEquiv (invertFreeGenerators _ (FreeGroup.of (e ⟨a,ha⟩)))
      rw [invertFreeGenerators_of,map_inv,B.on_generator]
      rfl
  obtain ⟨hs,hk⟩ := eraseGenerators_surjective_ker U
  rw [hF]
  refine ⟨E.surjective.comp hs,?_⟩
  change _ = Subgroup.normalClosure (FreeGroup.of '' U)
  rw [← hk]
  ext a
  change E (eraseGenerators U a) = 1 ↔ eraseGenerators U a = 1
  rw [← E.map_one,E.injective.eq_iff]

open P202.Attachments P202.Topology.PartialSkeletonAttachment in
private theorem oneSkeleton_surjective_ker {Y : Type u} [TopologicalSpace Y] [CWStructure Y]
    [PathConnectedSpace (OneSkeleton Y)] (r : OneSkeleton Y) (z : Sphere 2)
    (d : ∀ c : Cell Y 2, Path r (P202.Cellular.attachingMap 2 c z)) :
    let i : PointedMap (OneSkeleton Y) Y r r.val := Skeleton.pointed (Skeleton.ambient 2) r
    Function.Surjective i.induced ∧
      i.induced.ker = Subgroup.normalClosure (⋃ c, Set.range
        (DiskAttachment.attachingHom (P202.Cellular.attachingMap 2 c) z (d c))) := by
  let n := fun _ : Cell Y 2 ↦ 2
  let a := P202.Cellular.attachingMap (X := Y) 2
  let i := inclusion n a
  let W := Skeleton.attachmentHomeomorph (X := Y) 2
  let r' := skeletonStep 2 r
  obtain ⟨E,hE⟩ := attachedDiskFamily n (fun _ ↦ le_rfl) a r (fun _ ↦ z) d
  let H := pointedHomeomorphEquiv W (i r) r' rfl
  let A := MulEquiv.ofBijective _ (Skeleton.ambient_twoSkeleton_bijective r')
  let P := Skeleton.pointed (Skeleton.ambient 2) r
  apply P202.Topology.surjectiveAndKernelOfQuotientEquiv _ P.induced (E.trans (H.trans A))
  intro b
  change A (H (E (QuotientGroup.mk b))) = _
  rw [hE]
  let f := Skeleton.pointed i r
  let g := Skeleton.pointed (⟨W,W.continuous⟩ : C(_,_)) (i r)
  let h := Skeleton.pointed (Skeleton.ambient 3) r'
  exact DFunLike.congr_fun ((induced_comp (g.comp f) h).trans
    (congrArg h.induced.comp (induced_comp f g))) b |>.symm

private def ambientPaths {r : X _⦋0⦌} {T : Set (X _⦋1⦌)} (B : Basis X r T) :
    ∀ a, Path (vertex r) (vertex a) :=
  fun a ↦ (B.paths a).map continuous_subtype_val

private theorem ambientPaths_in_tree {r : X _⦋0⦌} {T : Set (X _⦋1⦌)} (B : Basis X r T)
    (a : X _⦋0⦌) (t : I) :
    ambientPaths X B a t ∈ Set.range (vertex (X := X)) ∪
      ⋃ f : T, Set.range (edgePathMap (SSet.Edge.mk' f.val)) :=
  treeCells_geometric X T _ (B.in_tree a t)

private theorem ambientEdgeFormula {r : X _⦋0⦌} {T : Set (X _⦋1⦌)} (B : Basis X r T)
    (a : X _⦋1⦌) :
    (Skeleton.pointed (Skeleton.ambient 2) (vtx X r)).induced
      (loopClass (skeletonLoop X B.paths a)) =
        MulOpposite.op (simplexEdgeLoop (ambientPaths X B) a) := by
  rw [inducedFormula]
  change loopClass (((skeletonLoop X B.paths a).map continuous_subtype_val).cast rfl rfl) =
    loopClass (((ambientPaths X B (X.δ 1 a)).trans (edgePath (SSet.Edge.mk' a))).trans
      (ambientPaths X B (X.δ 0 a)).symm)
  rw [Path.cast_rfl_rfl]
  unfold skeletonLoop
  rw [Path.map_trans,Path.map_trans,← Path.map_symm]
  rfl

private theorem boundaryWord_induced_cast {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (z : A) {x y : B} (e : y = f z) (p : Path x (f z))
    (b : Pi1 A z) :
    changeBasepoint (p.cast rfl e) ((PointedMap.mk f e.symm).induced b) =
      changeBasepoint p ((Skeleton.pointed f z).induced b) := by
  subst y
  rfl

set_option maxHeartbeats 850000 in
private theorem full_graph_kernel {r : X _⦋0⦌} {T : Set (X _⦋1⦌)} (B : Basis X r T) :
    let i := Skeleton.pointed (Skeleton.ambient 2) (vtx X r)
    Function.Surjective i.induced ∧ i.induced.ker = Subgroup.normalClosure
      (graphHom X B '' Set.range (simplexTriangleWord X)) := by
  let : PathConnectedSpace (space X) := space_pathConnected X B
  let i := Skeleton.pointed (Skeleton.ambient 2) (vtx X r)
  let P (a : X.nonDegenerate 2) := SSet.yonedaEquiv.symm a.val
  let F (a : X.nonDegenerate 2) := oneSkeletonMap triangleSimplex (P a)
  let y := vtx triangleSimplex (triV 0)
  let b (a : X.nonDegenerate 2) := P202.Cellular.attachingMap (X := realization.obj X) 2 a
  let z := triBoundaryBase
  have he (a : X.nonDegenerate 2) : b a z = F a y :=
    (triBoundary_attach X a z).trans (congrArg (F a) triBoundary_point)
  let t (a : X.nonDegenerate 2) := (fitting_triangle X (P a) B.paths).choose
  let d (a : X.nonDegenerate 2) : Path (vtx X r) (b a z) :=
    (t a).cast rfl (he a)
  obtain ⟨hs,hk⟩ := oneSkeleton_surjective_ker (Y := realization.obj X) (vtx X r) z d
  let N := Subgroup.normalClosure (graphHom X B '' Set.range (simplexTriangleWord X))
  change Function.Surjective i.induced ∧ i.induced.ker = N
  refine ⟨hs,le_antisymm ?_ ?_⟩
  · change i.induced.ker = _ at hk
    rw [hk]
    apply Subgroup.normalClosure_le_normal
    intro g hg
    obtain ⟨a,s,rfl⟩ := by simpa only [Set.mem_iUnion,Set.mem_range] using hg
    let A : PointedMap (Sphere 2) (space triangleSimplex) z y :=
      ⟨triBoundary,triBoundary_point⟩
    let C : PointedMap (space triangleSimplex) (space X) y (b a z) :=
      ⟨F a,(he a).symm⟩
    have hc : C.comp A = DiskAttachment.pointedAttachingMap (b a) z := by
      apply pointedMap_ext
      apply ContinuousMap.ext
      intro w
      exact (triBoundary_attach X a w).symm
    let k : Pi1 (space triangleSimplex) y →* Pi1 (space X) (vtx X r) :=
      (changeBasepoint (t a)).toMonoidHom.comp (Skeleton.pointed (F a) y).induced
    have hk' : DiskAttachment.attachingHom (b a) z (d a) s = k (A.induced s) := calc
      _ = changeBasepoint (d a) ((C.comp A).induced s) := by
        change changeBasepoint (d a) ((DiskAttachment.pointedAttachingMap (b a) z).induced s) = _
        rw [hc]
      _ = _ := by
        rw [induced_comp,MonoidHom.comp_apply]
        exact boundaryWord_induced_cast (F a) y (he a) (t a) (A.induced s)
    have hm : k (loopClass triLoop) ∈ N := by
      have h := (fitting_triangle X (P a) B.paths).choose_spec
      change k (loopClass triLoop) = _ at h
      have hface (j : Fin 3) : (P a).app _ (triE j) = X.δ j a.val := by
        exact (SSet.stdSimplex.map_objEquiv_op_apply a.val (triE j)).symm
      rw [h,hface,hface,hface]
      let A₂ := loopClass (skeletonLoop X B.paths (X.δ 2 a.val))
      let A₀ := loopClass (skeletonLoop X B.paths (X.δ 0 a.val))
      let A₁ := loopClass (skeletonLoop X B.paths (X.δ 1 a.val))
      let g := graphHom X B (simplexTriangleWord X a.val)
      have hg : g ∈ N :=
        Subgroup.subset_normalClosure ⟨_,Set.mem_range_self a.val,rfl⟩
      have hg' : g = A₀⁻¹ * A₂⁻¹ * A₁ := by
        simp [g,BisimplicialAxisSpec.simplexTriangleWord,graphHom,A₂,A₀,A₁]
      change A₂ * A₀ * A₁⁻¹ ∈ N
      have hN : N.Normal := inferInstance
      have hc := hN.conj_mem _ (N.inv_mem hg) A₁
      simpa [hg',mul_inv_rev,mul_assoc] using hc
    rw [hk']
    obtain ⟨j,hj⟩ := triLoop_zpowers (A.induced s)
    rw [← hj,map_zpow]
    exact N.zpow_mem hm j
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    change i.induced (graphHom X B (simplexTriangleWord X a)) = 1
    simp only [BisimplicialAxisSpec.simplexTriangleWord,graphHom,map_mul,map_inv,FreeGroup.lift_apply_of]
    dsimp only [i]
    rw [ambientEdgeFormula,ambientEdgeFormula,ambientEdgeFormula]
    apply MulOpposite.unop_injective
    change (simplexEdgeLoop (ambientPaths X B) (X.δ 1 a))⁻¹⁻¹ *
      ((simplexEdgeLoop (ambientPaths X B) (X.δ 2 a))⁻¹ *
        (simplexEdgeLoop (ambientPaths X B) (X.δ 0 a))⁻¹) = 1
    rw [inv_inv, ← mul_inv_rev, simplexEdgeLoop_triangle, mul_inv_cancel]

private theorem simplexPresentation {r : X _⦋0⦌} {T : Set (X _⦋1⦌)}
    (B : Basis X r T) :
    ∃ e : PresentedGroup (simplexRelators X T) ≃* FundamentalGroup (realization.obj X) (vertex r),
      ∀ a, e (PresentedGroup.of a) = simplexEdgeLoop (ambientPaths X B) a := by
  let f := graphHom X B
  let i := Skeleton.pointed (Skeleton.ambient 2) (vtx X r)
  obtain ⟨hs,hf⟩ := graphHom_surjective_ker X B
  obtain ⟨hi,hki⟩ := full_graph_kernel X B
  have hk : (i.induced.comp f).ker = Subgroup.normalClosure (simplexRelators X T) :=
    kernelNormalClosure_comp f i.induced hs _ _ hf hki
  let E := presentedGroupEquivOfSurjective _ (i.induced.comp f) (hi.comp hs) hk
  let C := (MulEquiv.inv' (FundamentalGroup (realization.obj X) (vertex r))).symm
  refine ⟨E.trans C, fun a ↦ ?_⟩
  change C (i.induced (f (FreeGroup.of a))) = _
  change C (i.induced (FreeGroup.lift _ (FreeGroup.of a))) = _
  rw [FreeGroup.lift_apply_of,map_inv]
  dsimp only [i]
  rw [ambientEdgeFormula]
  change (simplexEdgeLoop (ambientPaths X B) a)⁻¹⁻¹ = _
  exact inv_inv _


end RealizedGraph

end OrientedOneSkeleton

section NervePresentation

open RealizedGraph

private def nerveEdgeEquiv (D : Type u) [Category.{v} D] :
    (Σ a b : D, a ⟶ b) ≃ (nerve D) _⦋1⦌ where
  toFun e := ComposableArrows.mk₁ e.2.2
  invFun e := ⟨e.left,e.right,e.hom⟩
  left_inv := by rintro ⟨a,b,f⟩; rfl
  right_inv := ComposableArrows.mk₁_hom

private theorem nerveRelators_image (D : Type u) [Category.{v} D]
    (T : Set (Σ a b : D, a ⟶ b)) :
    FreeGroup.freeGroupCongr (nerveEdgeEquiv D) '' nerveRelators D T =
      simplexRelators (nerve D) (nerveEdgeEquiv D '' T) := by
  let F := FreeGroup.freeGroupCongr (nerveEdgeEquiv D)
  have of_map (a b : D) (f : a ⟶ b) :
      F (FreeGroup.of ⟨a,b,f⟩) = FreeGroup.of (ComposableArrows.mk₁ f) := rfl
  have of_comp (a b c : D) (f : a ⟶ b) (g : b ⟶ c) :
      F (FreeGroup.of ⟨b,c,g⟩ * FreeGroup.of ⟨a,b,f⟩ *
        (FreeGroup.of ⟨a,c,f ≫ g⟩)⁻¹) =
        simplexTriangleWord (nerve D) (ComposableArrows.mk₂ f g) := by
    simp only [simplexTriangleWord,BisimplicialAxisSpec.simplexTriangleWord,map_mul,map_inv,of_map,nerve.δ₂_mk₂_eq,
      nerve.δ₀_mk₂_eq,nerve.δ₁_mk₂_eq]
    rfl
  ext w
  constructor
  · rintro ⟨s,hs,rfl⟩
    rcases hs with (⟨e,he,rfl⟩ | ⟨a,rfl⟩) | ⟨a,b,c,f,g,rfl⟩
    · exact Or.inl ⟨nerveEdgeEquiv D e,Or.inl ⟨e,he,rfl⟩,rfl⟩
    · rw [of_map,← nerve.σ₀_mk₀_eq]
      exact Or.inl ⟨_,Or.inr ((nerve D).σ_mem_degenerate 0 _),rfl⟩
    · exact Or.inr ⟨ComposableArrows.mk₂ f g,(of_comp a b c f g).symm⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨a,rfl⟩)
    · rcases hx with ⟨e,he,rfl⟩ | hx
      · exact ⟨FreeGroup.of e,Or.inl (Or.inl ⟨e,he,rfl⟩),rfl⟩
      · obtain ⟨v,rfl⟩ := degenerate_edge (nerve D) x
          (((nerve D).mem_degenerate_iff_notMem_nonDegenerate x).mp hx)
        obtain ⟨a,rfl⟩ := (nerveEquiv.symm : D ≃ (nerve D) _⦋0⦌).surjective v
        exact ⟨FreeGroup.of ⟨a,a,𝟙 a⟩,Or.inl (Or.inr ⟨a,rfl⟩),
          by rw [of_map]; congr 1; exact (nerve.σ₀_mk₀_eq a).symm⟩
    · obtain ⟨d,e,f,u,v,rfl⟩ := ComposableArrows.mk₂_surjective a
      exact ⟨_,Or.inr ⟨d,e,f,u,v,rfl⟩,of_comp d e f u v⟩

theorem nerveEdgePresentation : EdgePresentationSpec.nerveEdgePresentation.{u,v} := by
  intro D _ r T hT
  let X := nerve D
  let E := nerveEdgeEquiv D
  let V := (nerveEquiv.symm : D ≃ X _⦋0⦌)
  let T' := E '' T
  let ET : T ≃ T' := Equiv.ofBijective (fun a ↦ ⟨E a.val,⟨a.val,a.property,rfl⟩⟩)
    ⟨fun a b h ↦ Subtype.ext (E.injective (congrArg Subtype.val h)), by
      rintro ⟨a,⟨b,h,rfl⟩⟩
      exact ⟨⟨b,h⟩,rfl⟩⟩
  have hT' : (simplicialEnds X).IsSpanningTree T' := by
    apply spanningTreeCongr (nerveEndpoints D) (simplicialEnds X) V ET _ _ hT
    · intro ⟨⟨a,b,f⟩,hf⟩
      exact (nerve.edgeMk f).src_eq
    · intro ⟨⟨a,b,f⟩,hf⟩
      exact (nerve.edgeMk f).tgt_eq
  obtain ⟨B⟩ := basis X (V r) T' hT'
  obtain ⟨F,hF⟩ := simplexPresentation X B
  let Q : PresentedGroup (nerveRelators D T) ≃* PresentedGroup (simplexRelators X T') :=
    (PresentedGroup.equivPresentedGroup (nerveRelators D T) E).trans
      (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure (nerveRelators_image D T)))
  let p : ∀ a, Path (classifyingVertex r) (classifyingVertex a) := fun a ↦ ambientPaths X B (V a)
  refine ⟨p,Q.trans F,?_,?_⟩
  · intro a t
    rcases ambientPaths_in_tree X B (V a) t with ⟨b,hb⟩ | hb
    · exact Or.inl ⟨V.symm b,(congrArg vertex (V.apply_symm_apply b)).trans hb⟩
    · obtain ⟨⟨b,hb'⟩,s,hs⟩ := Set.mem_iUnion.mp hb
      obtain ⟨⟨d,e,f⟩,hf,rfl⟩ := hb'
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨d,e,f⟩,hf⟩,s,hs⟩)
  · intro a b f
    refine ⟨classifyingEdge f, fun _ ↦ rfl,?_⟩
    change F (Q (PresentedGroup.of ⟨a,b,f⟩)) = _
    have eq : Q (PresentedGroup.of ⟨a,b,f⟩) = PresentedGroup.of (E ⟨a,b,f⟩) := rfl
    rw [eq,hF]
    exact simplexEdgeLoop_edge (ambientPaths X B) (nerve.edgeMk f)

end NervePresentation

section BisimplicialPresentation

open private square_bottom_right square_left_top from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialAxisInclusion in
/-- The two routes around a bisimplicial square give the same rooted loop
class in the diagonal realization. Each route is compared to the diagonal
using its respective shuffle triangle. -/
theorem bisimplicialSquareRelation (X : BisimplicialSet.{u}) {r : BiSimplex X 0 0}
    (p : ∀ a : BiSimplex X 0 0,
      Path (vertex (X := bisimplicialDiagonal.obj X) r)
        (vertex (X := bisimplicialDiagonal.obj X) a)) (a : BiSimplex X 1 1) :
    simplexEdgeLoop p (biDiagonalEdge X (.inr (horizontalFace 0 a))) *
        simplexEdgeLoop p (biDiagonalEdge X (.inl (verticalFace 1 a))) =
      simplexEdgeLoop p (biDiagonalEdge X (.inl (verticalFace 0 a))) *
        simplexEdgeLoop p (biDiagonalEdge X (.inr (horizontalFace 1 a))) := by
  have h₁ := simplexEdgeLoop_triangle (X := bisimplicialDiagonal.obj X) p
    (biPull X (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ 0) a)
  have h₂ := simplexEdgeLoop_triangle (X := bisimplicialDiagonal.obj X) p
    (biPull X (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ 1) a)
  obtain ⟨h₁₀,h₁₁,h₁₂⟩ := square_bottom_right X a
  obtain ⟨h₂₀,h₂₁,h₂₂⟩ := square_left_top X a
  rw [h₁₀,h₁₁,h₁₂] at h₁
  rw [h₂₀,h₂₁,h₂₂] at h₂
  exact h₁.trans h₂.symm

open BisimplicialDiagonalSubdivisionSpec
  (HorizontalDegeneracies VerticalDegeneracies HorizontalTriangles VerticalTriangles Squares)

private abbrev TotalEdgeGroup (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :=
  PresentedGroup (biRelators X T)

private abbrev DiagonalEdgeGroup (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :=
  PresentedGroup (simplexRelators (bisimplicialDiagonal.obj X) (biDiagonalEdge X '' T))

private abbrev horizontalGenerator (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (a : BiSimplex X 1 0) : TotalEdgeGroup X T :=
  PresentedGroup.of (Sum.inl a)

private abbrev verticalGenerator (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (a : BiSimplex X 0 1) : TotalEdgeGroup X T :=
  PresentedGroup.of (Sum.inr a)

private theorem totalTreeGenerator (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    {a : BiEdge X} (ha : a ∈ T) : PresentedGroup.of (rels := biRelators X T) a = 1 :=
  PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))))

private theorem totalHorizontalDegeneracies (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    HorizontalDegeneracies (biPull X) (horizontalGenerator X T) := by
  intro a
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))))

private theorem totalVerticalDegeneracies (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    VerticalDegeneracies (biPull X) (verticalGenerator X T) := by
  intro a
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))))

private theorem totalHorizontalTriangles (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    HorizontalTriangles (biPull X) (horizontalGenerator X T) := by
  intro a
  change horizontalGenerator X T (horizontalFace 0 a) *
      horizontalGenerator X T (horizontalFace 2 a) = horizontalGenerator X T (horizontalFace 1 a)
  let h (b : BiSimplex X 1 0) := FreeGroup.of (Sum.inl b : BiEdge X)
  have ha : h (horizontalFace 0 a) * h (horizontalFace 2 a) * (h (horizontalFace 1 a))⁻¹ ∈
      biRelators X T :=
    Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  simpa only [map_mul, horizontalGenerator, PresentedGroup.of, h] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem ha)

private theorem totalVerticalTriangles (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    VerticalTriangles (biPull X) (verticalGenerator X T) := by
  intro a
  change verticalGenerator X T (verticalFace 0 a) *
      verticalGenerator X T (verticalFace 2 a) = verticalGenerator X T (verticalFace 1 a)
  let v (b : BiSimplex X 0 1) := FreeGroup.of (Sum.inr b : BiEdge X)
  have ha : v (verticalFace 0 a) * v (verticalFace 2 a) * (v (verticalFace 1 a))⁻¹ ∈
      biRelators X T :=
    Or.inl (Or.inr ⟨a, rfl⟩)
  simpa only [map_mul, verticalGenerator, PresentedGroup.of, v] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem ha)

private theorem totalSquares (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    Squares (biPull X) (horizontalGenerator X T) (verticalGenerator X T) := by
  intro a
  change verticalGenerator X T (horizontalFace 0 a) * horizontalGenerator X T (verticalFace 1 a) =
    horizontalGenerator X T (verticalFace 0 a) * verticalGenerator X T (horizontalFace 1 a)
  let h (b : BiSimplex X 1 0) := FreeGroup.of (Sum.inl b : BiEdge X)
  let v (b : BiSimplex X 0 1) := FreeGroup.of (Sum.inr b : BiEdge X)
  have ha : v (horizontalFace 0 a) * h (verticalFace 1 a) *
      (h (verticalFace 0 a) * v (horizontalFace 1 a))⁻¹ ∈ biRelators X T :=
    Or.inr ⟨a, rfl⟩
  simpa only [map_mul, horizontalGenerator, verticalGenerator, PresentedGroup.of, h, v] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem ha)

/-- Replace a diagonal edge by the bottom edge followed by the right edge. -/
private abbrev subdivisionWord (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    (bisimplicialDiagonal.obj X) _⦋1⦌ → TotalEdgeGroup X T :=
  BisimplicialDiagonalSubdivision.word (biPull X) (horizontalGenerator X T) (verticalGenerator X T)

private theorem subdivisionWord_axis (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (a : BiEdge X) : subdivisionWord X T (biDiagonalEdge X a) = PresentedGroup.of a := by
  cases a with
  | inl a =>
    exact BisimplicialDiagonalSubdivision.word_horizontalAxis (biPull X) (biPull_id X)
      (biPull_comp X) (horizontalGenerator X T) (verticalGenerator X T)
      (totalVerticalDegeneracies X T) a
  | inr a =>
    exact BisimplicialDiagonalSubdivision.word_verticalAxis (biPull X) (biPull_id X)
      (biPull_comp X) (horizontalGenerator X T) (verticalGenerator X T)
      (totalHorizontalDegeneracies X T) a

private theorem subdivisionWord_relators (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (w : FreeGroup ((bisimplicialDiagonal.obj X) _⦋1⦌))
    (hw : w ∈ simplexRelators (bisimplicialDiagonal.obj X) (biDiagonalEdge X '' T)) :
    FreeGroup.lift (subdivisionWord X T) w = 1 := by
  let Y := bisimplicialDiagonal.obj X
  rcases hw with ⟨a, ha, rfl⟩ | ⟨a, rfl⟩
  · rw [FreeGroup.lift_apply_of]
    rcases ha with ⟨b, hb, rfl⟩ | ha
    · rw [subdivisionWord_axis]
      exact totalTreeGenerator X T hb
    · change a ∈ Y.degenerate 1 at ha
      rw [Y.degenerate_eq_iUnion_range_σ] at ha
      obtain ⟨i, b, rfl⟩ := Set.mem_iUnion.mp ha
      have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
      subst i
      exact BisimplicialDiagonalSubdivision.word_diagonalDegeneracy (biPull X) (biPull_comp X)
        (horizontalGenerator X T) (verticalGenerator X T)
        (totalHorizontalDegeneracies X T) (totalVerticalDegeneracies X T) b
  · have ha : subdivisionWord X T (Y.δ 0 a) * subdivisionWord X T (Y.δ 2 a) =
        subdivisionWord X T (Y.δ 1 a) :=
      BisimplicialDiagonalSubdivision.word_diagonalTriangle (biPull X) (biPull_comp X)
        (horizontalGenerator X T) (verticalGenerator X T)
        (totalHorizontalTriangles X T) (totalVerticalTriangles X T) (totalSquares X T) a
    simp only [BisimplicialAxisSpec.simplexTriangleWord, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [ha, mul_inv_cancel]

private def diagonalToTotal (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    DiagonalEdgeGroup X T →* TotalEdgeGroup X T :=
  PresentedGroup.toGroup (subdivisionWord_relators X T)

private theorem diagonalToTotal_of (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (a : (bisimplicialDiagonal.obj X) _⦋1⦌) :
    diagonalToTotal X T (PresentedGroup.of a) = subdivisionWord X T a :=
  PresentedGroup.toGroup.of _

/-- The two maps between the presentations are inverse on their generators. -/
private def totalDiagonalPresentation (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    TotalEdgeGroup X T ≃* DiagonalEdgeGroup X T := by
  let forward := bisimplicialPresentationHom X T
  let backward := diagonalToTotal X T
  have left : backward.comp forward = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro a
    change diagonalToTotal X T (bisimplicialPresentationHom X T (PresentedGroup.of a)) = _
    simp only [bisimplicialPresentationHom_of, diagonalToTotal_of, subdivisionWord_axis,
      MonoidHom.id_apply]
  have right : forward.comp backward = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro a
    change forward (diagonalToTotal X T (PresentedGroup.of a)) = PresentedGroup.of a
    rw [diagonalToTotal_of]
    change forward (verticalGenerator X T (horizontalFace 0 a) *
      horizontalGenerator X T (verticalFace 1 a)) = PresentedGroup.of a
    simp only [forward, map_mul, verticalGenerator, horizontalGenerator, bisimplicialPresentationHom_of]
    exact (diagonalEdgeFactorization X T a).symm
  exact
    { toFun := forward
      invFun := backward
      left_inv := fun a ↦ DFunLike.congr_fun left a
      right_inv := fun a ↦ DFunLike.congr_fun right a
      map_mul' := forward.map_mul }

private theorem totalDiagonalPresentation_of (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (a : BiEdge X) :
    totalDiagonalPresentation X T (PresentedGroup.of a) = PresentedGroup.of (biDiagonalEdge X a) :=
  bisimplicialPresentationHom_of X T a

theorem bisimplicialEdgePresentation : EdgePresentationSpec.bisimplicialEdgePresentation.{u} := by
  intro X r T hT
  let Y := bisimplicialDiagonal.obj X
  let T' := biDiagonalEdge X '' T
  have hT' : (simplicialEnds Y).IsSpanningTree T' := (axisSpanningTree X T hT).1
  obtain ⟨B⟩ := RealizedGraph.basis Y r T' hT'
  obtain ⟨e, he⟩ := RealizedGraph.simplexPresentation Y B
  let p := RealizedGraph.ambientPaths Y B
  let E := totalDiagonalPresentation X T
  refine ⟨p, E.trans e, ?_, ?_⟩
  · intro a t
    rcases RealizedGraph.ambientPaths_in_tree Y B a t with ha | ha
    · exact Or.inl ha
    · obtain ⟨⟨b, hb⟩, s, hs⟩ := Set.mem_iUnion.mp ha
      obtain ⟨f, hf, rfl⟩ := hb
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨f, hf⟩, s, hs⟩)
  · intro a
    let edge := bisimplicialAxisEdge X a
    refine ⟨edgePath edge, fun _ ↦ rfl, ?_⟩
    change e (E (PresentedGroup.of a)) = _
    rw [totalDiagonalPresentation_of, he]
    exact simplexEdgeLoop_edge p edge

end BisimplicialPresentation

end SimplicialPaths

end KTheoryFoundations.Topology
