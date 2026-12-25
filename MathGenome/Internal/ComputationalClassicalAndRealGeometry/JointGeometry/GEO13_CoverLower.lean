import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CoverDimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CoverLower
import MathGenome.Internal.PointSetTopology.D10Topology.Ch17.BrouwerConvex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.PartitionOfUnity

namespace JointGeometry

open Set Topology TopologicalSpace
open scoped BigOperators

theorem coveringDimensionLE_closedSubspace {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [CompactSpace X] [Nonempty X] (s : Set X) (hs : IsClosed s)
    [Nonempty s] {d : ℕ} (h : coveringDimensionLE X d) :
    letI : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
    coveringDimensionLE s d := by
  classical
  intro n U hU
  have hlift (i : Fin n) : ∃ A : Set X, IsOpen A ∧ Subtype.val ⁻¹' A = (U i : Set s) :=
    IsInducing.subtypeVal.isOpen_iff.mp (U i).isOpen
  choose A hAopen hAeq using hlift
  let W : Option (Fin n) → Opens X
    | none => ⟨sᶜ, hs.isOpen_compl⟩
    | some i => ⟨A i, hAopen i⟩
  have hW (x : X) : ∃ i, x ∈ W i := by
    by_cases hx : x ∈ s
    · obtain ⟨i, hi⟩ := hU ⟨x, hx⟩
      refine ⟨some i, ?_⟩
      change (⟨x, hx⟩ : s) ∈ Subtype.val ⁻¹' A i
      rwa [hAeq]
    · exact ⟨none, hx⟩
  obtain ⟨m, V, hV, hRef, hMult⟩ :=
    (coveringDimensionLE_iff_openCovers X d).mp h _ W hW
  let R (j : Fin m) : Opens s := ⟨Subtype.val ⁻¹' ↑(V j),
    (V j).isOpen.preimage continuous_subtype_val⟩
  refine ⟨m, R, fun x ↦ hV x.val, ?_, fun x ↦ hMult x.val⟩
  intro j
  obtain ⟨i, hi⟩ := hRef j
  cases i with
  | none =>
    obtain ⟨i, _⟩ := hU (Classical.choice ‹Nonempty s›)
    exact ⟨i, fun x hx ↦ False.elim ((hi hx : x.val ∉ s) x.property)⟩
  | some i =>
    refine ⟨i, fun x hx ↦ ?_⟩
    have hx' : x ∈ Subtype.val ⁻¹' A i := hi hx
    rwa [hAeq] at hx'

/-- Lebesgue covering dimension is monotone for nonempty closed subspaces. -/
theorem coveringDimension_closedSubspace_le :
    Specs.JointGeometry.CoverLower.closedSubspaceType := by
  intro X _ _ _ _ s hs _
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  change coveringDimension s ≤ coveringDimension X
  by_cases h : coveringDimension X = ⊤
  · rw [h]
    exact le_top
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hd, coveringDimension_le_iff]
  exact coveringDimensionLE_closedSubspace s hs ((coveringDimension_le_iff X d).mp hd.ge)

open Specs.JointGeometry.CoverLower

private abbrev Cube (n : ℕ) := Icc (0 : Fin n → ℝ) 1

/-- A continuous map preserving the two opposite faces in every coordinate
hits every point with strictly interior coordinates. -/
private theorem cube_hits_inner {n : ℕ} {f : Cube n → (Fin n → ℝ)}
    (hf : Continuous f)
    (hzero : ∀ x i, x.val i = 0 → f x i = 0)
    (hone : ∀ x i, x.val i = 1 → f x i = 1)
    (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1) :
    ∃ x, f x = y := by
  let g (x : Cube n) (i : Fin n) := max 0 (min 1 (x.val i + y i - f x i))
  have hg (x : Cube n) : g x ∈ Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun i ↦ le_max_left _ _, fun i ↦ max_le zero_le_one (min_le_left _ _)⟩
  let G (x : Cube n) : Cube n := ⟨g x, hg x⟩
  have hG : Continuous G := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((continuous_apply i).comp continuous_subtype_val).add continuous_const |>.sub
        ((continuous_apply i).comp hf)))
  have hc : IsCompact (Icc (0 : Fin n → ℝ) 1) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨x, hx⟩ := D10Topology.Ch17.brouwer_finiteDimensional (Fin n → ℝ) (Cube n)
    (show (Cube n).Nonempty from ⟨0, le_rfl, fun _ ↦ zero_le_one⟩) hc (convex_Icc _ _) G hG
  refine ⟨x, funext fun i ↦ ?_⟩
  have he : max 0 (min 1 (x.val i + y i - f x i)) = x.val i :=
    congrArg (fun z : Cube n ↦ z.val i) hx
  have hx0 : 0 < x.val i := by
    have hb : (0 : ℝ) ≤ x.val i := x.property.1 i
    rcases hb.lt_or_eq with h | h
    · exact h
    have h' := hzero x i h.symm
    rw [← h, h', zero_add, sub_zero, min_eq_right (hy i).2.le,
      max_eq_right (hy i).1.le] at he
    exact ((hy i).1.ne' he).elim
  have hx1 : x.val i < 1 := by
    have hb : x.val i ≤ (1 : ℝ) := x.property.2 i
    rcases hb.lt_or_eq with h | h
    · exact h
    have h' := hone x i h
    rw [h, h'] at he
    have hy' : 1 + y i - 1 = y i := by ring
    rw [hy', min_eq_right (hy i).2.le, max_eq_right (hy i).1.le] at he
    exact ((hy i).2.ne he).elim
  rcases max_cases (0 : ℝ) (min 1 (x.val i + y i - f x i)) with h | h
  · rw [h.1] at he
    exact (hx0.ne he).elim
  rw [h.1] at he
  rcases min_cases (1 : ℝ) (x.val i + y i - f x i) with h | h
  · rw [h.1] at he
    exact (hx1.ne' he).elim
  rw [h.1] at he
  linarith


/-- Convex hulls of at most `n` points in `ℝⁿ` miss a common point of the open cube. -/
private theorem exists_inner_outside_hulls {m n : ℕ} (p : Fin m → Fin n → ℝ) :
    ∃ y : Fin n → ℝ, (∀ i, y i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t : Finset (Fin m), t.card ≤ n → y ∉ convexHull ℝ (p '' (t : Set (Fin m))) := by
  classical
  let H (t : {t : Finset (Fin m) // t.card ≤ n}) :=
    convexHull ℝ (p '' (t.val : Set (Fin m)))
  have hc (t : {t : Finset (Fin m) // t.card ≤ n}) : IsClosed (H t) :=
    (t.val.finite_toSet.image p).isClosed_convexHull ℝ
  have hd (t : {t : Finset (Fin m) // t.card ≤ n}) : Dense (H t)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
    apply mt interior_convexHull_nonempty_iff_affineSpan_eq_top.mp
    apply affineSpan_image_ne_top_of_encard_le_finrank ℝ t.val.finite_toSet _ p
    simpa [Module.finrank_pi_fintype] using
      (ENat.natCast_le_natCast.mpr t.property)
  have hD := dense_iInter_of_isOpen (fun t ↦ (hc t).isOpen_compl) hd
  let O : Set (Fin n → ℝ) := univ.pi fun _ ↦ Ioo 0 1
  have hO : IsOpen O := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hOne : O.Nonempty := ⟨fun _ ↦ 1 / 2, by
    intro i _
    exact ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨y, hy, hyO⟩ := hD.exists_mem_open hO hOne
  exact ⟨y, fun i ↦ hyO i (mem_univ i), fun t ht ↦ mem_iInter.mp hy ⟨t, ht⟩⟩

private theorem cube_not_coveringDimensionLE (n d : ℕ) (hdn : d < n) :
    ¬ coveringDimensionLE (Cube n) d := by
  classical
  intro h
  -- A vertex labels the open set that avoids its opposite face in every coordinate.
  let vertex (a : Fin n → Bool) (i : Fin n) : ℝ := if a i then 1 else 0
  let U (a : Fin n → Bool) : Opens (Cube n) :=
    ⟨{x | ∀ i, x.val i ≠ 1 - vertex a i}, by
      rw [show {x : Cube n | ∀ i, x.val i ≠ 1 - vertex a i} =
        ⋂ i, {x : Cube n | x.val i ≠ 1 - vertex a i} from by ext; simp]
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const⟩
  have hU (x : Cube n) : ∃ a, x ∈ U a := by
    refine ⟨fun i ↦ decide (x.val i = 1), fun i ↦ ?_⟩
    by_cases hi : x.val i = 1
    · simp [vertex, hi]
    · simp [vertex, hi]
  obtain ⟨m, V, hV, hRef, hMult⟩ :=
    (coveringDimensionLE_iff_openCovers (Cube n) d).mp h _ U hU
  choose a ha using hRef
  let p (j : Fin m) : Fin n → ℝ := vertex (a j)
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := (univ : Set (Cube n))) isClosed_univ (fun j ↦ (V j : Set (Cube n)))
    (fun j ↦ (V j).isOpen) (locallyFinite_of_finite _)
    (fun x _ ↦ mem_iUnion.mpr (hV x))
  have hsum (x : Cube n) : ∑ j, w j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  have hmem {j : Fin m} {x : Cube n} (hx : w j x ≠ 0) : x ∈ V j :=
    hw j (subset_closure hx)
  let f (x : Cube n) : Fin n → ℝ := ∑ j, w j x • p j
  have hcont : Continuous f := continuous_finsetSum _ fun j _ ↦
    (w j).continuous.smul continuous_const
  have hface (b : ℝ) (hb : b = 0 ∨ b = 1) (x : Cube n) (i : Fin n)
      (hi : x.val i = b) : f x i = b := by
    have hj (j : Fin m) : w j x * p j i = w j x * b := by
      by_cases hz : w j x = 0
      · simp [hz]
      have hv : x.val i ≠ 1 - p j i := (ha j (hmem hz) : x ∈ U (a j)) i
      have hp : p j i = 0 ∨ p j i = 1 := by
        cases h : a j i <;> simp [p, vertex, h]
      rcases hb with rfl | rfl <;> rcases hp with hp | hp <;>
        norm_num [hi, hp] at hv <;> simp [hp]
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hj]
    rw [← Finset.sum_mul, hsum, one_mul]
  obtain ⟨y, hy, hyavoid⟩ := exists_inner_outside_hulls p
  obtain ⟨x, hx⟩ := cube_hits_inner hcont (hface 0 (Or.inl rfl)) (hface 1 (Or.inr rfl)) y hy
  let t := Finset.univ.filter fun j ↦ x ∈ V j
  have ht : t.card ≤ n := (hMult x).trans (Nat.succ_le_of_lt hdn)
  have hs {j : Fin m} (hj : j ∉ t) : w j x = 0 := by
    by_contra hz
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem hz⟩)
  have htsum : ∑ j ∈ t, w j x = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ t) (fun j _ hj ↦ hs hj), hsum]
  have htf : ∑ j ∈ t, w j x • p j = f x :=
    Finset.sum_subset (Finset.subset_univ t) (fun j _ hj ↦ by simp [hs hj])
  apply hyavoid t ht
  rw [← hx, ← htf]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ w.nonneg j x) htsum
    (fun j hj ↦ subset_convexHull ℝ _ ⟨j, hj, rfl⟩)

/-- The closed unit cube in `ℝⁿ` has Lebesgue covering dimension at least `n`. -/
theorem le_coveringDimension_cube : Specs.JointGeometry.CoverLower.cubeLowerType := by
  intro n
  change (n : ℕ∞) ≤ coveringDimension (Cube n)
  by_contra! h
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hd, ENat.natCast_lt_natCast] at h
  exact cube_not_coveringDimensionLE n d h ((coveringDimension_le_iff (Cube n) d).mp hd.ge)

end JointGeometry
