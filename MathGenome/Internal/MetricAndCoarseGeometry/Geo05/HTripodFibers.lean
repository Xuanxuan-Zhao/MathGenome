import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTripod
import Mathlib.Tactic.Ring

/-! Metric properties of comparison tripods, including collapsed sides and legs. -/

open Set
open Metric

namespace Geo05

universe u

noncomputable section

variable {X : Type u} [MetricSpace X]

open SegmentSpec (ArcInterval arcStart arcEnd)

theorem tripodLegLength_nonneg (T : GeodesicTriangle X) (i : Fin 3) :
    0 ≤ tripodLegLength T i :=
  gromovProduct_nonneg _ _ _

theorem tripodLegLength_add (T : GeodesicTriangle X) (i : Fin 3) :
    tripodLegLength T i + tripodLegLength T (i + 1) = dist (T.v i) (T.v (i + 1)) := by
  have h₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have h₂ : i + 1 + 2 = i := by fin_cases i <;> decide
  change gromovProduct (T.v i) (T.v (i + 1)) (T.v (i + 2)) +
    gromovProduct (T.v (i + 1)) (T.v (i + 1 + 1)) (T.v (i + 1 + 2)) = _
  rw [h₁, h₂, gromovProduct_comm (T.v (i + 1)), gromovProduct_add_gromovProduct₁₂]

private theorem comparison_left (T : GeodesicTriangle X) (i : Fin 3)
    (r : ArcInterval (T.v i) (T.v (i + 1))) (h : (r : ℝ) ≤ tripodLegLength T i) :
    (tripodComparison T ⟨i, r⟩).val = PiLp.single 1 i (tripodLegLength T i - r.val) := by
  change (HTripodSpec.tripodComparison T ⟨i, r⟩).val = _
  unfold HTripodSpec.tripodComparison
  dsimp only
  rw [dite_eq_left h]
  rfl

private theorem comparison_right (T : GeodesicTriangle X) (i : Fin 3)
    (r : ArcInterval (T.v i) (T.v (i + 1))) (h : tripodLegLength T i ≤ (r : ℝ)) :
    (tripodComparison T ⟨i, r⟩).val = PiLp.single 1 (i + 1) (r.val - tripodLegLength T i) := by
  rcases h.eq_or_lt with he | hl
  · rw [comparison_left T i r he.ge, he, sub_self]
    ext k
    simp [PiLp.single_apply]
  · change (HTripodSpec.tripodComparison T ⟨i, r⟩).val = _
    unfold HTripodSpec.tripodComparison
    dsimp only
    rw [dite_eq_right (not_le.mpr hl)]
    rfl

private theorem next_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private theorem next_next_ne (i : Fin 3) : i + 1 + 1 ≠ i := by
  fin_cases i <;> decide

private theorem dist_single_same (i : Fin 3) (a b : ℝ) :
    dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i a) (PiLp.single 1 i b) = |a - b| := by
  rw [PiLp.dist_eq_of_L1, Finset.sum_eq_single i]
  · simp [Real.dist_eq]
  · intro j _ h
    simp [h.symm]
  · simp

private theorem dist_single_ne {i j : Fin 3} (hij : i ≠ j) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i a) (PiLp.single 1 j b) = a + b := by
  rw [PiLp.dist_eq_of_L1]
  let f : Fin 3 → ℝ := fun k => dist ((PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i a) k)
    ((PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j b) k)
  change (∑ k, f k) = _
  have hs : ∑ k ∈ ({i, j} : Finset (Fin 3)), f k = ∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hi : i ≠ k := fun h => hk (by simp [h])
    have hj : j ≠ k := fun h => hk (by simp [h])
    simp [f, PiLp.single_apply, hi.symm, hj.symm]
  rw [← hs, Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
  simp [f, PiLp.single_apply, hij, hij.symm, Real.dist_eq,
    abs_of_nonneg ha, abs_of_nonneg hb]

theorem tripodComparison_isometry (T : GeodesicTriangle X) (i : Fin 3) :
    Isometry (fun r : ArcInterval (T.v i) (T.v (i + 1)) => tripodComparison T ⟨i, r⟩) := by
  apply isometry_iff_dist_eq.mpr
  intro r s
  change dist (tripodComparison T ⟨i, r⟩).val (tripodComparison T ⟨i, s⟩).val =
    |r.val - s.val|
  by_cases hr : r.val ≤ tripodLegLength T i
  · rw [comparison_left T i r hr]
    by_cases hs : s.val ≤ tripodLegLength T i
    · rw [comparison_left T i s hs, dist_single_same, abs_sub_comm r.val s.val]
      congr 1
      ring
    · have hs' := (le_of_lt (lt_of_not_ge hs))
      rw [comparison_right T i s hs', dist_single_ne (next_ne i).symm
        (sub_nonneg.mpr hr) (sub_nonneg.mpr hs'),
        abs_of_nonpos (sub_nonpos.mpr (hr.trans hs'))]
      ring
  · have hr' := (le_of_lt (lt_of_not_ge hr))
    rw [comparison_right T i r hr']
    by_cases hs : s.val ≤ tripodLegLength T i
    · rw [comparison_left T i s hs, dist_single_ne (next_ne i)
        (sub_nonneg.mpr hr') (sub_nonneg.mpr hs),
        abs_of_nonneg (sub_nonneg.mpr (hs.trans hr'))]
      ring
    · rw [comparison_right T i s (le_of_lt (lt_of_not_ge hs)), dist_single_same]
      congr 1
      ring

theorem tripodComparison_adjacent_eq_iff (T : GeodesicTriangle X) (i : Fin 3)
    (r : ArcInterval (T.v i) (T.v (i + 1)))
    (s : ArcInterval (T.v (i + 1)) (T.v (i + 1 + 1))) :
    tripodComparison T ⟨i, r⟩ = tripodComparison T ⟨i + 1, s⟩ ↔
      dist (T.v i) (T.v (i + 1)) - (r : ℝ) = (s : ℝ) ∧
      (s : ℝ) ≤ tripodLegLength T (i + 1) := by
  have hadd := tripodLegLength_add T i
  constructor
  · intro h
    have he := congrArg Subtype.val h
    have hs : s.val ≤ tripodLegLength T (i + 1) := by
      by_contra! hs
      have hz : (tripodComparison T ⟨i, r⟩).val (i + 1 + 1) = 0 := by
        by_cases hr : r.val ≤ tripodLegLength T i
        · rw [comparison_left T i r hr]
          simp [(next_next_ne i).symm]
        · rw [comparison_right T i r (le_of_lt (lt_of_not_ge hr))]
          simp
      rw [he, comparison_right T (i + 1) s hs.le] at hz
      simp at hz
      linarith
    rw [comparison_left T (i + 1) s hs] at he
    refine ⟨?_, hs⟩
    by_cases hr : tripodLegLength T i ≤ r.val
    · rw [comparison_right T i r hr] at he
      have hv := congrArg (fun p : PiLp 1 (fun _ : Fin 3 => ℝ) => p (i + 1)) he
      simp at hv
      linarith
    · rw [comparison_left T i r (le_of_lt (lt_of_not_ge hr))] at he
      have hv := congrArg (fun p : PiLp 1 (fun _ : Fin 3 => ℝ) => p i) he
      simp at hv
      linarith
  · rintro ⟨he, hs⟩
    have hr : tripodLegLength T i ≤ r.val := by linarith
    apply Subtype.ext
    rw [comparison_right T i r hr, comparison_left T (i + 1) s hs]
    congr 1
    linarith

theorem tripodComparison_two_sides (T : GeodesicTriangle X) (z : MetricTripod T) :
    ∃ p q : TriangleSideParameter T,
      p.1 ≠ q.1 ∧ tripodComparison T p = z ∧ tripodComparison T q = z := by
  obtain ⟨j, a, ha, he⟩ := z.property
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i + 1 = j := ⟨j + 2, by fin_cases j <;> decide⟩
  have hi := tripodLegLength_add T i
  have hj := tripodLegLength_add T (i + 1)
  have hli := tripodLegLength_nonneg T i
  have hlj := tripodLegLength_nonneg T (i + 1 + 1)
  let r : ArcInterval (T.v i) (T.v (i + 1)) :=
    ⟨tripodLegLength T i + a, add_nonneg hli ha.1, by linarith [ha.2]⟩
  let s : ArcInterval (T.v (i + 1)) (T.v (i + 1 + 1)) :=
    ⟨tripodLegLength T (i + 1) - a, sub_nonneg.mpr ha.2, by linarith [ha.1]⟩
  refine ⟨⟨i, r⟩, ⟨i + 1, s⟩, (next_ne i).symm, ?_, ?_⟩
  · apply Subtype.ext
    rw [comparison_right T i r (le_add_of_nonneg_right ha.1), he]
    congr 1
    dsimp [r]
    ring
  · apply Subtype.ext
    rw [comparison_left T (i + 1) s (sub_le_self _ ha.1), he]
    congr 1
    dsimp [s]
    ring

theorem tripodComparison_surjective (T : GeodesicTriangle X) :
    Function.Surjective (tripodComparison T) := by
  intro z
  obtain ⟨p, _, _, hp, _⟩ := tripodComparison_two_sides T z
  exact ⟨p, hp⟩

theorem triangleSidePoint_dist_endpoints (T : GeodesicTriangle X) (i : Fin 3)
    (r : ArcInterval (T.v i) (T.v (i + 1))) :
    dist (T.v i) (triangleSidePoint T ⟨i, r⟩) = (r : ℝ) ∧
    dist (T.v (i + 1)) (triangleSidePoint T ⟨i, r⟩) =
      dist (T.v i) (T.v (i + 1)) - (r : ℝ) := by
  rw [triangleSidePoint_eq_toUnitSegment]
  let p := GeodesicSegment.toUnitSegment (T.side i)
  change dist (T.v i) (p.val r) = _ ∧ dist (T.v (i + 1)) (p.val r) = _
  constructor
  · calc
      dist (T.v i) (p.val r) = dist (p.val (arcStart _ _)) (p.val r) :=
        congrArg (fun z => dist z (p.val r)) p.property.2.1.symm
      _ = _ := by
        rw [p.property.1.dist_eq]
        change |0 - r.val| = _
        rw [zero_sub, abs_neg, abs_of_nonneg r.property.1]
  · calc
      dist (T.v (i + 1)) (p.val r) = dist (p.val (arcEnd _ _)) (p.val r) :=
        congrArg (fun z => dist z (p.val r)) p.property.2.2.symm
      _ = _ := p.property.1.dist_eq _ _ |>.trans (abs_of_nonneg (sub_nonneg.mpr r.property.2))

/-- Reflection of the arclength interval when the endpoints are reversed. -/
private def reverseArc {x y : X} (r : ArcInterval x y) : ArcInterval y x :=
  ⟨dist x y - r.val, sub_nonneg.mpr r.property.2,
    (sub_le_self _ r.property.1).trans_eq (dist_comm x y)⟩

private theorem reverseArc_reverseArc {x y : X} (r : ArcInterval x y) :
    reverseArc (reverseArc r) = r := by
  apply Subtype.ext
  change dist y x - (dist x y - r.val) = r.val
  rw [dist_comm y x]
  ring

private def reverseUnit {x y : X} (p : UnitSegment x y) : UnitSegment y x := by
  refine ⟨fun r => p.val (reverseArc r), isometry_iff_dist_eq.mpr ?_, ?_, ?_⟩
  · intro r s
    rw [p.property.1.dist_eq]
    change |(dist y x - r.val) - (dist y x - s.val)| = |r.val - s.val|
    rw [abs_sub_comm r.val s.val]
    congr 1
    ring
  · have h : reverseArc (arcStart y x) = arcEnd x y := by
      apply Subtype.ext
      change dist y x - 0 = dist x y
      rw [sub_zero, dist_comm]
    exact (congrArg p.val h).trans p.property.2.2
  · have h : reverseArc (arcEnd y x) = arcStart x y := by
      apply Subtype.ext
      exact sub_self _
    exact (congrArg p.val h).trans p.property.2.1

private theorem eval_of_normalize {x y : X} (p : UnitSegment x y) (r : ArcInterval x y) :
    (GeodesicSegment.toUnitSegment (UnitSegment.normalize p)).val r = p.val r :=
  congrArg (fun q : UnitSegment x y => q.val r)
    ((UnitSegment.equivGeodesicSegment x y).symm_apply_apply p)

private theorem cyclic_side_order {i j : Fin 3} (h : i ≠ j) :
    j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> (first | decide | exact (h rfl).elim)

private theorem tripodLegLength_next (T : GeodesicTriangle X) (i : Fin 3) :
    tripodLegLength T (i + 1) =
      gromovProduct (T.v (i + 1)) (T.v (i + 1 + 1)) (T.v i) := by
  have h : i + 1 + 2 = i := by fin_cases i <;> decide
  unfold tripodLegLength HTripodSpec.tripodLegLength
  rw [h]

theorem uniformTripodFiberBound_iff (hG : Geodesic X) (τ : ℝ) :
    UniformTripodFiberBound X τ ↔
      0 ≤ τ ∧ ∀ (o x y : X) (α : UnitSegment o x) (β : UnitSegment o y)
        (t : ArcInterval o x) (s : ArcInterval o y),
        (t : ℝ) = (s : ℝ) → (t : ℝ) ≤ gromovProduct o x y →
        dist (α.val t) (β.val s) ≤ τ := by
  constructor
  · rintro ⟨hτ, hf⟩
    refine ⟨hτ, ?_⟩
    intro o x y α β t s hts hm
    obtain ⟨γ⟩ := hG x y
    let v : Fin 3 → X := fun i => if i = 0 then y else if i = 1 then o else x
    let T : GeodesicTriangle X := ⟨v, fun i => by
      let P (k : Fin 3) := GeodesicSegment (v k) (v (k + 1))
      exact Fin.cases (motive := P) (UnitSegment.normalize (reverseUnit β))
        (Fin.cases (motive := fun j => P j.succ) (UnitSegment.normalize α)
          (Fin.cases (motive := fun j => P j.succ.succ) (UnitSegment.normalize γ)
            (fun z => (Nat.not_lt_zero _ z.isLt).elim))) i⟩
    let r : ArcInterval (T.v 0) (T.v (0 + 1)) := reverseArc s
    let q : ArcInterval (T.v (0 + 1)) (T.v (0 + 1 + 1)) := t
    have he := (tripodComparison_adjacent_eq_iff T 0 r q).2 ⟨by
      change dist y o - (dist o y - s.val) = t.val
      rw [dist_comm y o]
      linarith, hm⟩
    have hd : dist (triangleSidePoint T ⟨0, r⟩)
        (triangleSidePoint T ⟨0 + 1, q⟩) ≤ τ := (hf T).2 _ _ he
    rw [triangleSidePoint_eq_toUnitSegment, triangleSidePoint_eq_toUnitSegment] at hd
    change dist ((GeodesicSegment.toUnitSegment (UnitSegment.normalize (reverseUnit β))).val
      (reverseArc s)) ((GeodesicSegment.toUnitSegment (UnitSegment.normalize α)).val t) ≤ τ at hd
    rw [eval_of_normalize, eval_of_normalize] at hd
    change dist (β.val (reverseArc (reverseArc s))) (α.val t) ≤ τ at hd
    rw [reverseArc_reverseArc, dist_comm] at hd
    exact hd
  · rintro ⟨hτ, hbound⟩
    refine ⟨hτ, fun T => ⟨hτ, ?_⟩⟩
    have adjacent (i : Fin 3) (r : ArcInterval (T.v i) (T.v (i + 1)))
        (s : ArcInterval (T.v (i + 1)) (T.v (i + 1 + 1)))
        (he : tripodComparison T ⟨i, r⟩ = tripodComparison T ⟨i + 1, s⟩) :
        dist (triangleSidePoint T ⟨i, r⟩) (triangleSidePoint T ⟨i + 1, s⟩) ≤ τ := by
      obtain ⟨ht, hm⟩ := (tripodComparison_adjacent_eq_iff T i r s).1 he
      let α := GeodesicSegment.toUnitSegment (T.side (i + 1))
      let β := GeodesicSegment.toUnitSegment (T.side i)
      rw [tripodLegLength_next] at hm
      have hd := hbound _ _ _ α (reverseUnit β) s (reverseArc r) ht.symm hm
      change dist (α.val s) (β.val (reverseArc (reverseArc r))) ≤ τ at hd
      rw [reverseArc_reverseArc, dist_comm] at hd
      simpa only [triangleSidePoint_eq_toUnitSegment] using hd
    rintro ⟨i, r⟩ ⟨j, s⟩ he
    by_cases hij : i = j
    · subst j
      have hrs := (tripodComparison_isometry T i).injective he
      subst s
      simpa using hτ
    · rcases cyclic_side_order hij with h | h
      · subst j
        exact adjacent i r s he
      · subst i
        rw [dist_comm]
        exact adjacent j s r he.symm

end

end Geo05
