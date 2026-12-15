import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Actions
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.OrbitChain
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-! The short displacement generators in the Švarc–Milnor argument. -/

open scoped NNReal

namespace Geo05.OrbitChain

universe u v

variable {G : Type u} {X : Type v}
  [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

private theorem dist_inv_mul_smul (o : X) (a b : G) :
    dist o ((a⁻¹ * b) • o) = dist (a • o) (b • o) := by
  simpa only [mul_smul, ← mul_smul a a⁻¹, mul_inv_cancel, one_smul] using
    (dist_smul a o ((a⁻¹ * b) • o)).symm

/-- The short displacement generators are symmetric. -/
theorem shortDisplacement_inv (o : X) (R : ℝ≥0) (g : G)
    (hg : g ∈ displacementSet G o (2 * R + 1)) :
    g⁻¹ ∈ displacementSet G o (2 * R + 1) := by
  change dist o (g⁻¹ • o) ≤ (↑(2 * R + 1 : ℝ≥0) : ℝ)
  have h := dist_inv_mul_smul o g 1
  rw [mul_one, one_smul, dist_comm (g • o) o] at h
  exact h.le.trans hg

omit [IsIsometricSMul G X] in
private theorem exists_orbit_near (o : X) (R : ℝ≥0) (hnet : IsOrbitNet G o R) (x : X) :
    ∃ a : G, dist x (a • o) ≤ (R : ℝ) := by
  have hcover : Metric.IsCover R Set.univ (MulAction.orbit G o) := hnet.2
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp
    (hcover.subset_iUnion_closedBall (Set.mem_univ x))
  obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hy
  exact ⟨a, Metric.mem_closedBall.mp hxy⟩

/-- Sampling a geodesic yields a short ordered word in the displacement generators. -/
theorem exists_short_word (o : X) (R : ℝ≥0) (hgeo : Geodesic X)
    (hnet : IsOrbitNet G o R) (g : G) :
    ∃ w : List G, (∀ s ∈ w, s ∈ displacementSet G o (2 * R + 1)) ∧
      w.prod = g ∧ (w.length : ℝ) ≤ dist o (g • o) + 1 := by
  obtain ⟨p⟩ := hgeo o (g • o)
  let d := dist o (g • o)
  have hd : 0 ≤ d := dist_nonneg
  -- The positive number of steps keeps the two endpoint representatives distinct
  -- as indices even when the geodesic is constant.
  let m := max 1 ⌈d⌉₊
  have hm : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hdm : d ≤ (m : ℝ) := (Nat.le_ceil d).trans
    (Nat.cast_le.mpr (le_max_right _ _))
  have hlength : (m : ℝ) ≤ d + 1 := by
    dsimp [m]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hd).le

  let t (i : ℕ) : SegmentSpec.ArcInterval o (g • o) :=
    ⟨min (i : ℝ) d, le_min (Nat.cast_nonneg i) hd, min_le_right _ _⟩
  let point (i : ℕ) : X := p.val (t i)
  have hstart : point 0 = o := by
    have ht : t 0 = SegmentSpec.arcStart o (g • o) := by
      apply Subtype.ext
      change min (↑(0 : ℕ) : ℝ) d = 0
      simp [min_eq_left hd]
    exact (congrArg p.val ht).trans p.property.2.1
  have hend : point m = g • o := by
    have ht : t m = SegmentSpec.arcEnd o (g • o) :=
      Subtype.ext (min_eq_right hdm)
    exact (congrArg p.val ht).trans p.property.2.2
  have hstep (i : ℕ) : dist (point i) (point (i + 1)) ≤ 1 := by
    change dist (p.val (t i)) (p.val (t (i + 1))) ≤ 1
    rw [p.property.1.dist_eq]
    change |min (i : ℝ) d - min (↑(i + 1 : ℕ) : ℝ) d| ≤ 1
    rw [Nat.cast_succ, abs_of_nonpos (sub_nonpos.mpr
      (min_le_min_right d (le_add_of_nonneg_right zero_le_one))), neg_sub]
    by_cases hi : (i : ℝ) ≤ d
    · rw [min_eq_left hi]
      linarith [min_le_left ((i : ℝ) + 1) d]
    · have hi' := le_of_not_ge hi
      rw [min_eq_right hi', min_eq_right (by linarith : d ≤ (i : ℝ) + 1), sub_self]
      exact zero_le_one

  choose near hnear using fun i : ℕ => exists_orbit_near o R hnet (point i)
  let a (i : ℕ) : G := if i = 0 then 1 else if i = m then g else near i
  have ha0 : a 0 = 1 := by simp [a]
  have ham : a m = g := by simp [a, hm]
  have ha (i : ℕ) : dist (point i) (a i • o) ≤ (R : ℝ) := by
    by_cases hi : i = 0
    · simp [hi, ha0, hstart]
    · by_cases him : i = m
      · simp [him, ham, hend]
      · simpa only [a, ite_eq_right hi, ite_eq_right him] using hnear i

  let letter (i : ℕ) : G := (a i)⁻¹ * a (i + 1)
  have hletter (i : ℕ) : letter i ∈ displacementSet G o (2 * R + 1) := by
    change dist o (((a i)⁻¹ * a (i + 1)) • o) ≤ (↑(2 * R + 1 : ℝ≥0) : ℝ)
    -- Apply the triangle inequality through the two successive segment points.
    rw [dist_inv_mul_smul]
    have h₁ := dist_triangle (a i • o) (point i) (a (i + 1) • o)
    have h₂ := dist_triangle (point i) (point (i + 1)) (a (i + 1) • o)
    rw [dist_comm (a i • o) (point i)] at h₁
    push_cast
    linarith only [ha i, ha (i + 1), hstep i, h₁, h₂]

  have hprod (n : ℕ) : ((List.range n).map letter).prod = a n := by
    induction n with
    | zero => simpa using ha0.symm
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.prod_append, ih]
        simp [letter]
  refine ⟨(List.range m).map letter, ?_, (hprod m).trans ham, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact hletter i
  · simpa using hlength

/-- A net orbit forces generation before any displacement finiteness assumption. -/
theorem shortDisplacement_closure (o : X) (R : ℝ≥0) (hgeo : Geodesic X)
    (hnet : IsOrbitNet G o R) :
    Subgroup.closure (displacementSet G o (2 * R + 1)) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨w, hw, hprod, _⟩ := exists_short_word o R hgeo hnet g
  rw [← hprod]
  exact Subgroup.list_prod_mem _ (fun s hs => Subgroup.subset_closure (hw s hs))

end Geo05.OrbitChain
