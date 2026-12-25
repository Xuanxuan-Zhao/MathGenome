import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TriangleRegion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter Topology
open scoped ContDiff
open P202Specs.PlanarRegionTopology
open P202Specs.PlaneTurning (ArcPresentation)

namespace JointGeometry.Triangle

private def edge (v : Fin 3 → Plane) (i : Fin 3) : Plane := v (finRotate 3 i) - v i

private def area (v : Fin 3 → Plane) : ℝ := det (v 1 - v 0) (v 2 - v 0)

private def height (v : Fin 3 → Plane) (i : Fin 3) (x : Plane) : ℝ :=
  det (edge v i) (x - v i)

private def inside (v : Fin 3 → Plane) : Set Plane := {x | ∀ i, 0 < height v i x}
private def closed (v : Fin 3 → Plane) : Set Plane := {x | ∀ i, 0 ≤ height v i x}

private def center (v : Fin 3 → Plane) : Plane := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)

private lemma height_combo (v : Fin 3 → Plane) (i : Fin 3) (a b : ℝ) (x y : Plane)
    (h : a + b = 1) :
    height v i (a • x + b • y) = a * height v i x + b * height v i y := by
  unfold height det
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination
    ((edge v i) 0 * (v i) 1 - (edge v i) 1 * (v i) 0) * h

private lemma height_side (v : Fin 3 → Plane) (i : Fin 3) (s : ℝ) :
    height v i (side v i s) = 0 ∧
    height v (finRotate 3 i) (side v i s) = (1 - s) * area v ∧
    height v (finRotate 3 (finRotate 3 i)) (side v i s) = s * area v := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [side, height, edge, area, det] <;> ring

private lemma height_sum (v : Fin 3 → Plane) (x : Plane) :
    height v 0 x + height v 1 x + height v 2 x = area v := by
  simp [height, edge, area, det]
  ring

private lemma height_center (v : Fin 3 → Plane) (i : Fin 3) :
    height v i (center v) = area v / 3 := by
  fin_cases i <;>
    simp [center, height, edge, area, det] <;> ring

private lemma height_continuous (v : Fin 3 → Plane) (i : Fin 3) :
    Continuous (height v i) := by
  unfold height det
  simp only [PiLp.sub_apply]
  have hc (j : Fin 2) : Continuous (fun x : Plane => x j) := PiLp.continuous_apply _ _ j
  fun_prop

private lemma inside_open (v : Fin 3 → Plane) : IsOpen (inside v) := by
  have h : inside v = ⋂ i, {x | 0 < height v i x} := by ext x; simp [inside]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (height_continuous v i)

private lemma inside_convex (v : Fin 3 → Plane) : Convex ℝ (inside v) := by
  intro x hx y hy a b ha hb hab i
  rw [height_combo v i a b x y hab]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    simpa [hab] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

private lemma closed_convex (v : Fin 3 → Plane) : Convex ℝ (closed v) := by
  intro x hx y hy a b ha hb hab i
  rw [height_combo v i a b x y hab]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private lemma closed_eq_hull (v : Fin 3 → Plane) (hv : 0 < area v) :
    closed v = convexHull ℝ (range v) := by
  apply Subset.antisymm _ (convexHull_min _ (closed_convex v))
  · intro x hx
    let w : Fin 3 → ℝ := fun i => height v (finRotate 3 i) x / area v
    have hw : ∑ i, w i = 1 := by
      simp [Fin.sum_univ_three, w]
      rw [← add_div, ← add_div]
      apply (div_eq_iff (ne_of_gt hv)).mpr
      linarith [height_sum v x]
    have hm := affineCombination_mem_convexHull
      (s := Finset.univ) (v := v) (w := w)
      (fun i _ => div_nonneg (hx _) hv.le) hw
    rw [affineCombination_eq_centerMass hw, Finset.centerMass_eq_of_sum_1 _ _ hw] at hm
    convert hm using 1
    apply PiLp.ext
    intro j
    fin_cases j <;>
      simp [Fin.sum_univ_three, w, height, edge, det] <;>
      field_simp [ne_of_gt hv] <;> simp only [area, det, PiLp.sub_apply] <;> ring
  · rintro _ ⟨i, rfl⟩ j
    fin_cases i <;> fin_cases j <;>
      simp [height, edge, det] <;>
      simp only [area, det, PiLp.sub_apply] at hv <;> nlinarith only [hv]

private lemma center_mem (v : Fin 3 → Plane) (hv : 0 < area v) :
    center v ∈ inside v := fun i => by rw [height_center]; positivity

private lemma near_pos (f : ℝ → Plane) (hf : ContinuousAt f 0)
    {N : Set Plane} (hN : IsOpen N) (h0 : f 0 ∈ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s, 0 < s → s < ε → f s ∈ N := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hf (hN.mem_nhds h0))
  refine ⟨ε, hε, fun s hs hsε => hsub ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs] using hsε

private lemma ray_height (v : Fin 3 → Plane) (p : Plane) (i : Fin 3) (s : ℝ) :
    height v i ((1 - s) • p + s • center v) =
      (1 - s) * height v i p + s * (area v / 3) := by
  rw [height_combo v i _ _ _ _ (by ring), height_center]

private lemma inside_subset_closed (v : Fin 3 → Plane) : inside v ⊆ closed v := by
  intro x hx i
  exact (hx i).le

private lemma closure_inside (v : Fin 3 → Plane) (hv : 0 < area v) :
    closure (inside v) = closed v := by
  apply Subset.antisymm
  · apply closure_minimal (inside_subset_closed v)
    rw [closed_eq_hull v hv]
    exact (finite_range v).isCompact_convexHull ℝ |>.isClosed
  · intro p hp
    apply mem_closure_iff.2
    intro O hO hOp
    let f : ℝ → Plane := fun s => (1 - s) • p + s • center v
    obtain ⟨ε, hε, hsub⟩ := near_pos f (by dsimp [f]; fun_prop) hO (by simpa [f])
    let s := min ε 1 / 2
    have hs : 0 < s := by positivity
    have hsε : s < ε := by dsimp [s]; linarith [min_le_left ε (1 : ℝ)]
    have hs1 : s < 1 := by dsimp [s]; linarith [min_le_right ε (1 : ℝ)]
    refine ⟨f s, hsub s hs hsε, fun i => ?_⟩
    rw [ray_height]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hp i)) (by positivity)

private lemma interior_closed (v : Fin 3 → Plane) (hv : 0 < area v) :
    interior (closed v) = inside v := by
  apply Subset.antisymm _ (interior_maximal (inside_subset_closed v) (inside_open v))
  intro p hp i
  by_contra! hi
  have hz := le_antisymm hi (interior_subset hp i)
  let f : ℝ → Plane := fun s => (1 + s) • p + (-s) • center v
  obtain ⟨ε, hε, hsub⟩ :=
    near_pos f (by dsimp [f]; fun_prop) isOpen_interior (by simpa [f] using hp)
  have hle := interior_subset (hsub (ε / 2) (by positivity) (by linarith)) i
  change 0 ≤ height v i ((1 + ε / 2) • p + (-(ε / 2)) • center v) at hle
  rw [height_combo v i _ _ _ _ (by ring), hz, height_center] at hle
  exact (not_le_of_gt (by positivity : 0 < ε / 2 * (area v / 3)))
    (by linarith)

/-- Representatives of the three initial times in the real interval. -/
private def start (i : Fin 3) : ℝ := (i.val : ℝ) / 3

private def line (v : Fin 3 → Plane) (i : Fin 3) (a t : ℝ) : Plane :=
  side v i (3 * (t - a))

private lemma side_zero (v : Fin 3 → Plane) (i : Fin 3) : side v i 0 = v i := by
  simp [side]

private lemma side_one (v : Fin 3 → Plane) (i : Fin 3) :
    side v i 1 = v (finRotate 3 i) := by
  simp [side, add_sub_cancel]

private lemma line_smooth (v : Fin 3 → Plane) (i : Fin 3) (a : ℝ) :
    ContDiff ℝ ∞ (line v i a) := by
  unfold line side
  fun_prop

private def traverse (v : Fin 3 → Plane) (t : ℝ) : Plane :=
  if t ≤ 1/3 then line v 0 0 t
  else if t ≤ 2/3 then line v 1 (1/3) t
  else line v 2 (2/3) t

private lemma traverse_slot (v : Fin 3 → Plane) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (start i) (start i + 1/3)) :
    traverse v t = line v i (start i) t := by
  fin_cases i
  · have ht' : t ≤ 1/3 := by simpa [start] using ht.2
    rw [traverse, ite_eq_left ht']
    norm_num [start]
  · have ht' : 1/3 ≤ t ∧ t ≤ 2/3 := by
      constructor <;> norm_num [start] at ht ⊢ <;> linarith [ht.1, ht.2]
    rcases ht'.1.eq_or_lt with he | he
    · subst t
      norm_num [traverse, start, line, side_zero, side_one]
    · rw [traverse, ite_eq_right (not_le.mpr he), ite_eq_left ht'.2]
      norm_num [start]
  · have ht' : 2/3 ≤ t := by simpa [start] using ht.1
    have hh : ¬ t ≤ 1/3 := by linarith
    rcases ht'.eq_or_lt with he | he
    · subst t
      norm_num [traverse, start, line, side_zero, side_one]
    · rw [traverse, ite_eq_right hh, ite_eq_right (not_le.mpr he)]
      rfl

private lemma traverse_closed (v : Fin 3 → Plane) : traverse v 0 = traverse v 1 := by
  norm_num [traverse, line, side_zero, side_one]

private lemma traverse_continuous (v : Fin 3 → Plane) :
    ContinuousOn (traverse v) (Icc 0 1) := by
  have cover : Icc (0 : ℝ) 1 =
      (Icc (start 0) (start 0 + 1/3) ∪ Icc (start 1) (start 1 + 1/3)) ∪
        Icc (start 2) (start 2 + 1/3) := by
    ext t
    simp only [mem_Icc, mem_union, start]
    norm_num
    constructor <;> intro h
    · by_cases h₁ : t ≤ 1/3
      · exact Or.inl (Or.inl ⟨h.1, h₁⟩)
      · by_cases h₂ : t ≤ 2/3
        · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inr ⟨by linarith, by linarith [h.2]⟩
    · rcases h with (h | h) | h <;> constructor <;> linarith [h.1, h.2]
  rw [cover]
  have hc (i : Fin 3) : ContinuousOn (traverse v) (Icc (start i) (start i + 1/3)) :=
    (line_smooth v i (start i)).continuous.continuousOn.congr (fun _ ht => traverse_slot v i ht)
  exact ((hc 0).union_of_isClosed (hc 1) isClosed_Icc isClosed_Icc).union_of_isClosed
    (hc 2) (isClosed_Icc.union isClosed_Icc) isClosed_Icc

private def param (v : Fin 3 → Plane) : C(ParameterCircle, Plane) :=
  ⟨AddCircle.liftIco 1 0 (traverse v),
    AddCircle.liftIco_zero_continuous (traverse_closed v) (traverse_continuous v)⟩

private lemma lift_eq_traverse (v : Fin 3 → Plane) {t : ℝ} (ht : t ∈ Icc 0 1) :
    realLift (param v) t = traverse v t := by
  change AddCircle.liftIco 1 0 (traverse v) (t : ParameterCircle) = traverse v t
  rcases ht.2.eq_or_lt with rfl | ht'
  · have h : ((1 : ℝ) : ParameterCircle) = (0 : ℝ) := by simp [AddCircle.coe_period]
    rw [h]
    exact (AddCircle.liftIco_zero_coe_apply (show (0:ℝ) ∈ Ico 0 1 by norm_num)).trans
      (traverse_closed v)
  · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, ht'⟩

private lemma lift_slot (v : Fin 3 → Plane) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (start i) (start i + 1/3)) :
    realLift (param v) t = line v i (start i) t := by
  rw [lift_eq_traverse v, traverse_slot v i ht]
  have hi' : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have h0 : 0 ≤ start i := by unfold start; positivity
  have h1 : start i + 1/3 ≤ 1 := by dsimp [start]; linarith
  exact ⟨h0.trans ht.1, ht.2.trans h1⟩

private lemma slot_cover {q : ℝ} (hq : q ∈ Ico 0 1) :
    ∃ i : Fin 3, q ∈ Ico (start i) (start i + 1/3) := by
  by_cases h₁ : q < 1/3
  · exact ⟨0, by simpa [start] using And.intro hq.1 h₁⟩
  by_cases h₂ : q < 2/3
  · refine ⟨1, ?_⟩
    norm_num [start, mem_Ico]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨2, ?_⟩
    norm_num [start, mem_Ico]
    exact ⟨by linarith, by linarith [hq.2]⟩

private lemma param_has_side (v : Fin 3 → Plane) (q : ParameterCircle) :
    ∃ (i : Fin 3) (s : ℝ), s ∈ Ico 0 1 ∧
      q = ((start i + s / 3 : ℝ) : ParameterCircle) ∧ param v q = side v i s := by
  let t := AddCircle.equivIco (1:ℝ) 0 q
  have ht : (t : ℝ) ∈ Ico 0 1 := by simpa using t.property
  obtain ⟨i, hi⟩ := slot_cover ht
  let s := 3 * ((t : ℝ) - start i)
  have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [hi.1],
    by dsimp [s]; linarith [hi.2]⟩
  have hq : ((t : ℝ) : ParameterCircle) = q := AddCircle.coe_equivIco
  refine ⟨i, s, hs, ?_, ?_⟩
  · rw [show start i + s / 3 = (t : ℝ) by dsimp [s]; ring, hq]
  · have he := lift_slot v i (Ico_subset_Icc_self hi)
    rwa [realLift, hq] at he

private lemma param_injective (v : Fin 3 → Plane) (hv : 0 < area v) :
    Function.Injective (param v) := by
  intro q r h
  obtain ⟨i, s, hs, hq, heq⟩ := param_has_side v q
  obtain ⟨j, t, ht, hr, her⟩ := param_has_side v r
  rw [heq, her] at h
  have hsi := height_side v i s
  have htj := height_side v j t
  have hij : j = i ∨ j = finRotate 3 i ∨ i = finRotate 3 j := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hij with rfl | rfl | rfl
  · have he := congrArg (height v (finRotate 3 (finRotate 3 j))) h
    rw [hsi.2.2, htj.2.2] at he
    rw [hq, hr, (mul_right_cancel₀ hv.ne' he)]
  · have he := congrArg (height v (finRotate 3 i)) h
    rw [hsi.2.1, htj.1] at he
    exact False.elim ((mul_pos (sub_pos.mpr hs.2) hv).ne' he)
  · have he := congrArg (height v (finRotate 3 j)) h
    rw [hsi.1, htj.2.1] at he
    exact False.elim ((mul_pos (sub_pos.mpr ht.2) hv).ne' he.symm)


private lemma det_edges (v : Fin 3 → Plane) (i : Fin 3) :
    det (edge v i) (edge v (finRotate 3 i)) = area v := by
  fin_cases i <;> simp [edge, area, det] <;> ring

private lemma edge_ne (v : Fin 3 → Plane) (hv : 0 < area v) (i : Fin 3) :
    edge v i ≠ 0 := by
  intro h
  have hd := det_edges v i
  rw [h] at hd
  simp [det] at hd
  linarith

private lemma normalize_noncusp {u w : Plane} (hd : det u w ≠ 0) :
    NormedSpace.normalize u ≠ -NormedSpace.normalize w := by
  have hw : w ≠ 0 := by
    rintro rfl
    exact hd (by simp [det])
  intro h
  have he := congrArg (det u) h
  have hz : det u (-NormedSpace.normalize w) = -(‖w‖⁻¹ * det u w) := by
    simp [NormedSpace.normalize, det]
    ring
  rw [hz] at he
  have h0 : det u (NormedSpace.normalize u) = 0 := by
    simp [NormedSpace.normalize, det]
    ring
  rw [h0, eq_comm, neg_eq_zero] at he
  exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw)) hd) he

private lemma line_deriv (v : Fin 3 → Plane) (i : Fin 3) (a t : ℝ) :
    HasDerivAt (line v i a) ((3 : ℝ) • edge v i) t := by
  have ha : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id t).sub_const a
  have h : HasDerivAt (fun x : ℝ => 3 * (x - a)) 3 t := by
    simpa only [mul_one] using HasDerivAt.const_mul (3 : ℝ) ha
  exact HasDerivAt.const_add (v i) (h.smul_const (edge v i))

private lemma lift_slot_shift (v : Fin 3 → Plane) (i : Fin 3) {a t : ℝ}
    (ha : (a : ParameterCircle) = 0)
    (ht : t ∈ Icc (start i + a) (start i + a + 1/3)) :
    realLift (param v) t = line v i (start i + a) t := by
  have he := lift_slot v i (t := t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcoe : ((t - a : ℝ) : ParameterCircle) = (t : ParameterCircle) := by
    have h := AddCircle.coe_add (p := (1:ℝ)) (t - a) a
    rw [sub_add_cancel, ha, add_zero] at h
    exact h.symm
  unfold realLift at he ⊢
  rw [hcoe] at he
  rw [he]
  unfold line
  congr 2
  ring

private lemma shifted_representative {t q : ℝ}
    (hq : (q : ParameterCircle) = (t : ParameterCircle)) :
    ((t - q : ℝ) : ParameterCircle) = 0 := by
  have he := AddCircle.coe_add (p := (1:ℝ)) (t-q) q
  rw [sub_add_cancel, hq] at he
  exact (add_left_injective (t : ParameterCircle)) (by change _ + _ = 0 + _; rw [← he, zero_add])

private def knots : Finset ParameterCircle :=
  Finset.univ.image (fun i : Fin 3 => (start i : ParameterCircle))

private lemma smooth_parameter (v : Fin 3 → Plane) (t : ℝ)
    (ht : (t : ParameterCircle) ∉ knots) :
    ∃ (i : Fin 3) (a : ℝ), t ∈ Ioo (start i + a) (start i + a + 1/3) ∧
      realLift (param v) =ᶠ[𝓝 t] line v i (start i + a) := by
  let q := AddCircle.equivIco (1:ℝ) 0 (t : ParameterCircle)
  have hq : (q : ℝ) ∈ Ico 0 1 := by simpa using q.property
  have hc : ((q : ℝ) : ParameterCircle) = (t : ParameterCircle) := AddCircle.coe_equivIco
  obtain ⟨i, hi⟩ := slot_cover hq
  have hqstart : start i < (q : ℝ) := by
    refine hi.1.lt_of_ne fun h => ht ?_
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [h, hc]⟩
  let a : ℝ := t - q
  have ha := shifted_representative hc
  have hs : t ∈ Ioo (start i + a) (start i + a + 1/3) :=
    ⟨by dsimp [a]; linarith, by dsimp [a]; linarith [hi.2]⟩
  have hmem : ∀ᶠ z : ℝ in 𝓝 t, z ∈ Ioo (start i + a) (start i + a + 1/3) :=
    Ioo_mem_nhds hs.1 hs.2
  exact ⟨i, a, hs, hmem.mono fun _ hz =>
    lift_slot_shift v i ha (Ioo_subset_Icc_self hz)⟩

private lemma join_of_slots (v : Fin 3 → Plane) (hv : 0 < area v) (t : ℝ)
    (i j : Fin 3) (a b : ℝ) (ha : (a : ParameterCircle) = 0)
    (hb : (b : ParameterCircle) = 0)
    (hl : start i + a < t ∧ t ≤ start i + a + 1/3)
    (hr : start j + b ≤ t ∧ t < start j + b + 1/3)
    (hij : j = i ∨ j = finRotate 3 i) :
    HasRegularNoncuspidalJoin (param v) t := by
  let δ := min (t - (start i + a)) (start j + b + 1/3 - t)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hl.1) (sub_pos.mpr hr.2)
  have hlδ : δ ≤ t - (start i + a) := min_le_left _ _
  have hrδ : δ ≤ start j + b + 1/3 - t := min_le_right _ _
  refine ⟨δ, line v i (start i + a), line v j (start j + b), hδ,
    (line_smooth ..).contDiffOn, (line_smooth ..).contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (lift_slot_shift v i ha ⟨by linarith [hs.1], hs.2.trans hl.2⟩).symm
  · intro s hs
    exact (lift_slot_shift v j hb ⟨hr.1.trans hs.1, by linarith [hs.2]⟩).symm
  · rw [(line_deriv ..).deriv]
    exact smul_ne_zero (by norm_num) (edge_ne v hv i)
  · rw [(line_deriv ..).deriv]
    exact smul_ne_zero (by norm_num) (edge_ne v hv j)
  · rw [(line_deriv ..).deriv, (line_deriv ..).deriv]
    simp only [NormedSpace.normalize_smul_of_pos (by norm_num : (0:ℝ) < 3)]
    rcases hij with rfl | rfl
    · intro he
      have hz : NormedSpace.normalize (edge v j) = 0 := by
        have hsum := congrArg (fun x => NormedSpace.normalize (edge v j) + x) he
        rw [add_neg_cancel, ← two_smul ℝ] at hsum
        exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
      exact edge_ne v hv j ((NormedSpace.normalize_eq_zero_iff _).mp hz)
    · exact normalize_noncusp (by rw [det_edges]; exact hv.ne')

private lemma regular_parameter (v : Fin 3 → Plane) (hv : 0 < area v) (t : ℝ) :
    HasRegularNoncuspidalJoin (param v) t := by
  let q := AddCircle.equivIco (1:ℝ) 0 (t : ParameterCircle)
  have hq : (q : ℝ) ∈ Ico 0 1 := by simpa using q.property
  have hc : ((q : ℝ) : ParameterCircle) = (t : ParameterCircle) := AddCircle.coe_equivIco
  let a : ℝ := t - q
  have ha : (a : ParameterCircle) = 0 := shifted_representative hc
  have ht : (q : ℝ) + a = t := by dsimp [a]; ring
  obtain ⟨i, hi⟩ := slot_cover hq
  rcases hi.1.eq_or_lt with he | he
  · have hk : start i + a = t := by rw [he, ht]
    fin_cases i
    · have ha' : ((a - 1 : ℝ) : ParameterCircle) = 0 := by
        have h := AddCircle.coe_add (p := (1:ℝ)) (a - 1) 1
        rw [sub_add_cancel, AddCircle.coe_period, add_zero] at h
        exact h.symm.trans ha
      apply join_of_slots v hv t 2 0 (a - 1) a ha' ha _ _ (Or.inr rfl)
      all_goals norm_num [start] at hk ⊢; constructor <;> linarith
    · apply join_of_slots v hv t 0 1 a a ha ha _ _ (Or.inr rfl)
      all_goals norm_num [start] at hk ⊢; constructor <;> linarith
    · apply join_of_slots v hv t 1 2 a a ha ha _ _ (Or.inr rfl)
      all_goals norm_num [start] at hk ⊢; constructor <;> linarith
  · apply join_of_slots v hv t i i a a ha ha _ _ (Or.inl rfl)
    all_goals constructor <;> linarith [hi.2]

private def curve (v : Fin 3 → Plane) (hv : 0 < area v) : RegularJordanCurve where
  parametrization := param v
  injective := param_injective v hv
  joins := knots
  smooth_off_joins t ht := by
    obtain ⟨i, a, _, he⟩ := smooth_parameter v t ht
    exact (line_smooth v i (start i + a)).contDiffAt.congr_of_eventuallyEq he
  regular_joins := regular_parameter v hv


private lemma eq_of_heights (v : Fin 3 → Plane) (hv : 0 < area v) {x y : Plane}
    (h : ∀ i, height v i x = height v i y) : x = y := by
  have h₀ := h 0
  have h₂ := h 2
  have hdet : ∀ j : Fin 2, area v * (x j - y j) = 0 := by
    intro j
    simp [height, edge, det] at h₀ h₂
    fin_cases j
    · change area v * (x 0 - y 0) = 0
      simp only [area, det, PiLp.sub_apply]
      linear_combination (v 2 0 - v 0 0) * h₀ + (v 1 0 - v 0 0) * h₂
    · change area v * (x 1 - y 1) = 0
      simp only [area, det, PiLp.sub_apply]
      linear_combination (v 2 1 - v 0 1) * h₀ + (v 1 1 - v 0 1) * h₂
  exact PiLp.ext fun j => sub_eq_zero.mp ((mul_eq_zero.mp (hdet j)).resolve_left hv.ne')

private lemma cycle_cover (i j : Fin 3) :
    j = i ∨ j = finRotate 3 i ∨ j = finRotate 3 (finRotate 3 i) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycle_sum (v : Fin 3 → Plane) (i : Fin 3) (x : Plane) :
    height v i x + height v (finRotate 3 i) x + height v (finRotate 3 (finRotate 3 i)) x =
      area v := by
  fin_cases i
  all_goals have h := height_sum v x
  · exact h
  · change height v 1 x + height v 2 x + height v 0 x = _
    linarith
  · change height v 2 x + height v 0 x + height v 1 x = _
    linarith

private lemma trace_eq_frontier (v : Fin 3 → Plane) (hv : 0 < area v) :
    (curve v hv).trace = frontier (inside v) := by
  rw [frontier, (inside_open v).interior_eq, closure_inside v hv]
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨i, s, hs, _, he⟩ := param_has_side v q
    change param v q ∈ closed v \ inside v
    rw [he]
    have h := height_side v i s
    refine ⟨fun j => ?_, fun hh => (lt_irrefl _ (h.1 ▸ hh i))⟩
    rcases cycle_cover i j with rfl | rfl | rfl
    · rw [h.1]
    · rw [h.2.1]
      exact mul_nonneg (by linarith [hs.2]) hv.le
    · rw [h.2.2]
      exact mul_nonneg hs.1 hv.le
  · rintro ⟨hp, hn⟩
    change ¬ ∀ i, 0 < height v i p at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hz := le_antisymm hi (hp i)
    let s := height v (finRotate 3 (finRotate 3 i)) p / area v
    have hs : s ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (hp _) hv.le, (div_le_one hv).mpr ?_⟩
      linarith [cycle_sum v i p, hp (finRotate 3 i)]
    have h := height_side v i s
    have hm : s * area v = height v (finRotate 3 (finRotate 3 i)) p :=
      div_mul_cancel₀ _ hv.ne'
    have he : side v i s = p := by
      apply eq_of_heights v hv
      intro j
      rcases cycle_cover i j with rfl | rfl | rfl
      · exact h.1.trans hz.symm
      · rw [h.2.1, sub_mul, one_mul, hm]
        linarith [cycle_sum v i p]
      · exact h.2.2.trans hm
    let q : ℝ := start i + s / 3
    have hq : q ∈ Icc (start i) (start i + 1/3) :=
      ⟨by dsimp [q]; linarith [hs.1], by dsimp [q]; linarith [hs.2]⟩
    refine ⟨(q : ParameterCircle), ?_⟩
    change realLift (param v) q = p
    rw [lift_slot v i hq, ← he]
    unfold line
    rw [show 3 * (q - start i) = s by dsimp [q]; ring]

private lemma convex_negative (v : Fin 3 → Plane) (i : Fin 3) :
    Convex ℝ {p : Plane | height v i p < 0} := by
  intro x hx y hy a b ha hb hab
  change height v i (a • x + b • y) < 0
  rw [height_combo v i a b x y hab]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    simpa [hab] using hy
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.le)

private lemma one_sided (v : Fin 3 → Plane) (hv : 0 < area v) :
    LocallyOneSided (inside v) := by
  intro p hp O hO hpO
  have hpC : p ∈ closure (inside v) := frontier_subset_closure hp
  have hpK : p ∈ closed v := closure_inside v hv ▸ hpC
  have hpU : p ∉ inside v := by simpa only [(inside_open v).interior_eq] using hp.2
  have hz : ∃ i, height v i p = 0 := by
    change ¬ ∀ i, 0 < height v i p at hpU
    push Not at hpU
    obtain ⟨i, hi⟩ := hpU
    exact ⟨i, le_antisymm hi (hpK i)⟩
  let Z := {i : Fin 3 // height v i p = 0}
  let P := {i : Fin 3 // 0 < height v i p}
  let W : Set Plane := O ∩ ⋂ i : P, {x | 0 < height v i.val x}
  have hW : IsOpen W :=
    hO.inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (height_continuous v i.val))
  have hpW : p ∈ W := ⟨hpO, mem_iInter.mpr fun i => i.property⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hW p hpW
  let N := Metric.ball p δ
  have hN : IsOpen N := Metric.isOpen_ball
  have hpN : p ∈ N := Metric.mem_ball_self hδ
  refine ⟨N, hN, hpN, fun x hx => (hsub hx).1, ?_, ?_⟩
  · exact ⟨mem_closure_iff.mp hpC N hN hpN,
      ((convex_ball p δ).inter (inside_convex v)).isPreconnected⟩
  · rw [closure_inside v hv]
    -- The ball keeps every side inequality that is strict at p strict.
    -- The remaining exterior half-spaces all meet on the ray away from the centroid.
    let U : Z → Set Plane := fun i => N ∩ {x | height v i.val x < 0}
    have hU : N \ closed v = ⋃ i, U i := by
      ext x
      rw [Set.mem_sdiff, mem_iUnion]
      constructor
      · rintro ⟨hx, hK⟩
        change ¬ ∀ i, 0 ≤ height v i x at hK
        push Not at hK
        obtain ⟨i, hi⟩ := hK
        have hzi : height v i p = 0 := by
          by_contra hne
          have hpos : 0 < height v i p := (hpK i).lt_of_ne (Ne.symm hne)
          exact hi.not_ge (((mem_iInter.mp (hsub hx).2) ⟨i, hpos⟩).le)
        exact ⟨⟨i, hzi⟩, hx, hi⟩
      · rintro ⟨i, hx, hi⟩
        exact ⟨hx, fun hK => hi.not_ge (hK i.val)⟩
    let f : ℝ → Plane := fun s => (1 + s) • p + (-s) • center v
    obtain ⟨ε, hε, hf⟩ :=
      near_pos f (by dsimp [f]; fun_prop) hN (by simpa [f] using hpN)
    have hall : f (ε / 2) ∈ ⋂ i, U i := by
      apply mem_iInter.mpr
      intro i
      refine ⟨hf _ (by positivity) (by linarith), ?_⟩
      change height v i.val ((1 + ε / 2) • p + (-(ε / 2)) • center v) < 0
      rw [height_combo v i.val _ _ _ _ (by ring), i.property, height_center]
      have hh : 0 < ε / 2 * (area v / 3) := by positivity
      linarith
    obtain ⟨i, hi⟩ := hz
    rw [hU]
    exact ⟨⟨_, mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iInter.mp hall _⟩⟩,
      isPreconnected_iUnion ⟨_, hall⟩ fun j =>
        ((convex_ball p δ).inter (convex_negative v j.val)).isPreconnected⟩


private lemma height_left (v : Fin 3 → Plane) (i : Fin 3) (s r : ℝ) :
    height v i (side v i s + r • quarterTurn ((3 : ℝ) • edge v i)) =
      3 * r * (((edge v i) 0)^2 + ((edge v i) 1)^2) := by
  simp [height, side, quarterTurn, det, edge]
  ring

private lemma edge_sq_pos (v : Fin 3 → Plane) (hv : 0 < area v) (i : Fin 3) :
    0 < ((edge v i) 0)^2 + ((edge v i) 1)^2 := by
  have hn := edge_ne v hv i
  by_contra! h
  have h₀ : (edge v i) 0 = 0 := by nlinarith [sq_nonneg ((edge v i) 1)]
  have h₁ : (edge v i) 1 = 0 := by nlinarith [sq_nonneg ((edge v i) 0)]
  apply hn
  exact PiLp.ext (fun j => by fin_cases j <;> assumption)

private lemma inside_left (v : Fin 3 → Plane) (hv : 0 < area v) :
    HasSideOnLeft (inside v) (curve v hv) 1 := by
  intro t ht
  obtain ⟨i, a, hs, he⟩ := smooth_parameter v t ht
  have hd := ((line_deriv v i (start i + a) t).congr_of_eventuallyEq he).deriv
  have hp := he.eq_of_nhds
  let s := 3 * (t - (start i + a))
  have hs₀ : 0 < s := by dsimp [s]; linarith [hs.1]
  have hs₁ : s < 1 := by dsimp [s]; linarith [hs.2]
  let f : ℝ → Plane := fun r => side v i s + r • quarterTurn ((3 : ℝ) • edge v i)
  let W : Set Plane := ⋂ j : {j : Fin 3 // j ≠ i}, {x | 0 < height v j.val x}
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (height_continuous v j.val)
  have h0 : f 0 ∈ W := by
    apply mem_iInter.mpr
    intro j
    have h := height_side v i s
    change 0 < height v j.val (f 0)
    simp only [f, zero_smul, add_zero]
    rcases cycle_cover i j.val with hj | hj | hj
    · exact (j.property hj).elim
    · rw [hj, h.2.1]
      exact mul_pos (sub_pos.mpr hs₁) hv
    · rw [hj, h.2.2]
      exact mul_pos hs₀ hv
  obtain ⟨ε, hε, hsub⟩ := near_pos f (by dsimp [f]; fun_prop) hW h0
  refine ⟨ε, hε, fun r hr hrε => ?_⟩
  change realLift (param v) t +
    r • ((1:ℝ) • quarterTurn (deriv (realLift (param v)) t)) ∈ inside v
  rw [hp, hd, one_smul]
  change f r ∈ inside v
  intro j
  by_cases hj : j = i
  · subst j
    dsimp only [f]
    rw [height_left]
    exact mul_pos (by positivity) (edge_sq_pos v hv i)
  · exact mem_iInter.mp (hsub r hr hrε) ⟨j, hj⟩

private lemma side_deriv (v : Fin 3 → Plane) (i : Fin 3) (t : ℝ) :
    HasDerivAt (side v i) (edge v i) t := by
  have h : HasDerivAt (fun x : ℝ => x • edge v i) (edge v i) t := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (edge v i)
  exact HasDerivAt.const_add (v i) h

private def presentation (v : Fin 3 → Plane) (hv : 0 < area v) :
    ArcPresentation (curve v hv) where
  count := 3
  positive := by decide
  time j := (j.val : ℝ) / 3
  strictMono := by
    intro j k hj
    exact div_lt_div_of_pos_right (by exact_mod_cast (show j.val < k.val from hj)) (by norm_num)
  first := by norm_num
  last := by norm_num
  arc := side v
  agrees i t ht := by
    change side v i t = realLift (param v)
      ((i.castSucc.val : ℝ) / 3 + ((i.succ.val : ℝ) / 3 - (i.castSucc.val : ℝ) / 3) * t)
    have he (i : Fin 3) :
        (i.castSucc.val : ℝ) / 3 + ((i.succ.val : ℝ) / 3 - (i.castSucc.val : ℝ) / 3) * t =
          start i + t / 3 := by
      simp only [start, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, lift_slot v i ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    unfold line
    rw [show 3 * (start i + t / 3 - start i) = t by ring]
  smooth i := by
    refine ⟨1, by norm_num, ContDiff.contDiffOn ?_⟩
    unfold side
    fun_prop
  regular i t _ := by
    rw [(side_deriv v i t).deriv]
    exact edge_ne v hv i
  noncuspidal i := by
    simp only [(side_deriv v _ _).deriv]
    exact normalize_noncusp (by rw [det_edges]; exact hv.ne')

private def region (v : Fin 3 → Plane) (hv : 0 < area v) : PlanarRegion where
  domain := inside v
  open_domain := inside_open v
  connected_domain := ⟨⟨center v, center_mem v hv⟩, (inside_convex v).isPreconnected⟩
  compact_closure := by
    rw [closure_inside v hv, closed_eq_hull v hv]
    exact (finite_range v).isCompact_convexHull ℝ
  boundaryCount := 1
  boundaryCount_pos := by decide
  curve := fun _ => curve v hv
  disjoint_curves := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  boundary_eq := by
    change frontier (inside v) = ⋃ _ : Fin 1, (curve v hv).trace
    rw [← trace_eq_frontier v hv, iUnion_const]
  one_sided := one_sided v hv

theorem triangleRegion : Expected.triangleRegion := by
  intro v hv
  refine ⟨region v hv, rfl, ?_, ?_, ?_, presentation v hv, rfl, fun _ => rfl, fun _ => rfl⟩
  · change inside v = interior (convexHull ℝ (range v))
    rw [← closed_eq_hull v hv, interior_closed v hv]
  · change closure (inside v) = convexHull ℝ (range v)
    rw [closure_inside v hv, closed_eq_hull v hv]
  · exact fun _ => ⟨Or.inl rfl, inside_left v hv⟩

end JointGeometry.Triangle
