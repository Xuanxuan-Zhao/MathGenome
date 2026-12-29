import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.NagumoIteration
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D01_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter MeasureTheory
open scoped Topology
namespace FourVolumes.EQ02.Iteration
universe u

private theorem halfLine : SolutionInterval (Ici (0 : ℝ)) :=
  ⟨ordConnected_Ici, 0, self_mem_Ici, 1, (show (0:ℝ) ≤ 1 by norm_num), zero_ne_one⟩

private theorem root_pos_side {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    cubeField t x = x ^ (1/3 : ℝ) := by
  simp [cubeField, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]

private theorem cube_zero (t : ℝ) : cubeField t 0 = 0 := by simp [cubeField]

private theorem cube_identity (t x : ℝ) : cubeField t x ^ 3 = x := by
  have h (y : ℝ) (hy : 0 ≤ y) : cubeField t y ^ 3 = y := by
    rw [root_pos_side hy, ← Real.rpow_mul_natCast hy]
    norm_num
  rcases le_total 0 x with hx|hx
  · exact h x hx
  have e : cubeField t x = -cubeField t (-x) := by simp [cubeField]
  rw [e, neg_pow, h _ (neg_nonneg.mpr hx)]
  norm_num

private theorem cube_cont : Continuous (Function.uncurry cubeField) := by
  unfold Function.uncurry cubeField
  exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))).sub
    (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num)))

private theorem still (n : ℕ) (t : ℝ) : paths cubeField n t = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [paths, ih, cube_zero]

private theorem branch_deriv (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt branch (cubeField t (branch t)) t := by
  have hu : 0 ≤ 2*t/3 := by positivity
  have d := (((hasDerivAt_id' t).const_mul 2).div_const 3).rpow_const
    (p := (3/2 : ℝ)) (Or.inr (by norm_num))
  unfold branch
  rw [root_pos_side (Real.rpow_nonneg hu _), ← Real.rpow_mul hu]
  convert d using 1
  norm_num

private theorem branch_ivp : ClassicalIVP univ cubeField (Ici 0) branch 0 0 := by
  have c : ContinuousOn branch (Ici 0) :=
    fun t ht => (branch_deriv t ht).continuousAt.continuousWithinAt
  refine ⟨⟨halfLine, fun _ _ => trivial, c,
    cube_cont.continuousOn.comp (continuousOn_id.prodMk c) (mapsTo_univ _ _),
    fun t ht => (branch_deriv t ht).hasDerivWithinAt⟩, self_mem_Ici, ?_⟩
  simp [branch, Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]

private theorem cancel_sq (t : ℝ) : 4/t * t^2 = 4*t := by
  by_cases h : t = 0
  · simp [h]
  field_simp

private theorem cycle_zero (x : ℝ) : cycleField 0 x = 0 := by simp [cycleField]

private theorem cycle_cont : ContinuousOn (Function.uncurry cycleField) (Ici 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ ht
  by_cases h : t = 0
  · subst t
    let S : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
    have c : Tendsto (fun p : ℝ × ℝ => 2*p.1) (𝓝[S] (0,x)) (𝓝 0) := by
      simpa [Pi.mul_def] using ((continuous_const.mul continuous_fst :
        Continuous (fun p : ℝ × ℝ => 2*p.1)).continuousWithinAt
          (s := S) (x := (0,x))).tendsto
    change Tendsto (Function.uncurry cycleField) (𝓝[S] (0,x)) (𝓝 (cycleField 0 x))
    rw [cycle_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun p : ℝ × ℝ => -(2*p.1)) (𝓝[S] (0,x)) (𝓝 0) by simpa using c.neg) c
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp' : 0 ≤ p.1 := hp.1
      change -(2*p.1) ≤ 2*p.1 - 4/p.1 * min (max p.2 0) (p.1^2)
      linarith [mul_le_mul_of_nonneg_left (min_le_right (max p.2 0) (p.1^2))
        (show 0 ≤ 4/p.1 by positivity), cancel_sq p.1]
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp' : 0 ≤ p.1 := hp.1
      exact sub_le_self _ (mul_nonneg (by positivity : 0 ≤ 4/p.1)
        (le_min (le_max_right _ _) (sq_nonneg _)))
  · apply ContinuousAt.continuousWithinAt
    unfold Function.uncurry cycleField
    fun_prop (disch := exact h)

private theorem parabola_ivp : ClassicalIVP univ cycleField (Ici 0) parabola 0 0 := by
  have c : Continuous parabola := by unfold parabola; fun_prop
  refine ⟨⟨halfLine, fun _ _ => trivial, c.continuousOn,
    cycle_cont.comp (continuousOn_id.prodMk c.continuousOn) (fun t ht => ⟨ht,trivial⟩),
    ?_⟩, self_mem_Ici, by simp [parabola]⟩
  intro t ht
  have e : cycleField t (parabola t) = 2*t/3 := by
    unfold cycleField parabola
    rw [max_eq_left (by positivity), min_eq_left (by linarith [sq_nonneg t]),
      ← mul_div_assoc, cancel_sq]
    ring
  rw [e]
  apply HasDerivAt.hasDerivWithinAt
  unfold parabola
  simpa using! ((hasDerivAt_pow 2 t).div_const 3)

private theorem segment {I : Set ℝ} {x : ℝ → ℝ}
    (hx : ClassicalIVP univ cycleField I x 0 0) {t : ℝ} (ht : t ∈ I) (hp : 0 < t) :
    ACIVP univ cycleField (uIcc 0 t) x 0 0 := by
  have sub := hx.1.1.1.uIcc_subset hx.2.1 ht
  have prim : PrimitiveOn I x (fun r => cycleField r (x r)) := by
    intro a ha b hb
    have h := hx.1.rebase ha
    exact ⟨h.2.2.2.2.1 a ha b hb, h.2.2.2.2.2 b hb⟩
  exact ⟨⟨⟨ordConnected_uIcc, 0, left_mem_uIcc, t, right_mem_uIcc, hp.ne⟩,
    fun _ _ => trivial, (ACVector.primitive_local prim sub).2,
    (ACVector.ac_of_primitive (prim 0 hx.2.1 t ht).1
      (fun r hr => (prim 0 hx.2.1 r (sub hr)).2)).2⟩, left_mem_uIcc, hx.2.2⟩

private theorem unique (I : Set ℝ) (x : ℝ → ℝ) (hx : ClassicalIVP univ cycleField I x 0 0)
    (t : ℝ) (ht : t ∈ I) (hp : 0 ≤ t) : x t = parabola t := by
  rcases hp.eq_or_lt with h|h
  · subst t
    exact hx.2.2.trans parabola_ivp.2.2.symm
  refine Merging.forward_unique (L := 0) (segment hx ht h)
    (segment parabola_ivp (show t ∈ Ici 0 from hp) h) ?_ t ⟨right_mem_uIcc,right_mem_uIcc⟩ hp
  filter_upwards [ae_restrict_mem (measurableSet_uIcc.inter measurableSet_uIcc)] with r hr
  have hr' : 0 ≤ r := ((uIcc_of_le hp ▸ hr.1 : r ∈ Icc 0 t)).1
  intro a b _ _ lt
  rw [zero_mul, sub_nonpos]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (min_le_min (max_le_max lt.le le_rfl) le_rfl) (by positivity : 0 ≤ 4/r)) _

private theorem twice (t : ℝ) : (∫ r in (0:ℝ)..t, 2*r) = t^2 := by
  have d (r : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*r) r := by
    simpa using hasDerivAt_pow 2 r
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (f' := fun r => 2*r) (fun r _ => d r)
    ((show Continuous (fun r : ℝ => 2*r) by fun_prop).intervalIntegrable _ _)

private theorem cycle (n : ℕ) (t : ℝ) :
    paths cycleField (2*n+1) t = t^2 ∧ paths cycleField (2*n+2) t = -(t^2) := by
  have down (m : ℕ) (h : ∀ r, paths cycleField m r = r^2) (u : ℝ) :
      paths cycleField (m+1) u = -(u^2) := by
    rw [paths, ← twice u, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp
    rw [h, cycleField, max_eq_left (sq_nonneg _), min_self, cancel_sq]
    ring
  have up : ∀ k : ℕ, ∀ r, paths cycleField (2*k+1) r = r^2 := by
    intro k
    induction k with
    | zero =>
      intro r
      simp [paths, cycleField, min_eq_left (sq_nonneg _), twice]
    | succ k ih =>
      intro r
      rw [paths, ← twice r]
      apply intervalIntegral.integral_congr
      intro y _
      change cycleField y (paths cycleField (2*(k+1)) y) = 2*y
      rw [show 2*(k+1) = 2*k+1+1 by omega, down _ ih, cycleField,
        max_eq_right (neg_nonpos.mpr (sq_nonneg _)), min_eq_left (sq_nonneg _)]
      ring
  exact ⟨up n t, down _ (up n) t⟩

private theorem diverges (t : ℝ) (ht : 0 < t) :
    ¬ ∃ l, Tendsto (fun n => paths cycleField n t) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  have sub (k : ℕ) : Tendsto (fun n : ℕ => 2*n+k) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have a : Tendsto (fun _ : ℕ => t^2) atTop (𝓝 l) :=
    (hl.comp (sub 1)).congr (fun n => (cycle n t).1)
  have b : Tendsto (fun _ : ℕ => -(t^2)) atTop (𝓝 l) :=
    (hl.comp (sub 2)).congr (fun n => (cycle n t).2)
  have e : t^2 = l := tendsto_nhds_unique tendsto_const_nhds a
  have d : -(t^2) = l := tendsto_nhds_unique tendsto_const_nhds b
  linarith [sq_pos_of_pos ht]

theorem iteration_and_uniqueness : iterationSpec.{u} := by
  refine ⟨⟨cube_cont, cube_identity, still, ?_, ?_, branch_ivp, ?_⟩,
    ⟨cycle_cont, cycle_zero, parabola_ivp, unique, fun n t _ => cycle n t, diverges⟩,
    @nagumoIteration.{u}⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun n t _ => by simpa [still] using hε
  · refine ⟨⟨halfLine, fun _ _ => trivial, continuousOn_const, ?_, ?_⟩, self_mem_Ici, rfl⟩
    · simp only [cube_zero]
      exact continuousOn_const
    · intro t _
      rw [cube_zero]
      exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · intro t ht
    unfold branch
    positivity

end FourVolumes.EQ02.Iteration
