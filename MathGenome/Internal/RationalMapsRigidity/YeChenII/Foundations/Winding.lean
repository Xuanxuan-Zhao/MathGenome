import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Winding
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.LocallyFinite
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.PuncturedDiskLoops

noncomputable section

open Set Metric unitInterval
open scoped ComplexConjugate BigOperators

namespace YeChenII

open WindingSpec

abbrev Loop_conditional : WindingSpec.Loop_type := WindingSpec.Loop

def windingNumber_conditional : windingNumber_type := WindingSpec.windingNumber

def concatLoop_conditional : concatLoop_type := concatLoop

private theorem period_ne_zero : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem integer_eq_of_period_eq {k l : ℤ}
    (h : (k : ℂ) * period = (l : ℂ) * period) : k = l := by
  exact_mod_cast mul_right_cancel₀ period_ne_zero h

private theorem exp_logLift (γ : WindingSpec.Loop ℂ) (a : ℂ) (h : Avoids γ a) (t : I) :
    Complex.exp (logLift γ a h t) = γ.val t - a :=
  congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts
    (puncturedPath γ a h) (Complex.log (γ.val 0 - a)) _) t)

private theorem eq_const_of_exp_const (L : C(I, ℂ)) (h : ∀ t, Complex.exp (L t) =
    Complex.exp (L 0)) (t : I) : L t = L 0 := by
  have he := Complex.isCoveringMap_exp.eq_of_comp_eq L.continuous
    (continuous_const (y := L 0)) (funext fun t => Subtype.ext (h t)) 0 rfl
  exact congrFun he t

theorem windingNumber_lift_conditional : windingNumber_lift_type := by
  intro γ a h L hL
  let M := logLift γ a h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (M 1) = Complex.exp (M 0) by
      rw [exp_logLift, exp_logLift, γ.property])
  have hperiod : M 1 - M 0 = (k : ℂ) * period := by
    rw [hk]
    push_cast [period]
    ring
  have him := congrArg Complex.im hperiod
  have harg : (M 1).im - (M 0).im = (k : ℝ) * (2 * Real.pi) := by
    simpa [period, Complex.mul_im, Complex.sub_im] using him
  have hw : windingNumber γ a h = k := by
    unfold windingNumber
    change ⌊((M 1).im - (M 0).im) / (2 * Real.pi)⌋ = k
    rw [harg, mul_div_cancel_right₀ _ (by positivity), Int.floor_intCast]
  have he (t : I) : Complex.exp ((L - M) t) = Complex.exp ((L - M) 0) := by
    change Complex.exp (L t - M t) = Complex.exp (L 0 - M 0)
    simp [Complex.exp_sub, hL, M, exp_logLift, sub_ne_zero.mpr (h t), sub_ne_zero.mpr (h 0)]
  have hdiff := eq_const_of_exp_const (L - M) he 1
  change L 1 - M 1 = L 0 - M 0 at hdiff
  rw [hw, ← hperiod]
  linear_combination hdiff

theorem windingNumber_argument_conditional : windingNumber_argument_type := by
  intro γ a h
  let L := logLift γ a h
  refine ⟨⟨fun t => (L t).im, Complex.continuous_im.comp L.continuous⟩, ?_, ?_⟩
  · intro t
    change γ.val t - a = (‖γ.val t - a‖ : ℂ) * Complex.exp (((L t).im : ℂ) * Complex.I)
    rw [← exp_logLift γ a h t]
    change Complex.exp (L t) = (‖Complex.exp (L t)‖ : ℂ) * _
    rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · have hi := congrArg Complex.im
      (windingNumber_lift_conditional γ a h L (exp_logLift γ a h))
    simpa [period, Complex.mul_im, Complex.sub_im, mul_comm] using hi

theorem windingNumber_homotopy_conditional : windingNumber_homotopy_type := by
  intro γ δ a hγ hδ H H₀ H₁ Hclosed Havoid
  let L := logLift γ a hγ
  let P : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨H p - a, sub_ne_zero.mpr (Havoid p)⟩,
      (H.continuous.sub continuous_const).subtype_mk _⟩
  have hp₀ (t : I) : P (0, t) = ⟨Complex.exp (L t), Complex.exp_ne_zero _⟩ :=
    Subtype.ext ((congrArg (· - a) (H₀ t)).trans (exp_logLift γ a hγ t).symm)
  let G := Complex.isCoveringMap_exp.liftHomotopy P L hp₀
  have hg (p : I × I) : Complex.exp (G p) = H p - a :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts P L hp₀) p)
  let D : C(I, ℂ) :=
    (G.comp ((ContinuousMap.id I).prodMk (.const I 1))) -
    (G.comp ((ContinuousMap.id I).prodMk (.const I 0)))
  have hde (s : I) : Complex.exp (D s) = 1 := by
    change Complex.exp (G (s, 1) - G (s, 0)) = 1
    rw [Complex.exp_sub, hg, hg, Hclosed, div_self (sub_ne_zero.mpr (Havoid (s, 0)))]
  have hend := eq_const_of_exp_const D (fun t => (hde t).trans (hde 0).symm) 1
  let L₀ := G.comp ((ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I))
  let L₁ := G.comp ((ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I))
  have he₀ (t : I) : Complex.exp (L₀ t) = γ.val t - a := (hg (0, t)).trans (by rw [H₀])
  have he₁ (t : I) : Complex.exp (L₁ t) = δ.val t - a := (hg (1, t)).trans (by rw [H₁])
  change L₁ 1 - L₁ 0 = L₀ 1 - L₀ 0 at hend
  rw [windingNumber_lift_conditional δ a hδ L₁ he₁,
      windingNumber_lift_conditional γ a hγ L₀ he₀] at hend
  exact (integer_eq_of_period_eq hend).symm

theorem windingNumber_mul_conditional : windingNumber_mul_type := by
  intro γ δ hγ hδ h
  let L := logLift γ 0 hγ
  let M := logLift δ 0 hδ
  have he (t : I) : Complex.exp ((L + M) t) = (mulLoop γ δ).val t - 0 := by
    change Complex.exp (L t + M t) = γ.val t * δ.val t - 0
    simp [L, M, Complex.exp_add, exp_logLift]
  have hsum := windingNumber_lift_conditional _ 0 h (L + M) he
  have hL := windingNumber_lift_conditional γ 0 hγ L (exp_logLift γ 0 hγ)
  have hM := windingNumber_lift_conditional δ 0 hδ M (exp_logLift δ 0 hδ)
  apply integer_eq_of_period_eq
  rw [← hsum, Int.cast_add, add_mul, ← hL, ← hM]
  change (L 1 + M 1) - (L 0 + M 0) = _
  ring

theorem windingNumber_pow_conditional : windingNumber_pow_type := by
  intro γ n hγ h
  let L := logLift γ 0 hγ
  let M := (ContinuousMap.const I (n : ℂ)) * L
  have he (t : I) : Complex.exp (M t) = (powLoop γ n).val t - 0 := by
    change Complex.exp ((n : ℂ) * L t) = γ.val t ^ n - 0
    simp [L, Complex.exp_nat_mul, exp_logLift]
  apply integer_eq_of_period_eq
  rw [← windingNumber_lift_conditional _ 0 h M he, Int.cast_mul, Int.cast_natCast, mul_assoc,
    ← windingNumber_lift_conditional γ 0 hγ L (exp_logLift γ 0 hγ)]
  change (n : ℂ) * L 1 - (n : ℂ) * L 0 = _
  ring

theorem windingNumber_zpow_conditional : windingNumber_zpow_type := by
  intro γ hγ n
  let L := logLift γ 0 hγ
  let M := ContinuousMap.const I (n : ℂ) * L
  have he (t : I) : Complex.exp (M t) = (zpowLoop γ hγ n).val t - 0 := by
    change Complex.exp ((n : ℂ) * L t) = γ.val t ^ n - 0
    simp [L, Complex.exp_int_mul, exp_logLift]
  apply integer_eq_of_period_eq
  rw [← windingNumber_lift_conditional _ 0 (zpowLoop_avoids γ hγ n) M he,
    Int.cast_mul, mul_assoc,
    ← windingNumber_lift_conditional γ 0 hγ L (exp_logLift γ 0 hγ)]
  change (n : ℂ) * L 1 - (n : ℂ) * L 0 = _
  ring

theorem windingNumber_conj_conditional : windingNumber_conj_type := by
  intro γ a hγ h
  let L := logLift γ a hγ
  let M : C(I, ℂ) := ⟨fun t => conj (L t), Complex.continuous_conj.comp L.continuous⟩
  have he (t : I) : Complex.exp (M t) = (conjLoop γ).val t - conj a := by
    change Complex.exp (conj (L t)) = conj (γ.val t) - conj a
    rw [Complex.exp_conj, exp_logLift, map_sub]
  apply integer_eq_of_period_eq
  rw [← windingNumber_lift_conditional _ _ h M he]
  change conj (L 1) - conj (L 0) = _
  rw [← map_sub, windingNumber_lift_conditional γ a hγ L (exp_logLift γ a hγ)]
  have hp : conj period = -period := by
    unfold period
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [map_mul, hp, map_intCast, Int.cast_neg, neg_mul, mul_neg]

theorem windingNumber_concat_conditional : windingNumber_concat_type := by
  intro γ δ h a hγ hδ hγδ
  let L := logLift γ a hγ
  let M := logLift δ a hδ
  let k := windingNumber γ a hγ
  let l := windingNumber δ a hδ
  have hL := windingNumber_lift_conditional γ a hγ L (exp_logLift γ a hγ)
  have hM := windingNumber_lift_conditional δ a hδ M (exp_logLift δ a hδ)
  have hstart : L 0 = M 0 := by
    change logLift γ a hγ 0 = logLift δ a hδ 0
    unfold logLift
    rw [Complex.isCoveringMap_exp.liftPath_zero, Complex.isCoveringMap_exp.liftPath_zero, h]
  let A : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  let B : Path (L 1) (M 1 + (k : ℂ) * period) := by
    refine ⟨M + ContinuousMap.const I ((k : ℂ) * period), ?_, rfl⟩
    change M 0 + (k : ℂ) * period = L 1
    rw [← hstart, ← hL]
    ring
  have he (t : I) : Complex.exp ((A.trans B) t) = (concatLoop γ δ h).val t - a := by
    change Complex.exp ((A.trans B) t) =
      ((loopPath γ).trans ((loopPath δ).cast h h)) t - a
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact exp_logLift γ a hγ _
    · change Complex.exp (M _ + (k : ℂ) * period) = δ.val _ - a
      rw [Complex.exp_add, show Complex.exp ((k : ℂ) * period) = 1 by
        push_cast [period]
        exact Complex.exp_int_mul_two_pi_mul_I k, mul_one, exp_logLift]
  apply integer_eq_of_period_eq
  rw [← windingNumber_lift_conditional _ _ hγδ (A.trans B).toContinuousMap he,
    Int.cast_add, add_mul]
  change (A.trans B) 1 - (A.trans B) 0 = _
  rw [(A.trans B).target, (A.trans B).source]
  change M 1 + (k : ℂ) * period - L 0 = (k : ℂ) * period + (l : ℂ) * period
  rw [hstart, ← hM]
  ring

theorem windingNumber_uniform_conditional : windingNumber_uniform_type := by
  intro γ a hγ
  have hf : Continuous (fun t : I => ‖γ.val t - a‖) := by fun_prop
  obtain ⟨t₀, _, hmin⟩ := (isCompact_univ (X := I)).exists_isMinOn
    Set.univ_nonempty hf.continuousOn
  let ε := ‖γ.val t₀ - a‖
  have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr (hγ t₀))
  refine ⟨ε, hε, fun δ hd => ?_⟩
  let H : C(I × I, ℂ) :=
    ⟨fun p => γ.val p.2 + (p.1.val : ℂ) * (δ.val p.2 - γ.val p.2), by fun_prop⟩
  have hn (p : I × I) : H p ≠ a := by
    intro he
    have he' : γ.val p.2 - a = -((p.1.val : ℂ) * (δ.val p.2 - γ.val p.2)) := by
      change γ.val p.2 + (p.1.val : ℂ) * (δ.val p.2 - γ.val p.2) = a at he
      linear_combination he
    have hb := hmin (Set.mem_univ p.2)
    change ε ≤ ‖γ.val p.2 - a‖ at hb
    rw [he', norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg p.1.property.1] at hb
    have hle := mul_le_of_le_one_left (norm_nonneg (δ.val p.2 - γ.val p.2)) p.1.property.2
    have hdist := hd p.2
    rw [dist_comm, dist_eq_norm] at hdist
    exact (not_lt_of_ge (hb.trans hle)) hdist
  have hzero (t : I) : H (0, t) = γ.val t := by simp [H]
  have hone (t : I) : H (1, t) = δ.val t := by simp [H]
  have hδ : Avoids δ a := fun t => hone t ▸ hn (1, t)
  exact ⟨hδ, windingNumber_homotopy_conditional γ δ a hγ hδ H hzero hone
    (fun s => by simp [H, γ.property, δ.property]) hn⟩

private theorem windingNumber_const (z a : ℂ) (h : Avoids
    (⟨ContinuousMap.const I z, rfl⟩ : WindingSpec.Loop ℂ) a) :
    windingNumber ⟨ContinuousMap.const I z, rfl⟩ a h = 0 := by
  apply integer_eq_of_period_eq
  rw [← windingNumber_lift_conditional _ _ h (.const I (Complex.log (z - a)))
    (fun t => Complex.exp_log (sub_ne_zero.mpr (h t)))]
  simp

theorem windingNumber_disk_conditional : windingNumber_disk_type := by
  intro c r hr F hF a hn
  let γ := circleImageLoop _ F hF c r (circleParam_mem_closedBall c hr)
  let δ : WindingSpec.Loop ℂ := ⟨ContinuousMap.const I (F c), rfl⟩
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  let P : I × I → ℂ := fun p => circleParam c ((1 - p.1.val) * r) p.2
  have hP : Continuous P := by unfold P circleParam circleMap; fun_prop
  have hmem (p : I × I) : P p ∈ closedBall c r := by
    apply closedBall_subset_closedBall _ (circleParam_mem_closedBall c _ p.2)
    · exact mul_le_of_le_one_left hr (by linarith [p.1.property.1])
    · exact mul_nonneg (sub_nonneg.mpr p.1.property.2) hr
  let H : C(I × I, ℂ) := ⟨F ∘ P, hF.comp_continuous hP hmem⟩
  have he := windingNumber_homotopy_conditional γ δ a
    (fun t => hn _ (circleParam_mem_closedBall c hr t)) (fun _ => hn c hc) H
    (fun t => by simp [H, P, γ, circleImageLoop])
    (fun t => by simp [H, P, δ, circleParam, circleMap])
    (fun s => congrArg F (circleParam_closed c ((1 - s.val) * r)))
    (fun p => hn _ (hmem p))
  exact he.trans (windingNumber_const (F c) a _)

theorem windingNumber_positiveCircle_conditional : windingNumber_positiveCircle_type := by
  intro c r hr h
  let L : C(I, ℂ) := ⟨fun t => Complex.log (r : ℂ) + (t.val : ℂ) * period, by fun_prop⟩
  have he (t : I) : Complex.exp (L t) =
      (circleImageLoop univ id continuousOn_id c r (fun _ => mem_univ _)).val t - c := by
    change Complex.exp (Complex.log (r : ℂ) + (t.val : ℂ) * period) =
      circleParam c r t - c
    rw [Complex.exp_add, Complex.exp_log (by exact_mod_cast hr.ne'), circleParam,
      circleMap_sub_center, circleMap_zero]
    congr 2
    push_cast [period]
    ring
  apply integer_eq_of_period_eq
  rw [← windingNumber_lift_conditional _ _ h L he]
  simp [L]

open D12Complex in
private theorem translated_contour (p : PiecewiseC1Path) (a : ℂ) (ha : a ∉ p.trace) :
    ∃ q : PiecewiseC1Path, q.path.a = p.path.a ∧ q.path.b = p.path.b ∧
      (∀ u : ℝ, q u = p u - a) ∧ 0 ∉ q.trace ∧ q.index 0 = p.index a := by
  let q₀ : ComplexPath :=
    ⟨p.path.a, p.path.b, p.path.ordered, fun u => p u - a,
      p.path.continuousOn.sub continuousOn_const⟩
  let P := p.partition
  let Q : C1Partition q₀ :=
    ⟨P.count, P.node, P.strictMono, P.first, P.last,
      fun i => (P.smooth i).sub contDiffOn_const⟩
  let q : PiecewiseC1Path := ⟨q₀, ⟨Q⟩⟩
  have hq : 0 ∉ q.trace := by
    rintro ⟨u, hu, hz⟩
    exact ha ⟨u, hu, sub_eq_zero.mp hz⟩
  refine ⟨q, rfl, rfl, fun _ => rfl, hq, ?_⟩
  rw [IndexOperationsHomotopy.path_index_eq_integral _ _ hq,
      IndexOperationsHomotopy.path_index_eq_integral _ _ ha]
  have hfc : ContinuousOn (fun z : ℂ => 1 / (z - 0)) q.trace :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (fun he => hq (he ▸ hz)))
  rw [PiecewiseC1Path.integral_eq_partition q Q _ hfc]
  congr 1
  change Q.integral _ = P.integral _
  simp only [C1Partition.integral]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext u
  simp only [sub_zero]
  change 1 / (p u - a) * derivWithin (fun t => p t - a) (P.pieceSet i) u = _
  rw [derivWithin_sub_const_fun]

open D12Complex D12Complex.Ch20 in
theorem windingNumber_contourIndex_conditional : windingNumber_contourIndex_type := by
  intro p hp a h
  have ha : a ∉ p.trace := by
    rintro ⟨u, hu, he⟩
    obtain ⟨t, ht⟩ := PuncturedDiskLoops.interval_normalization_surjective p.path.ordered hu
    apply h t
    change p (p.path.a + (p.path.b - p.path.a) * t.val) = a
    rw [ht, he]
  obtain ⟨q, hqa, hqb, hqp, hq, hindex⟩ := translated_contour p a ha
  let γ := contourLoop p hp
  let f : I → ℂ := fun t => γ.val t - a
  have hf : Continuous f := γ.val.continuous.sub continuous_const
  obtain ⟨R, hR⟩ := (isCompact_range hf).isBounded.subset_closedBall (0 : ℂ)
  let r := |R| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hfmem (t : I) : 0 < ‖f t‖ ∧ ‖f t‖ < r := by
    refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (h t)), ?_⟩
    have hRt := hR (mem_range_self t)
    have hb : ‖f t‖ ≤ R := by simpa [dist_zero_right] using mem_closedBall.mp hRt
    dsimp [r]
    linarith [le_abs_self R]
  let b : PuncturedDiskLoops.Disk r := ⟨f 0, hfmem 0⟩
  let η : Path b b :=
    ⟨⟨fun t => ⟨f t, hfmem t⟩, hf.subtype_mk _⟩, rfl,
      Subtype.ext (congrArg (· - a) γ.property)⟩
  let L := logLift γ a h
  let k := windingNumber γ a h
  have hL₀ : L 0 = Complex.log (b : ℂ) := by
    exact Complex.isCoveringMap_exp.liftPath_zero _ _ _
  have he := windingNumber_lift_conditional γ a h L (exp_logLift γ a h)
  have hw : PuncturedDiskLoops.HasWinding η k := by
    refine ⟨L, hL₀, exp_logLift γ a h, ?_⟩
    have hp : ModelCoverings.period = period := by simp [ModelCoverings.period, period]
    rw [hp]
    rw [← hL₀, ← he]
    ring
  rw [← hindex]
  apply PuncturedDiskLoops.integral_index hr b η q k _ hw
  intro t
  change p (p.path.a + (p.path.b - p.path.a) * t.val) - a =
    q (q.path.a + (q.path.b - q.path.a) * t.val)
  rw [hqa, hqb, hqp]


private theorem circleParam_eq_cases {c : ℂ} {r : ℝ} (hr : 0 < r)
    {t u : I} (h : circleParam c r t = circleParam c r u) :
    t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h' := congrArg (· - c) h
  simp only [circleParam, circleMap_sub_center, circleMap_zero] at h'
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hr' h')
  have hki := congrArg Complex.im hk
  have htime : t.val - u.val = (k : ℝ) := by
    simp [Complex.mul_im] at hki
    have hprod : (t.val - u.val - (k : ℝ)) * (2 * Real.pi) = 0 := by
      linear_combination hki
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))
  have hlow : (-1 : ℝ) ≤ (k : ℝ) := by linarith [t.property.1, u.property.2]
  have hhigh : (k : ℝ) ≤ 1 := by linarith [t.property.2, u.property.1]
  have hlow' : -1 ≤ k := by exact_mod_cast hlow
  have hhigh' : k ≤ 1 := by exact_mod_cast hhigh
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨Subtype.ext (by change t.val = 0; norm_num at htime; linarith [t.property.1, u.property.2]),
      Subtype.ext (by change u.val = 1; norm_num at htime; linarith [t.property.1, u.property.2])⟩)
  · exact Or.inl (Subtype.ext (by simpa using sub_eq_zero.mp (by simpa using htime)))
  · exact Or.inr (Or.inr ⟨Subtype.ext (by change t.val = 1; norm_num at htime; linarith [t.property.2, u.property.1]),
      Subtype.ext (by change u.val = 0; norm_num at htime; linarith [t.property.2, u.property.1])⟩)

private theorem circleParam_surj {c : ℂ} {r : ℝ} (hr : 0 < r) :
    SurjOn (circleParam c r) univ (sphere c r) := by
  intro z hz
  rw [← abs_of_pos hr, ← image_circleMap_Ioc] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨⟨v / (2 * Real.pi), (div_nonneg hv.1.le hp.le), (div_le_one hp).mpr hv.2⟩,
    mem_univ _, ?_⟩
  unfold circleParam
  congr 1
  field_simp

private theorem extend_log_from_circle {c : ℂ} {r : ℝ} (hr : 0 < r)
    (L : C(I, ℂ)) (hL : L 1 = L 0) :
    ∃ M : C(ℂ, ℂ), ∀ t : I, M (circleParam c r t) = L t := by
  let q : I → sphere c r := fun t => ⟨circleParam c r t, circleMap_mem_sphere c hr.le _⟩
  have hq : Function.Surjective q := fun z => by
    obtain ⟨t, _, ht⟩ := circleParam_surj hr z.property
    exact ⟨t, Subtype.ext ht⟩
  have hquot : Topology.IsQuotientMap q :=
    .of_surjective_continuous hq ((continuous_circleParam c r).subtype_mk _)
  let d : sphere c r → ℂ := fun z => L ((hq z).choose)
  have hd (t : I) : d (q t) = L t := by
    have he := congrArg Subtype.val (hq (q t)).choose_spec
    rcases circleParam_eq_cases hr he with h | ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · exact congrArg L h
    · change L ((hq (q t)).choose) = L t
      exact (congrArg L h₀).trans (hL.symm.trans (congrArg L h₁).symm)
    · change L ((hq (q t)).choose) = L t
      exact (congrArg L h₁).trans (hL.trans (congrArg L h₀).symm)
  have hdc : Continuous d := hquot.continuous_iff.mpr
    (show Continuous (d ∘ q) by rw [show d ∘ q = L from funext hd]; exact L.continuous)
  let re : C(sphere c r, ℝ) := ⟨fun z => (d z).re, Complex.continuous_re.comp hdc⟩
  let im : C(sphere c r, ℝ) := ⟨fun z => (d z).im, Complex.continuous_im.comp hdc⟩
  obtain ⟨R, hR⟩ := re.exists_restrict_eq isClosed_sphere
  obtain ⟨S, hS⟩ := im.exists_restrict_eq isClosed_sphere
  refine ⟨⟨fun z => (R z : ℂ) + (S z : ℂ) * Complex.I, by fun_prop⟩, fun t => ?_⟩
  have hrt := congrArg (fun f : C(sphere c r, ℝ) => f (q t)) hR
  have hst := congrArg (fun f : C(sphere c r, ℝ) => f (q t)) hS
  change R (circleParam c r t) = (d (q t)).re at hrt
  change S (circleParam c r t) = (d (q t)).im at hst
  change (R (circleParam c r t) : ℂ) + (S (circleParam c r t) : ℂ) * Complex.I = L t
  rw [hrt, hst, Complex.re_add_im, hd]

private theorem circleImage_winding_congr {K J : Set ℂ} {F G : ℂ → ℂ}
    {c : ℂ} {r : ℝ} {a : ℂ}
    (hF : ContinuousOn F K) (hG : ContinuousOn G J)
    (hc : ∀ t : I, circleParam c r t ∈ K) (hj : ∀ t : I, circleParam c r t ∈ J)
    (h₁ : Avoids (circleImageLoop K F hF c r hc) a)
    (h₂ : Avoids (circleImageLoop J G hG c r hj) a)
    (he : ∀ t : I, F (circleParam c r t) = G (circleParam c r t)) :
    windingNumber (circleImageLoop K F hF c r hc) a h₁ =
    windingNumber (circleImageLoop J G hG c r hj) a h₂ := by
  have he' : circleImageLoop K F hF c r hc = circleImageLoop J G hG c r hj :=
    Subtype.ext (ContinuousMap.ext he)
  congr

private theorem circle_winding_interior (c a : ℂ) {r : ℝ} (ha : a ∈ ball c r) :
    ∀ h : Avoids (circleImageLoop univ (· - a) (continuous_id.sub continuous_const).continuousOn
      c r (fun _ => mem_univ _)) 0, windingNumber _ 0 h = 1 := by
  intro h
  let γ := circleImageLoop univ (· - a) (continuous_id.sub continuous_const).continuousOn
    c r (fun _ => mem_univ _)
  let δ := circleImageLoop univ (· - c) (continuous_id.sub continuous_const).continuousOn
    c r (fun _ => mem_univ _)
  let z : I → ℂ := fun s => a + (s.val : ℂ) * (c - a)
  have zeq (s : I) : z s = (1 - s.val) • a + s.val • c := by
    simp [z, Complex.real_smul, Complex.ofReal_sub]
    ring
  have hz (s : I) : z s ∈ ball c r := by
    have hr := pos_of_mem_ball ha
    rw [zeq]
    apply convex_ball c r ha (mem_ball_self hr)
    · exact sub_nonneg.mpr s.property.2
    · exact s.property.1
    · ring
  let H : C(I × I, ℂ) := ⟨fun p => circleParam c r p.2 - z p.1,
    ((continuous_circleParam c r).comp continuous_snd).sub
      ((show Continuous z by unfold z; fun_prop).comp continuous_fst)⟩
  have hδ : Avoids δ 0 := fun t => sub_ne_zero.mpr (circleMap_ne_mem_ball (mem_ball_self (pos_of_mem_ball ha)) _)
  have hH := windingNumber_homotopy_conditional γ δ 0 h hδ H
    (fun t => by simp [H, z, γ, circleImageLoop])
    (fun t => by simp [H, z, δ, circleImageLoop])
    (fun s => congrArg (· - z s) (circleParam_closed c r))
    (fun p => sub_ne_zero.mpr (circleMap_ne_mem_ball (hz p.1) _))
  let ρ := circleImageLoop univ id continuousOn_id c r (fun _ => mem_univ _)
  have hρ : Avoids ρ c := fun t => circleMap_ne_mem_ball (mem_ball_self (pos_of_mem_ball ha)) _
  let L := logLift ρ c hρ
  have hL : ∀ t : I, Complex.exp (L t) = δ.val t - 0 := by
    intro t
    simpa [L, ρ, δ, circleImageLoop] using exp_logLift ρ c hρ t
  have he : windingNumber δ 0 hδ = windingNumber ρ c hρ := by
    apply integer_eq_of_period_eq
    rw [← windingNumber_lift_conditional δ 0 hδ L hL,
        windingNumber_lift_conditional ρ c hρ L (exp_logLift ρ c hρ)]
  exact hH.trans (he.trans (windingNumber_positiveCircle_conditional c r (pos_of_mem_ball ha) hρ))


private theorem windingNumber_mul_zpow_product {n : ℕ}
    (γ δ : WindingSpec.Loop ℂ) (β : Fin n → WindingSpec.Loop ℂ) (m : Fin n → ℤ)
    (hγ : Avoids γ 0) (hδ : Avoids δ 0) (hβ : ∀ i, Avoids (β i) 0)
    (he : ∀ t : I, δ.val t = γ.val t * ∏ i, ((β i).val t) ^ (m i)) :
    windingNumber δ 0 hδ =
      windingNumber γ 0 hγ + ∑ i, m i * windingNumber (β i) 0 (hβ i) := by
  let L := logLift γ 0 hγ
  let M := fun i => logLift (β i) 0 (hβ i)
  let N := L + ∑ i, ContinuousMap.const I (m i : ℂ) * M i
  have hN (t : I) : N t = L t + ∑ i, (m i : ℂ) * M i t := by
    simp [N]
  have hE (t : I) : Complex.exp (N t) = δ.val t - 0 := by
    rw [hN, Complex.exp_add, Complex.exp_sum, he, sub_zero]
    simp [Complex.exp_int_mul, L, M, exp_logLift]
  have hML (i : Fin n) :
      M i 1 - M i 0 = (windingNumber (β i) 0 (hβ i) : ℂ) * period :=
    windingNumber_lift_conditional (β i) 0 (hβ i) (M i) (exp_logLift _ _ _)
  apply integer_eq_of_period_eq
  calc
    _ = N 1 - N 0 := (windingNumber_lift_conditional δ 0 hδ N hE).symm
    _ = (L 1 - L 0) + ∑ i, (m i : ℂ) * (M i 1 - M i 0) := by
      rw [hN, hN]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      rw [windingNumber_lift_conditional γ 0 hγ L (exp_logLift γ 0 hγ)]
      push_cast
      rw [add_mul, Finset.sum_mul]
      simp only [hML, mul_assoc]

private theorem fill_disks {c : ℂ} {r : ℝ} {n : ℕ} {b : Fin n → ℂ} {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hinside : ∀ i, closedBall (b i) (s i) ⊆ ball c r)
    (hpair : Pairwise fun i j => Disjoint (ball (b i) (s i)) (ball (b j) (s j)))
    (F : ℂ → ℂ) (hF : ContinuousOn F (perforatedDisk c r n b s))
    (hn : ∀ z ∈ perforatedDisk c r n b s, F z ≠ 0)
    (hw : ∀ i, let hi := innerCircle_mem_perforatedDisk hs hinside hpair i
      windingNumber (circleImageLoop _ F hF (b i) (s i) hi) 0 (fun t => hn _ (hi t)) = 0) :
    ∃ G : ℂ → ℂ, ContinuousOn G (closedBall c r) ∧
      (∀ z ∈ closedBall c r, G z ≠ 0) ∧ EqOn G F (perforatedDisk c r n b s) := by
  classical
  let K := perforatedDisk c r n b s
  let hi := innerCircle_mem_perforatedDisk hs hinside hpair
  have ext (i : Fin n) : ∃ E : C(ℂ, ℂ), ∀ z ∈ sphere (b i) (s i), Complex.exp (E z) = F z := by
    let γ := circleImageLoop K F hF (b i) (s i) (hi i)
    let hγ : Avoids γ 0 := fun t => hn _ (hi i t)
    let L := logLift γ 0 hγ
    have hL := windingNumber_lift_conditional γ 0 hγ L (exp_logLift γ 0 hγ)
    rw [hw i, Int.cast_zero, zero_mul] at hL
    obtain ⟨E, hE⟩ := extend_log_from_circle (hs i) L (sub_eq_zero.mp hL)
    refine ⟨E, fun z hz => ?_⟩
    obtain ⟨t, _, rfl⟩ := circleParam_surj (hs i) hz
    rw [hE]
    simpa [L, γ, circleImageLoop] using exp_logLift γ 0 hγ t
  choose E hE using ext
  let G : ℂ → ℂ := fun z =>
    if h : ∃ i, z ∈ ball (b i) (s i) then Complex.exp (E h.choose z) else F z
  have hG : EqOn G F K := by
    intro z hz
    have hno : ¬ ∃ i, z ∈ ball (b i) (s i) :=
      fun ⟨i, hz'⟩ => hz.2 (mem_iUnion.mpr ⟨i, hz'⟩)
    dsimp only [G]
    rw [dite_eq_right hno]
  have hGE (i : Fin n) : EqOn G (fun z => Complex.exp (E i z)) (closedBall (b i) (s i)) := by
    intro z hz
    by_cases hzi : z ∈ ball (b i) (s i)
    · have hz' : ∃ j, z ∈ ball (b j) (s j) := ⟨i, hzi⟩
      have he : hz'.choose = i :=
        by_contra fun hne => Set.disjoint_left.mp (hpair hne) hz'.choose_spec hzi
      dsimp only [G]
      rw [dite_eq_left hz', he]
    · have hno : ¬ ∃ j, z ∈ ball (b j) (s j) := by
        rintro ⟨j, hj⟩
        have hne : i ≠ j := fun he => hzi (he ▸ hj)
        have hd := (hpair hne).closure_left isOpen_ball
        rw [closure_ball _ (hs i).ne'] at hd
        exact Set.disjoint_left.mp hd hz hj
      have hzs : z ∈ sphere (b i) (s i) := by
        rw [← closedBall_sdiff_ball]
        exact ⟨hz, hzi⟩
      dsimp only [G]
      rw [dite_eq_right hno, hE i z hzs]
  have hu : K ∪ ⋃ i, closedBall (b i) (s i) = closedBall c r := by
    apply Subset.antisymm
    · refine union_subset sdiff_subset (iUnion_subset fun i z hz => ?_)
      exact ball_subset_closedBall (hinside i hz)
    · intro z hz
      by_cases he : z ∈ ⋃ i, ball (b i) (s i)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp he
        exact Or.inr (mem_iUnion.mpr ⟨i, ball_subset_closedBall hi⟩)
      · exact Or.inl ⟨hz, he⟩
  have hK : IsClosed K := isClosed_closedBall.sdiff (isOpen_iUnion fun _ => isOpen_ball)
  have hC : ContinuousOn G (⋃ i, closedBall (b i) (s i)) :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_closedBall)
      (fun i => (Complex.continuous_exp.comp (E i).continuous).continuousOn.congr (hGE i))
  refine ⟨G, hu ▸ (hF.congr hG).union_of_isClosed hC hK
    (isClosed_iUnion_of_finite fun _ => isClosed_closedBall), ?_, hG⟩
  intro z hz
  rw [← hu] at hz
  rcases hz with hz | hz
  · exact (hG hz).symm ▸ hn z hz
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    rw [hGE i hi]
    exact Complex.exp_ne_zero _


/-- Remove the boundary degrees by dividing by integral powers about the hole
centers. Each resulting boundary admits a closed logarithmic lift, so the
normalized map extends over the holes with no zeros. -/
theorem windingNumber_perforatedDisk_conditional : windingNumber_perforatedDisk_type := by
  classical
  intro c r n b s hr hs hinside hpair F hF hn
  dsimp only
  let K := perforatedDisk c r n b s
  let hc := outerCircle_mem_perforatedDisk hr.le hinside
  let hb := innerCircle_mem_perforatedDisk hs hinside hpair
  let k := fun i => windingNumber (circleImageLoop K F hF (b i) (s i) (hb i))
    0 (fun t => hn _ (hb i t))
  let q : ℂ → ℂ := fun z => F z * ∏ i, (z - b i) ^ (-k i)
  have hbase (z : ℂ) (hz : z ∈ K) (i : Fin n) : z - b i ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    apply hz.2
    exact mem_iUnion.mpr ⟨i, he'.symm ▸ mem_ball_self (hs i)⟩
  have hq : ContinuousOn q K := by
    refine hF.mul (continuousOn_finsetProd _ fun i _ => ?_)
    exact (continuousOn_id.sub continuousOn_const).zpow₀ _ (fun z hz => Or.inl (hbase z hz i))
  have hnq (z : ℂ) (hz : z ∈ K) : q z ≠ 0 :=
    mul_ne_zero (hn z hz) (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hbase z hz i))
  let B := fun (d : ℂ) (v : ℝ) (j : Fin n) =>
    circleImageLoop univ (· - b j) (continuous_id.sub continuous_const).continuousOn
      d v (fun _ => mem_univ _)
  let hB := fun (d : ℂ) (v : ℝ) (hd : ∀ t : I, circleParam d v t ∈ K) (j : Fin n) =>
    (show Avoids (B d v j) 0 from fun t => hbase _ (hd t) j)
  have hnormalize (d : ℂ) (v : ℝ) (hd : ∀ t : I, circleParam d v t ∈ K) :
      windingNumber (circleImageLoop K q hq d v hd) 0 (fun t => hnq _ (hd t)) =
        windingNumber (circleImageLoop K F hF d v hd) 0 (fun t => hn _ (hd t)) +
          ∑ j, (-k j) * windingNumber (B d v j) 0 (hB d v hd j) :=
    windingNumber_mul_zpow_product _ _ (B d v) (fun j => -k j) _ _ (hB d v hd) (fun _ => rfl)
  have hBinner (i j : Fin n) :
      windingNumber (B (b i) (s i) j) 0 (hB (b i) (s i) (hb i) j) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact circle_winding_interior (b i) (b i) (mem_ball_self (hs i)) _
    · rw [ite_eq_right hij]
      have hd := (hpair hij).closure_left isOpen_ball
      rw [closure_ball _ (hs i).ne'] at hd
      have hn' (z : ℂ) (hz : z ∈ closedBall (b i) (s i)) : z - b j ≠ 0 := by
        intro he
        have he' := sub_eq_zero.mp he
        exact Set.disjoint_left.mp hd hz (he'.symm ▸ mem_ball_self (hs j))
      have hcont : ContinuousOn (· - b j) (closedBall (b i) (s i)) :=
        (continuous_id.sub continuous_const).continuousOn
      have hzero := windingNumber_disk_conditional (b i) (s i) (hs i).le
        (· - b j) hcont 0 hn'
      exact (circleImage_winding_congr _ _ _ _ _ _ (fun _ => rfl)).trans hzero
  have hinner (i : Fin n) :
      windingNumber (circleImageLoop K q hq (b i) (s i) (hb i)) 0
        (fun t => hnq _ (hb i t)) = 0 := by
    rw [hnormalize, show windingNumber (circleImageLoop K F hF (b i) (s i) (hb i))
      0 (fun t => hn _ (hb i t)) = k i from rfl]
    simp_rw [hBinner, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq]
  obtain ⟨G, hG, hGn, hGF⟩ := fill_disks hs hinside hpair q hq hnq hinner
  have houter :
      windingNumber (circleImageLoop K q hq c r hc) 0 (fun t => hnq _ (hc t)) = 0 := by
    have hzero := windingNumber_disk_conditional c r hr.le G hG 0 hGn
    exact (circleImage_winding_congr _ _ _ _ _ _ (fun t => (hGF (hc t)).symm)).trans hzero
  rw [hnormalize] at houter
  have he (j : Fin n) : windingNumber (B c r j) 0 (hB c r hc j) = 1 :=
    circle_winding_interior c (b j) (hinside j (mem_closedBall_self (hs j).le)) _
  simp only [he, mul_one, Finset.sum_neg_distrib] at houter
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using houter)

end YeChenII

abbrev _root_.«YeChenII».«Loop» : _root_.«YeChenII».«WindingSpec».«Loop_type» :=
  @_root_.«YeChenII».«Loop_conditional»
noncomputable def _root_.«YeChenII».«concatLoop» : _root_.«YeChenII».«WindingSpec».«concatLoop_type» :=
  @_root_.«YeChenII».«concatLoop_conditional»
noncomputable def _root_.«YeChenII».«windingNumber» : _root_.«YeChenII».«WindingSpec».«windingNumber_type» :=
  @_root_.«YeChenII».«windingNumber_conditional»
theorem _root_.«YeChenII».«windingNumber_argument» : _root_.«YeChenII».«WindingSpec».«windingNumber_argument_type» :=
  @_root_.«YeChenII».«windingNumber_argument_conditional»
theorem _root_.«YeChenII».«windingNumber_concat» : _root_.«YeChenII».«WindingSpec».«windingNumber_concat_type» :=
  @_root_.«YeChenII».«windingNumber_concat_conditional»
theorem _root_.«YeChenII».«windingNumber_conj» : _root_.«YeChenII».«WindingSpec».«windingNumber_conj_type» :=
  @_root_.«YeChenII».«windingNumber_conj_conditional»
theorem _root_.«YeChenII».«windingNumber_contourIndex» : _root_.«YeChenII».«WindingSpec».«windingNumber_contourIndex_type» :=
  @_root_.«YeChenII».«windingNumber_contourIndex_conditional»
theorem _root_.«YeChenII».«windingNumber_disk» : _root_.«YeChenII».«WindingSpec».«windingNumber_disk_type» :=
  @_root_.«YeChenII».«windingNumber_disk_conditional»
theorem _root_.«YeChenII».«windingNumber_homotopy» : _root_.«YeChenII».«WindingSpec».«windingNumber_homotopy_type» :=
  @_root_.«YeChenII».«windingNumber_homotopy_conditional»
theorem _root_.«YeChenII».«windingNumber_lift» : _root_.«YeChenII».«WindingSpec».«windingNumber_lift_type» :=
  @_root_.«YeChenII».«windingNumber_lift_conditional»
theorem _root_.«YeChenII».«windingNumber_mul» : _root_.«YeChenII».«WindingSpec».«windingNumber_mul_type» :=
  @_root_.«YeChenII».«windingNumber_mul_conditional»
theorem _root_.«YeChenII».«windingNumber_perforatedDisk» : _root_.«YeChenII».«WindingSpec».«windingNumber_perforatedDisk_type» :=
  @_root_.«YeChenII».«windingNumber_perforatedDisk_conditional»
theorem _root_.«YeChenII».«windingNumber_positiveCircle» : _root_.«YeChenII».«WindingSpec».«windingNumber_positiveCircle_type» :=
  @_root_.«YeChenII».«windingNumber_positiveCircle_conditional»
theorem _root_.«YeChenII».«windingNumber_pow» : _root_.«YeChenII».«WindingSpec».«windingNumber_pow_type» :=
  @_root_.«YeChenII».«windingNumber_pow_conditional»
theorem _root_.«YeChenII».«windingNumber_uniform» : _root_.«YeChenII».«WindingSpec».«windingNumber_uniform_type» :=
  @_root_.«YeChenII».«windingNumber_uniform_conditional»
theorem _root_.«YeChenII».«windingNumber_zpow» : _root_.«YeChenII».«WindingSpec».«windingNumber_zpow_type» :=
  @_root_.«YeChenII».«windingNumber_zpow_conditional»
