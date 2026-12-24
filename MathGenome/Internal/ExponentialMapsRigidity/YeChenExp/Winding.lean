import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Winding
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch19.LogarithmRootMonodromy

noncomputable section

open Set
open scoped unitInterval Topology

namespace YeChenExp

open Specs.YeChenExp.Winding
open Complex

def IsLogLift : IsLogLift_type := Specs.YeChenExp.Winding.IsLogLift

def winding : winding_type := Specs.YeChenExp.Winding.winding

def affineTraversal : affineTraversal_type := Specs.YeChenExp.Winding.affineTraversal

private abbrev expToPunctured (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨exp z, exp_ne_zero z⟩

private theorem exp_covering : IsCoveringMap expToPunctured := Complex.isCoveringMap_exp

private theorem turn_ne_zero : turn ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero

private theorem turn_cast_injective {k l : ℤ}
    (h : (k : ℂ) * turn = (l : ℂ) * turn) : k = l :=
  Int.cast_injective (mul_right_cancel₀ turn_ne_zero h)

/-- Continue a logarithm along any continuous curve avoiding its reference point. -/
theorem logContinuation (γ : ComplexCurve) (a w : ℂ) (hγ : ∀ t, γ t ≠ a)
    (hw : Complex.exp w = γ 0 - a) :
    ∃! L : ComplexCurve, L 0 = w ∧ IsLogLift γ a L := by
  let G : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨γ t - a, sub_ne_zero.mpr (hγ t)⟩,
      (γ.continuous.sub continuous_const).subtype_mk _⟩
  have hstart : G 0 = expToPunctured w := Subtype.ext hw.symm
  let L := exp_covering.liftPath G w hstart
  refine ⟨L, ⟨exp_covering.liftPath_zero G w hstart, ?_⟩, ?_⟩
  · intro t
    exact congrArg Subtype.val (congrFun (exp_covering.liftPath_lifts G w hstart) t)
  · intro M hM
    exact (exp_covering.eq_liftPath_iff' hstart).mpr
      ⟨funext fun t => Subtype.ext (hM.2 t), hM.1⟩

private theorem exists_logLift (γ : ComplexCurve) (a : ℂ) (hγ : ∀ t, γ t ≠ a) :
    ∃ L : ComplexCurve, IsLogLift γ a L := by
  obtain ⟨L, hL, _⟩ := logContinuation γ a (log (γ 0 - a)) hγ
    (exp_log (sub_ne_zero.mpr (hγ 0)))
  exact ⟨L, hL.2⟩

private theorem exp_difference_const {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → ℂ} (hf : Continuous f) (he : ∀ x, exp (f x) = 1) (u v : A) :
    f u = f v :=
  exp_covering.const_of_comp hf (fun x y => Subtype.ext ((he x).trans (he y).symm)) u v

private theorem logLift_jump_eq {γ : ComplexCurve} {a : ℂ} {L M : ComplexCurve}
    (hL : IsLogLift γ a L) (hM : IsLogLift γ a M) : L 1 - L 0 = M 1 - M 0 := by
  have h := exp_difference_const (L.continuous.sub M.continuous)
    (fun t => exp_eq_exp_iff_exp_sub_eq_one.mp ((hL t).trans (hM t).symm)) 1 0
  change L 1 - M 1 = L 0 - M 0 at h
  linear_combination h

theorem winding_log_jump (γ : ComplexCurve) (a : ℂ) (L : ComplexCurve)
    (hclosed : γ 1 = γ 0) (hL : IsLogLift γ a L) :
    L 1 - L 0 = (winding γ a : ℂ) * turn := by
  classical
  have hperiod : exp (L 1 - L 0) = 1 :=
    exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [hL 1, hL 0, hclosed])
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp hperiod
  have hex : ∃ k : ℤ, ∃ M : ComplexCurve,
      Specs.YeChenExp.Winding.IsLogLift γ a M ∧ M 1 - M 0 = (k : ℂ) * turn :=
    ⟨k, L, hL, hk⟩
  unfold YeChenExp.winding Specs.YeChenExp.Winding.winding
  rw [dite_eq_left hex]
  obtain ⟨M, hM, hM'⟩ := hex.choose_spec
  exact (logLift_jump_eq hL hM).trans hM'

theorem winding_argument (γ : ComplexCurve) (a : ℂ) (hclosed : γ 1 = γ 0)
    (hγ : ∀ t, γ t ≠ a) :
    ∃ θ : C(I, ℝ),
      (∀ t, γ t - a = (‖γ t - a‖ : ℂ) * exp ((θ t : ℂ) * Complex.I)) ∧
      (winding γ a : ℝ) = (θ 1 - θ 0) / (2 * Real.pi) := by
  obtain ⟨L, hL⟩ := exists_logLift γ a hγ
  refine ⟨⟨fun t => (L t).im, continuous_im.comp L.continuous⟩, ?_, ?_⟩
  · intro t
    change γ t - a = (‖γ t - a‖ : ℂ) * exp (((L t).im : ℂ) * Complex.I)
    rw [← hL t, norm_exp, ofReal_exp, ← exp_add, re_add_im]
  · change (YeChenExp.winding γ a : ℝ) = ((L 1).im - (L 0).im) / (2 * Real.pi)
    have h := congrArg Complex.im (winding_log_jump γ a L hclosed hL)
    rw [eq_div_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
    simpa [turn, mul_assoc, mul_comm, mul_left_comm] using h.symm

/-- A homotopy through closed curves preserves winding even when their endpoints move. -/
theorem winding_homotopy (γ δ : ComplexCurve) (a : ℂ) (H : C(I × I, ℂ))
    (hH : ∀ p, H p ≠ a) (hclosed : ∀ s, H (1,s) = H (0,s))
    (hγ : ∀ t, H (t,0) = γ t) (hδ : ∀ t, H (t,1) = δ t) :
    winding γ a = winding δ a := by
  let G : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨H p - a, sub_ne_zero.mpr (hH p)⟩,
      (H.continuous.sub continuous_const).subtype_mk _⟩
  let B : ComplexCurve :=
    ⟨fun s => H (0,s), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨L, hL⟩ := exists_logLift B a (fun s => hH (0,s))
  have hB (s : I) : G (0,s) = expToPunctured (L s) := Subtype.ext (hL s).symm
  let K := exp_covering.liftHomotopy G L hB
  have hK (p : I × I) : exp (K p) = H p - a :=
    congrArg Subtype.val (congrFun (exp_covering.liftHomotopy_lifts G L hB) p)
  let M (s : I) : ComplexCurve :=
    ⟨fun t => K (t,s), K.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hM₀ : IsLogLift γ a (M 0) := fun t => (hK (t,0)).trans (congrArg (· - a) (hγ t))
  have hM₁ : IsLogLift δ a (M 1) := fun t => (hK (t,1)).trans (congrArg (· - a) (hδ t))
  have hcont : Continuous (fun s : I => K (1,s) - K (0,s)) := by fun_prop
  have hjump := exp_difference_const hcont
    (fun s => exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [hK, hK, hclosed s])) 0 1
  change M 0 1 - M 0 0 = M 1 1 - M 1 0 at hjump
  rw [winding_log_jump γ a _ ((hγ 1).symm.trans ((hclosed 0).trans (hγ 0))) hM₀,
    winding_log_jump δ a _ ((hδ 1).symm.trans ((hclosed 1).trans (hδ 0))) hM₁] at hjump
  exact turn_cast_injective hjump

theorem winding_trans (b : ℂ) (γ δ : Path b b) (a : ℂ) (hγ : ∀ t, γ t ≠ a)
    (hδ : ∀ t, δ t ≠ a) :
    winding (γ.trans δ).toContinuousMap a =
      winding γ.toContinuousMap a + winding δ.toContinuousMap a := by
  obtain ⟨L, hL⟩ := exists_logLift γ.toContinuousMap a hγ
  obtain ⟨M, ⟨hM₀, hM⟩, _⟩ := logContinuation δ.toContinuousMap a (L 1) hδ
    (by simpa using hL 1)
  let P : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  let Q : Path (L 1) (M 1) := ⟨M, hM₀, rfl⟩
  have hPQ : IsLogLift (γ.trans δ).toContinuousMap a (P.trans Q).toContinuousMap := by
    intro t
    change exp ((P.trans Q) t) = (γ.trans δ) t - a
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hL _
    · exact hM _
  have hclosed (R : Path b b) : R.toContinuousMap 1 = R.toContinuousMap 0 := by simp
  have h₁ := winding_log_jump γ.toContinuousMap a L (hclosed γ) hL
  have h₂ := winding_log_jump δ.toContinuousMap a M (hclosed δ) hM
  have h₃ := winding_log_jump (γ.trans δ).toContinuousMap a _
    (hclosed (γ.trans δ)) hPQ
  have hp₀ : (P.trans Q).toContinuousMap 0 = L 0 := by simp
  have hp₁ : (P.trans Q).toContinuousMap 1 = M 1 := by simp
  rw [hp₀, hp₁] at h₃
  apply turn_cast_injective
  push_cast
  linear_combination h₁ + h₂ - h₃ + hM₀

private theorem winding_translate (γ : ComplexCurve) (a : ℂ) (hclosed : γ 1 = γ 0)
    (hγ : ∀ t, γ t ≠ a) :
    YeChenExp.winding (γ - ContinuousMap.const I a) 0 = YeChenExp.winding γ a := by
  obtain ⟨L, hL⟩ := exists_logLift γ a hγ
  have hj := winding_log_jump γ a L hclosed hL
  have hclosed' : (γ - ContinuousMap.const I a) 1 = (γ - ContinuousMap.const I a) 0 := by
    simp [hclosed]
  have hL' : IsLogLift (γ - ContinuousMap.const I a) 0 L := by
    intro t
    simpa using hL t
  exact turn_cast_injective ((winding_log_jump _ _ _ hclosed' hL').symm.trans hj)

theorem winding_connectedComponent (γ : ComplexCurve) (hc : γ 1 = γ 0) (a b : ℂ)
    (ha : a ∉ range γ) (hb : b ∈ connectedComponentIn (range γ)ᶜ a) :
    winding γ a = winding γ b := by
  let U := (range γ)ᶜ
  have haU : a ∈ U := ha
  have hU : IsOpen U := (isCompact_range γ.continuous).isClosed.isOpen_compl
  have hK : IsPathConnected (connectedComponentIn U a) :=
    hU.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr haU)
  obtain ⟨p, hp⟩ := hK.joinedIn a (mem_connectedComponentIn haU) b hb
  have hpU (s : I) : p s ∈ U := connectedComponentIn_subset U a (hp s)
  have hne (t s : I) : γ t ≠ p s := fun h => hpU s ⟨t,h⟩
  let H : C(I × I, ℂ) := ⟨fun x => γ x.1 - p x.2,
    (γ.continuous.comp continuous_fst).sub (p.continuous.comp continuous_snd)⟩
  have h := winding_homotopy (γ - ContinuousMap.const I a) (γ - ContinuousMap.const I b) 0 H
    (fun x => sub_ne_zero.mpr (hne x.1 x.2)) (by intro s; change γ 1 - p s = γ 0 - p s; rw [hc])
    (by intro t; change γ t - p 0 = γ t - a; rw [p.source])
    (by intro t; change γ t - p 1 = γ t - b; rw [p.target])
  have ha' (t : I) : γ t ≠ a := fun e => ha ⟨t,e⟩
  have hb' (t : I) : γ t ≠ b := fun e => connectedComponentIn_subset U a hb ⟨t,e⟩
  exact (winding_translate γ a hc ha').symm.trans (h.trans (winding_translate γ b hc hb'))

theorem winding_diskExtension (γ : ComplexCurve) (a : ℂ)
    (F : C(Metric.closedBall (0 : ℂ) 1, ℂ)) (hF : ∀ z, F z ≠ a)
    (hγ : ∀ t, F (unitCirclePoint t) = γ t) :
    winding γ a = 0 := by
  let D := Metric.closedBall (0 : ℂ) 1
  let o : D := ⟨0, by simp [D]⟩
  have hcircle : unitCirclePoint 1 = unitCirclePoint 0 := by
    apply Subtype.ext
    simp [unitCirclePoint, circleMap_zero, exp_two_pi_mul_I]
  have hd (p : I × I) : (1 - (p.2 : ℝ)) • (unitCirclePoint p.1 : ℂ) ∈ D := by
    have hn : ‖(unitCirclePoint p.1 : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (unitCirclePoint p.1).property
    dsimp only [D]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2.2)]
    nlinarith only [p.2.2.1, mul_nonneg (sub_nonneg.mpr p.2.2.2) (sub_nonneg.mpr hn)]
  let r : C(I × I, D) :=
    ⟨fun p => ⟨(1 - (p.2 : ℝ)) • (unitCirclePoint p.1 : ℂ), hd p⟩, by
      apply Continuous.subtype_mk
      simp only [unitCirclePoint]
      fun_prop⟩
  let H := F.comp r
  let δ := ContinuousMap.const I (F o)
  have h := winding_homotopy γ δ a H (fun p => hF (r p))
    (by
      intro s
      change F (r (1,s)) = F (r (0,s))
      congr 1
      apply Subtype.ext
      change (1 - (s : ℝ)) • (unitCirclePoint 1 : ℂ) =
        (1 - (s : ℝ)) • (unitCirclePoint 0 : ℂ)
      rw [hcircle])
    (by
      intro t
      rw [← hγ t]
      change F (r (t,0)) = F (unitCirclePoint t)
      congr 1
      apply Subtype.ext
      change (1 - ((0 : I) : ℝ)) • (unitCirclePoint t : ℂ) = _
      simp)
    (by
      intro t
      change F (r (t,1)) = F o
      congr 1
      apply Subtype.ext
      change (1 - ((1 : I) : ℝ)) • (unitCirclePoint t : ℂ) = 0
      simp)
  obtain ⟨L, hL⟩ := exists_logLift δ a (fun _ => hF o)
  let M := ContinuousMap.const I (L 0)
  have hM : IsLogLift δ a M := fun _ => hL 0
  have hj := winding_log_jump δ a M rfl hM
  rw [h]
  apply turn_cast_injective (l := 0)
  simpa [M] using hj.symm

/-- On a counterclockwise circle centered at its reference point the index is one. -/
theorem winding_circle (a : ℂ) (r : ℝ) (hr : 0 < r) :
    YeChenExp.winding
      (⟨fun t => circleMap a r (2 * Real.pi * (t : ℝ)), by fun_prop⟩ : ComplexCurve) a = 1 := by
  let γ : ComplexCurve := ⟨fun t => circleMap a r (2 * Real.pi * (t : ℝ)), by fun_prop⟩
  let L : ComplexCurve := ⟨fun t => log (r : ℂ) + (t : ℝ) * turn, by fun_prop⟩
  have hL : IsLogLift γ a L := by
    intro t
    change exp (log (r : ℂ) + (t : ℝ) * turn) = circleMap a r (2 * Real.pi * (t : ℝ)) - a
    rw [exp_add, exp_log (ofReal_ne_zero.mpr hr.ne')]
    simp only [circleMap, ofReal_mul, ofReal_ofNat, add_sub_cancel_left]
    congr 2
    unfold turn
    ring
  have hγ : γ 1 = γ 0 := by
    simp [γ, circleMap, exp_two_pi_mul_I]
  have h := winding_log_jump γ a L hγ hL
  change YeChenExp.winding γ a = 1
  apply turn_cast_injective (l := 1)
  simpa [L] using h.symm

/-- The contour index agrees with the change of a logarithm on the original parameter interval. -/
theorem winding_integral (γ : D12Complex.PiecewiseC1Path) (a : ℂ)
    (hclosed : γ.IsClosed) (ha : a ∉ γ.trace) :
    (winding (affineTraversal γ.path) a : ℂ) =
      turn⁻¹ * γ.integral (fun z => 1 / (z - a)) := by
  let A := Icc γ.path.a γ.path.b
  let start : A := ⟨γ.path.a, le_rfl, γ.path.ordered⟩
  let G : C(A, ℂ) := γ.path.onInterval - ContinuousMap.const A a
  have hne (t : ℝ) (ht : t ∈ A) : γ t - a ≠ 0 :=
    sub_ne_zero.mpr fun he => ha ⟨t,ht,he⟩
  let : LocallyPathConnectedSpace A := (convex_Icc _ _).locallyPathConnectedSpace
  let : ContractibleSpace A := (convex_Icc _ _).contractibleSpace ⟨γ.path.a, start.property⟩
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (a₀ := start) G
      (exp_log (hne _ start.property)) (fun t => hne t t.property)
  let L := IccExtend γ.path.ordered F
  have hL : Continuous L := F.continuous.Icc_extend'
  have he (t : ℝ) (ht : t ∈ A) : exp (L t) = γ t - a := by
    change exp (IccExtend γ.path.ordered F t) = γ t - a
    rw [IccExtend_of_mem γ.path.ordered F ht]
    exact congrFun hF ⟨t,ht⟩
  let M : ComplexCurve :=
    ⟨fun t => L (γ.path.a + (γ.path.b - γ.path.a) * (t : ℝ)), by fun_prop⟩
  let C := affineTraversal γ.path
  have hMC : IsLogLift C a M := by
    intro t
    apply he
    exact D12Complex.LogarithmRootMonodromy.normalized_parameter_mem γ t
  have hC : C 1 = C 0 := by
    change γ γ.path.b = γ γ.path.a at hclosed
    simpa [C, affineTraversal, Specs.YeChenExp.Winding.affineTraversal] using hclosed
  have hjump := winding_log_jump C a M hC hMC
  have hM₀ : M 0 = L γ.path.a := by simp [M]
  have hM₁ : M 1 = L γ.path.b := by simp [M]
  rw [hM₀, hM₁] at hjump
  let P := γ.partition
  let f := fun z : ℂ => 1 / (z - a)
  have hf : ContinuousOn f γ.trace :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (fun e => ha (e ▸ hz)))
  have hpieces (i : Fin P.count) :
      (∫ t in P.node i.castSucc..P.node i.succ, f (γ t) * deriv γ t) =
        L (P.node i.succ) - L (P.node i.castSucc) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (P.piece_lt i).le hL.continuousOn
    · intro t ht
      have hd := (P.differentiableAt_piece i ht).sub_const a
      have hloc := D12Complex.LogarithmRootMonodromy.log_lift_hasDerivAt hL.continuousAt hd
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun u hu => he u (P.piece_subset i hu)))
      simpa only [f, deriv_sub_const] using hloc
    · exact P.piece_integrable_deriv f hf i
  have hint : γ.integral f = L γ.path.b - L γ.path.a := by
    rw [D12Complex.PiecewiseC1Path.integral, D12Complex.C1Partition.integral_eq_intervalIntegral _ _ _ hf]
    rw [← P.first, ← P.last,
      ← (D12Complex.intervalIntegral_fin_partition P.node _ (P.piece_integrable_deriv f hf)).2]
    simp_rw [hpieces]
    have htel := (Fin.sum_univ_succ (fun i => L (P.node i))).symm.trans
      (Fin.sum_univ_castSucc (fun i => L (P.node i)))
    rw [Finset.sum_sub_distrib]
    linear_combination htel
  change (YeChenExp.winding C a : ℂ) = turn⁻¹ * γ.integral f
  rw [hint, hjump]
  field_simp [turn_ne_zero]

end YeChenExp
