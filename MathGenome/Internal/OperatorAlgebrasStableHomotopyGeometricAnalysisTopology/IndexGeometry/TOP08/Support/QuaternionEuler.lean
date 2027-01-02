import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuaternionEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
open scoped Quaternion ContDiff unitInterval
namespace IndexGeometry.TOP08.QuaternionClutch
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

private def times (a b : Cube3) : Cube3 :=
  ⟨⟨fun t => a t * b t, by fun_prop⟩, fun t ht => by
    change a t * b t = 1
    rw [GenLoop.boundary a t ht, GenLoop.boundary b t ht, one_mul]⟩

private theorem congrTimes {a b c d : Cube3} (h : cls a = cls c) (k : cls b = cls d) :
    cls (times a b) = cls (times c d) := by
  obtain ⟨H⟩ := show GenLoop.Homotopic a c from Quotient.exact h
  obtain ⟨K⟩ := show GenLoop.Homotopic b d from Quotient.exact k
  apply Quotient.sound
  exact ⟨{
    toFun := fun p => H p * K p
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; simp [times]
    map_one_left := by intro x; simp [times]
    prop' := by
      intro t x hx
      change H (t,x) * K (t,x) = a.val x * b.val x
      rw [H.eq_fst t hx, K.eq_fst t hx] }⟩

private theorem cls_times (a b : Cube3) : cls (times a b) = cls a * cls b := by
  let e : Cube3 := GenLoop.const
  have he : cls e = 1 := rfl
  have cat (p q : Cube3) : cls (GenLoop.transAt 0 p q) = cls q * cls p :=
    (HomotopyGroup.mul_spec (i := (0 : Fin 3))).symm
  have ha : cls a = cls (GenLoop.transAt 0 e a) := by rw [cat, he, mul_one]
  have hb : cls b = cls (GenLoop.transAt 0 b e) := by rw [cat, he, one_mul]
  rw [congrTimes ha hb, ← cat]
  apply congrArg cls
  apply GenLoop.ext
  intro t
  simp only [times, GenLoop.mk_apply, ContinuousMap.coe_mk, GenLoop.transAt,
    GenLoop.coe_copy]
  split <;> simp [e, GenLoop.const_apply]

private def power (a : Cube3) (k : ℤ) : Cube3 :=
  ⟨⟨fun t => a t ^ k, by fun_prop⟩, fun t ht => by
    change a t ^ k = 1
    rw [GenLoop.boundary a t ht, one_zpow]⟩

theorem powerDegree (k : ℤ) : HasDegree (fun u => u ^ k) k := by
  refine ⟨by fun_prop, one_zpow _, fun a => ⟨power a k, fun _ => rfl, ?_⟩⟩
  have step (m : ℤ) : cls (power a (m+1)) = cls (power a m) * cls a := by
    rw [← cls_times]
    exact congrArg cls (GenLoop.ext _ _ fun t => zpow_add_one (a t) m)
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact congrArg cls (show power a 0 = GenLoop.const from
      GenLoop.ext _ _ fun t => zpow_zero (a t))
  | succ n ih => rw [step, ih, zpow_add_one]
  | pred n ih =>
    apply mul_right_cancel (b := cls a)
    rw [← step, ← zpow_add_one, sub_add_cancel, ih]

private def shrink (t : I) (u : S3) : Disk :=
  ⟨(1 - t.val) • u.val + t.val • (1 : ℍ),
    convex_closedBall (0 : ℍ) 1 (edge u).property (edge 1).property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

private theorem diskClass (s : C(Disk,S3)) (hs : s (edge 1) = 1) (a : Cube3) :
    ∃ b : Cube3, (∀ t, b t = s (edge (a t))) ∧ cls b = 1 := by
  have hc : Continuous edge := continuous_subtype_val.subtype_mk _
  let b : Cube3 := ⟨⟨fun t => s (edge (a t)), by fun_prop⟩, fun t ht => by
    change s (edge (a t)) = 1
    rw [GenLoop.boundary a t ht, hs]⟩
  refine ⟨b, fun t => rfl, ?_⟩
  change cls b = cls GenLoop.const
  apply Quotient.sound
  have fix (t : I) : shrink t 1 = edge 1 := by
    apply Subtype.ext
    change (1-t.val) • (1 : ℍ) + t.val • (1 : ℍ) = 1
    rw [← add_smul, sub_add_cancel, one_smul]
  exact ⟨{
    toFun := fun p => s (shrink p.1 (a p.2))
    continuous_toFun := by unfold shrink; fun_prop
    map_zero_left := by
      intro x
      change s (shrink 0 (a x)) = s (edge (a x))
      congr 1
      apply Subtype.ext
      simp [shrink, edge]
    map_one_left := by
      intro x
      change s (shrink 1 (a x)) = 1
      have : shrink 1 (a x) = edge 1 := by apply Subtype.ext; simp [shrink, edge]
      rw [this, hs]
    prop' := by
      intro t x hx
      change s (shrink t (a x)) = s (edge (a x))
      rw [GenLoop.boundary a x hx, fix] }⟩

theorem obstruction {E : Core} {h j : ℤ} (H : Presents E h j) :
    EulerNumber E (h+j) := by
  intro s hs
  have hc : Continuous edge := continuous_subtype_val.subtype_mk _
  refine ⟨fun u => u ^ h * s (edge u) * u ^ j, ?_, by fun_prop, by simp [hs], ?_⟩
  · intro u
    rw [H.2.2.1]
    rfl
  intro a
  obtain ⟨b,hb,eb⟩ := diskClass s hs a
  obtain ⟨c,hc',ec⟩ := (powerDegree h).2.2 a
  obtain ⟨d,hd,ed⟩ := (powerDegree j).2.2 a
  refine ⟨times (times c b) d, fun t => ?_, ?_⟩
  · change c t * b t * d t = _
    rw [hc', hb, hd]
  rw [cls_times, cls_times, ec, eb, ed, mul_one, zpow_add]

private def rot (h j : ℤ) (u : ℍ) : ℍ →L[ℝ] ℍ :=
  ContinuousLinearMap.mulLeftRight ℝ ℍ (u ^ h) (u ^ j)

private theorem undo (h j : ℤ) {u : ℍ} (hu : u ≠ 0) (v : ℍ) :
    rot (-h) (-j) u (rot h j u v) = v := by
  simp only [rot, ContinuousLinearMap.mulLeftRight_apply, zpow_neg]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero h hu), one_mul,
    mul_assoc, mul_inv_cancel₀ (zpow_ne_zero j hu), mul_one]


private theorem rotNonzero (h j : ℤ) (x : S3) : (rot h j x.val).det ≠ 0 := by
  intro hx
  have hinv : (rot (-h) (-j) x.val).toLinearMap.comp (rot h j x.val).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro v
    change rot (-h) (-j) x.val (rot h j x.val v) = v
    exact undo h j (ne_zero_of_mem_unit_sphere x) v
  change LinearMap.det (rot h j x.val).toLinearMap = 0 at hx
  have hd := congrArg (fun f : ℍ →ₗ[ℝ] ℍ => LinearMap.det f) hinv
  rw [LinearMap.det_comp, hx, mul_zero, LinearMap.det_id] at hd
  exact zero_ne_one hd

private theorem rotSO (h j : ℤ) (u : S3) :
    (∀ v, ‖rot h j u.val v‖ = ‖v‖) ∧ 0 < LinearMap.det (rot h j u.val).toLinearMap := by
  constructor
  · intro v
    simp [rot, norm_mul, norm_zpow]
  let d := fun x : S3 => (rot h j x.val).det
  have cd : Continuous d := by
    apply ContinuousLinearMap.continuous_det.comp
    change Continuous (fun x : S3 => ContinuousLinearMap.mulLeftRight ℝ ℍ
      (x.val ^ h) (x.val ^ j))
    have cp (n : ℤ) : Continuous (fun x : S3 => x.val ^ n) :=
      continuous_iff_continuousAt.mpr fun x => continuous_subtype_val.continuousAt.zpow₀ _
        (.inl (ne_zero_of_mem_unit_sphere x))
    fun_prop
  have d1 : d 1 = 1 := by
    have h1 : (rot h j 1).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      simp [rot]
    change LinearMap.det (rot h j 1).toLinearMap = 1
    rw [h1, LinearMap.det_id]
  have : PreconnectedSpace S3 := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) (0 : ℍ) 1)
  change 0 < d u
  by_contra! hle
  obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ u) (Set.mem_univ (1 : S3)) cd.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (d u) (d 1) from ⟨hle, by rw [d1]; exact zero_le_one⟩)
  exact rotNonzero h j x hx

private def radial (u : ℍ) : ℍ := ‖u‖⁻¹ • u

private theorem radialUnit {u : ℍ} (hu : u ≠ 0) : radial u ∈ Metric.sphere (0 : ℍ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  simp [radial, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private theorem radialSmooth {p : ℍ × ℍ} (hp : p.1 ≠ 0) (k : ℤ) :
    ContDiffAt ℝ ∞ (fun z : ℍ × ℍ => radial z.1 ^ k) p := by
  have hr : ContDiffAt ℝ ∞ (fun z : ℍ × ℍ => radial z.1) p :=
    ((contDiffAt_fst.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_fst
  cases k with
  | ofNat n => simpa using hr.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    have hne : radial p.1 ^ (n+1) ≠ 0 :=
      pow_ne_zero _ (ne_zero_of_mem_unit_sphere (⟨_, radialUnit hp⟩ : S3))
    have hi := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ hne)
    rw [Ring.inverse_eq_inv'] at hi
    exact hi.comp p (hr.pow (n+1))

private theorem smoothRot (h j : ℤ) (p : ℍ × ℍ) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℍ × ℍ => rot h j (radial z.1) z.2) p :=
  ((radialSmooth hp h).mul contDiffAt_snd).mul (radialSmooth hp j)

private theorem overlap {x : S4} (a : x ∈ patch false) (b : x ∈ patch true) :
    x.val.1 ≠ 0 := by
  simp [patch] at a b
  exact a.elim id fun h => b.elim id fun k => (lt_asymm h k).elim

private def changeFrame (h j : ℤ) : Bool → Bool → S4 → ℍ →L[ℝ] ℍ
  | false, true, x => rot h j (radial x.val.1)
  | true, false, x => rot (-h) (-j) (radial x.val.1)
  | _, _, _ => ContinuousLinearMap.id ℝ ℍ

private theorem contFrame (h j : ℤ) {x : S4} (hx : x.val.1 ≠ 0) :
    ContinuousAt (fun y : S4 => rot h j (radial y.val.1)) x := by
  have hr : ContinuousAt (fun y : S4 => radial y.val.1) x := by
    have hc : ContinuousAt (fun y : S4 => y.val.1) x :=
      continuous_subtype_val.fst.continuousAt
    exact (hc.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul hc
  have cp (k : ℤ) := hr.zpow₀ k (.inl (ne_zero_of_mem_unit_sphere
    (⟨_, radialUnit hx⟩ : S3)))
  unfold rot
  exact ((ContinuousLinearMap.mulLeftRight ℝ ℍ).continuous.continuousAt.comp
    (cp h)).clm_apply (cp j)

def bundle (h j : ℤ) : Core where
  baseSet := patch
  isOpen_baseSet := by
    intro i
    have U : IsOpen {x : S4 | x.val.1 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    have c : Continuous (fun x : S4 => x.val.2) := by fun_prop
    cases i
    · exact U.union (isOpen_lt (continuous_const (y := (0 : ℝ))) c)
    · exact U.union (isOpen_lt c (continuous_const (y := (0 : ℝ))))
  indexAt x := decide (x.val.2 < 0)
  mem_baseSet_at := by
    intro x
    simp only [patch, Set.mem_ofPred_eq, decide_eq_true_eq]
    split
    · exact Or.inr ‹_›
    · rename_i hn
      by_cases hu : x.val.1 = 0
      · have eq := x.property
        rw [hu, norm_zero] at eq
        right
        exact lt_of_le_of_ne (le_of_not_gt hn) (by intro h0; rw [← h0] at eq; norm_num at eq)
      · exact Or.inl hu
  coordChange := changeFrame h j
  coordChange_self := by intro i x _ v; cases i <;> rfl
  continuousOn_coordChange := by
    intro i k
    cases i <;> cases k
    · exact continuousOn_const
    · exact fun x hx => (contFrame h j (overlap hx.1 hx.2)).continuousWithinAt
    · exact fun x hx => (contFrame (-h) (-j) (overlap hx.2 hx.1)).continuousWithinAt
    · exact continuousOn_const
  coordChange_comp := by
    intro i k l x hx v
    cases i <;> cases k <;> cases l <;> try rfl
    · exact undo h j (ne_zero_of_mem_unit_sphere
        (⟨_, radialUnit (overlap hx.1.1 hx.1.2)⟩ : S3)) v
    · simpa only [changeFrame, neg_neg, ContinuousLinearMap.id_apply] using
        undo (-h) (-j) (ne_zero_of_mem_unit_sphere
          (⟨_, radialUnit (overlap hx.1.2 hx.1.1)⟩ : S3)) v

theorem presentsBundle (h j : ℤ) : Presents (bundle h j) h j := by
  refine ⟨rfl, Quaternion.finrank_eq_four, ?_, ?_⟩
  · intro u v
    change rot h j (radial u.val) v = _
    have hr : radial u.val = u.val := by simp [radial]
    rw [hr]
    rfl
  intro i k
  cases i <;> cases k
  · refine ⟨⟨Prod.snd, fun _ _ => contDiffAt_snd, fun _ _ _ => rfl⟩, fun _ _ =>
      ⟨fun _ => rfl, ?_⟩⟩
    change 0 < LinearMap.det (LinearMap.id : ℍ →ₗ[ℝ] ℍ)
    rw [LinearMap.det_id]
    exact zero_lt_one
  · exact ⟨⟨_, smoothRot h j, fun _ _ _ => rfl⟩, fun _ hx =>
      rotSO h j ⟨_, radialUnit (overlap hx.1 hx.2)⟩⟩
  · exact ⟨⟨_, smoothRot (-h) (-j), fun _ _ _ => rfl⟩, fun _ hx =>
      rotSO (-h) (-j) ⟨_, radialUnit (overlap hx.2 hx.1)⟩⟩
  · refine ⟨⟨Prod.snd, fun _ _ => contDiffAt_snd, fun _ _ _ => rfl⟩, fun _ _ =>
      ⟨fun _ => rfl, ?_⟩⟩
    change 0 < LinearMap.det (LinearMap.id : ℍ →ₗ[ℝ] ℍ)
    rw [LinearMap.det_id]
    exact zero_lt_one

theorem quaternionEuler : quaternionEulerSpec := by
  intro h j
  have H := presentsBundle h j
  refine ⟨bundle h j, H, obstruction H, fun u => ?_, powerDegree _⟩
  rw [H.2.2.1, zpow_add]
  simp [action]

/-- The actual bundle associated to the transition data, in the finite-rank
interface used by the Thom and sphere-bundle sequences. -/
def vectorBundle (h j : ℤ) : JointTopology.VBundle ℝ S4 where
  F := ℍ
  E := (bundle h j).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup ℍ)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ ℍ)

theorem vectorBundle_rank (h j : ℤ) : (vectorBundle h j).rank = 4 :=
  Quaternion.finrank_eq_four

def half (i : Bool) : Set S4 :=
  {x | if i then x.val.2 ≤ 0 else 0 ≤ x.val.2}

theorem half_subset (i : Bool) : half i ⊆ patch i := by
  intro x hx
  by_cases h : x.val.1 = 0
  · have he := x.property
    rw [h, norm_zero] at he
    right
    cases i <;> simp [half] at hx ⊢ <;> nlinarith
  exact Or.inl h

private theorem diskBound (x : Disk) : 0 ≤ 1 - ‖x.val‖ ^ 2 := by
  have h := mem_closedBall_zero_iff.mp x.property
  nlinarith [norm_nonneg x.val]

/-- Horizontal coordinates identify either closed hemisphere with the disk. -/
def diskChart (i : Bool) : Disk ≃ₜ ↥(half i) where
  toFun x := ⟨⟨(x.val, if i then -Real.sqrt (1 - ‖x.val‖ ^ 2)
      else Real.sqrt (1 - ‖x.val‖ ^ 2)), by
        cases i <;> simp [Real.sq_sqrt (diskBound x)]⟩, by
          cases i <;> simp [half, Real.sqrt_nonneg]⟩
  invFun y := ⟨y.val.val.1, mem_closedBall_zero_iff.mpr (by
    nlinarith [y.val.property, sq_nonneg y.val.val.2])⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    have eq : 1 - ‖y.val.val.1‖ ^ 2 = y.val.val.2 ^ 2 := by linarith [y.val.property]
    have hy := y.property
    change (if i then y.val.val.2 ≤ 0 else 0 ≤ y.val.val.2) at hy
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy
    · simp [eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hy]
    · simp [eq, Real.sqrt_sq_eq_abs, abs_of_nonpos hy]
  continuous_toFun := by cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  continuous_invFun := by fun_prop

theorem diskChart_edge (i : Bool) (u : S3) : (diskChart i (edge u)).val = rim u := by
  apply Subtype.ext
  cases i <;> simp [diskChart, edge, rim]

theorem frame_change (h j : ℤ) (u : S3) (v : ℍ) :
    ((bundle h j).localTriv false).coordChangeL ℝ ((bundle h j).localTriv true)
      (rim u) v = action h j u.val v := by
  have hm (i : Bool) : rim u ∈ ((bundle h j).localTriv i).baseSet := by
    rw [← VectorBundleCore.baseSet_at]
    exact Or.inl (ne_zero_of_mem_unit_sphere u)
  exact ((bundle h j).localTriv_coordChange_eq false true ⟨hm false, hm true⟩ v).trans
    ((presentsBundle h j).2.2.1 u v)

end IndexGeometry.TOP08.QuaternionClutch
