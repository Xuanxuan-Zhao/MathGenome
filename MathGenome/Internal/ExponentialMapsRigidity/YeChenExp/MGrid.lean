import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MGrid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M133
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLogDeriv
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontalLift
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function MeasureTheory Set Metric
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp.MGrid

local notation "orbitLogModulus" => Specs.YeChenExp.MGaps.orbitLogModulus
local notation "priorLogMax" => Specs.YeChenExp.MGaps.priorLogMax
local notation "recordGap" => Specs.YeChenExp.MGaps.recordGap
local notation "chartDepth" => Specs.YeChenExp.MHorizontal.HorizontalChart.B
local notation "chartValue" => Specs.YeChenExp.MHorizontal.HorizontalChart.w
open private cutoffStripWidth_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M133
open private pair_cover from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal
open private distance_lt_iff disk_distance_zero_value distance_lt_top_mem_component
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem firstGapTime_spec {c : Parameter} {q : ℝ} {x : ℂ}
    (h : ∃ n : ℕ, 0 < n ∧ q < recordGap c n x) :
    0 < firstGapTime c q x ∧ q < recordGap c (firstGapTime c q x) x :=
  Nat.sInf_mem h

private theorem firstGapTime_eq {c : Parameter} {q : ℝ} {x : ℂ} {n : ℕ}
    (hn : 0 < n) (h : q < recordGap c n x)
    (he : ∀ j, 0 < j → j < n → recordGap c j x ≤ q) :
    firstGapTime c q x = n := by
  refine le_antisymm (Nat.sInf_le (s := {j | 0 < j ∧ q < recordGap c j x}) ⟨hn, h⟩) ?_
  have hs := firstGapTime_spec (c := c) (x := x) ⟨n, hn, h⟩
  exact le_of_not_gt fun hj => (not_lt_of_ge (he _ hs.1 hj)) hs.2

private theorem firstGapTime_earlier {c : Parameter} {q : ℝ} {x : ℂ} {j : ℕ}
    (hj : 0 < j) (hlt : j < firstGapTime c q x) : recordGap c j x ≤ q :=
  le_of_not_gt fun h => Nat.notMem_of_lt_sInf hlt ⟨hj, h⟩

private theorem prior_max_succ_eq (c : Parameter) (n : ℕ) (x : ℂ) :
    priorLogMax c (n + 1) x = max (orbitLogModulus c n x) (priorLogMax c n x) := by
  let F := (Finset.range n).image (fun j => orbitLogModulus c j x)
  let t := orbitLogModulus c n x
  have he : (Finset.range (n + 1)).image (fun j => orbitLogModulus c j x) = insert t F := by
    rw [Finset.range_add_one, Finset.image_insert]
  unfold Specs.YeChenExp.MGaps.priorLogMax
  simp only [he, Finset.insert_comm (0 : ℝ) t]
  exact Finset.max'_insert t (insert 0 F) (Finset.insert_nonempty _ _)

private theorem priorLogMax_nonneg (c : Parameter) (n : ℕ) (x : ℂ) :
    0 ≤ priorLogMax c n x :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem priorLogMax_change {c : Parameter} {n : ℕ} {x y : ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ j < n, |orbitLogModulus c j y - orbitLogModulus c j x| ≤ C) :
    |priorLogMax c n y - priorLogMax c n x| ≤ C := by
  induction n with
  | zero => simpa [Specs.YeChenExp.MGaps.priorLogMax] using hC
  | succ n ih =>
    have ht := abs_le.mp (h n (Nat.lt_succ_self n))
    have hm := abs_le.mp (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))
    rw [prior_max_succ_eq, prior_max_succ_eq, abs_le]
    constructor
    · rcases le_total (orbitLogModulus c n x) (priorLogMax c n x) with hx | hx
      · rw [max_eq_right hx]
        linarith [le_max_right (orbitLogModulus c n y) (priorLogMax c n y)]
      · rw [max_eq_left hx]
        linarith [le_max_left (orbitLogModulus c n y) (priorLogMax c n y)]
    · rcases le_total (orbitLogModulus c n y) (priorLogMax c n y) with hy | hy
      · rw [max_eq_right hy]
        linarith [le_max_right (orbitLogModulus c n x) (priorLogMax c n x)]
      · rw [max_eq_left hy]
        linarith [le_max_left (orbitLogModulus c n x) (priorLogMax c n x)]

private theorem measurable_orbitLogModulus (c : Parameter) (n : ℕ) :
    Measurable (orbitLogModulus c n) := by
  have hf : Continuous (f c) := by unfold f; fun_prop
  exact ((hf.iterate n).norm.measurable.log).neg

private theorem measurable_priorLogMax (c : Parameter) (n : ℕ) :
    Measurable (priorLogMax c n) := by
  induction n with
  | zero =>
    change Measurable (fun x : ℂ => priorLogMax c 0 x)
    simp [Specs.YeChenExp.MGaps.priorLogMax]
  | succ n ih =>
    change Measurable (fun x => priorLogMax c (n + 1) x)
    simpa only [prior_max_succ_eq] using (measurable_orbitLogModulus c n).max ih

private theorem measurable_firstGapTime (c : Parameter) (q : ℝ) :
    Measurable (firstGapTime c q) := by
  have hg (j : ℕ) : Measurable (recordGap c j) :=
    (measurable_orbitLogModulus c j).sub (measurable_priorLogMax c j)
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have he : firstGapTime c q ⁻¹' {0} =
        ⋂ j : ℕ, ⋂ _ : 0 < j, {x : ℂ | recordGap c j x ≤ q} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hn j hj
        by_contra! h
        exact (Nat.ne_of_gt (firstGapTime_spec (c := c) (x := x) ⟨j, hj, h⟩).1) hn
      · intro h
        have he : {j : ℕ | 0 < j ∧ q < recordGap c j x} = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr fun j hj => (not_lt_of_ge (h j hj.1)) hj.2
        simp [firstGapTime, he]
    rw [he]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (hg j) measurable_const
  | succ n =>
    have he : firstGapTime c q ⁻¹' {n + 1} =
        {x : ℂ | q < recordGap c (n + 1) x} ∩
          (⋂ j : ℕ, ⋂ _ : 0 < j, ⋂ _ : j < n + 1, {x : ℂ | recordGap c j x ≤ q}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        constructor
        · have hn : 0 < firstGapTime c q x := by omega
          have hs : {j : ℕ | 0 < j ∧ q < recordGap c j x}.Nonempty := by
            by_contra! he
            have hz := Nat.sInf_empty
            unfold firstGapTime at hn
            rw [he, hz] at hn
            exact (lt_irrefl _ hn)
          simpa only [h] using (firstGapTime_spec (c := c) (x := x) hs).2
        · exact fun j hj hjn => firstGapTime_earlier hj (h.symm ▸ hjn)
      · exact fun ⟨hn, hj⟩ => firstGapTime_eq (Nat.succ_pos _) hn hj
    rw [he]
    exact (measurableSet_lt measurable_const (hg _)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le (hg j) measurable_const)

private theorem measurable_gridLevel (c : Parameter) (M : GridSize) :
    Measurable (gridLevel c M) := by
  let m : ℝ := M.val
  have h : Measurable (fun (p : ℂ × ℕ) => priorLogMax c p.2 p.1) :=
    measurable_from_prod_countable_left
      (f := fun p : ℂ × ℕ => priorLogMax c p.2 p.1) (measurable_priorLogMax c)
  have hpair : Measurable (fun x : ℂ => (x, firstGapTime c (m ^ 2) x)) :=
    (measurable_id : Measurable (id : ℂ → ℂ)).prodMk (measurable_firstGapTime c (m ^ 2))
  have ha : Measurable (fun x : ℂ => priorLogMax c (firstGapTime c (m ^ 2) x) x) := by
    exact Measurable.comp (g := fun p : ℂ × ℕ => priorLogMax c p.2 p.1)
      (f := fun x : ℂ => (x, firstGapTime c (m ^ 2) x)) h hpair
  have hm : Measurable (fun _ : ℂ => m) := measurable_const
  have hq : Measurable (fun x : ℂ => (priorLogMax c (firstGapTime c (m ^ 2) x) x + m) / m) :=
    (ha.add hm).div hm
  have hi : Measurable (gridIndex c M) := by
    change Measurable (fun x : ℂ =>
      ⌈(priorLogMax c (firstGapTime c (m ^ 2) x) x + m) / m⌉₊)
    exact hq.nat_ceil
  have hcast := measurable_of_countable (fun n : ℕ => (n : ℝ))
  change Measurable (fun x => m * (gridIndex c M x : ℝ))
  exact hm.mul (hcast.comp hi)

private theorem gridSize_three (M : GridSize) : (3 : ℝ) ≤ M.val := by exact_mod_cast M.property

private theorem gridLevel_shift (c : Parameter) (M : GridSize) (x : ℂ) :
    let m : ℝ := M.val
    let a := priorLogMax c (firstGapTime c (m ^ 2) x) x
    m ≤ gridLevel c M x - a ∧ gridLevel c M x - a < 2 * m := by
  intro m a
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) (gridSize_three M)
  have ha : 0 ≤ a := priorLogMax_nonneg c _ _
  have h := Nat.le_ceil ((a + m) / m)
  have h' := Nat.ceil_lt_add_one (div_nonneg (add_nonneg ha hm.le) hm.le)
  change m ≤ m * (⌈(a + m) / m⌉₊ : ℝ) - a ∧
    m * (⌈(a + m) / m⌉₊ : ℝ) - a < 2 * m
  constructor
  · have := (div_le_iff₀ hm).mp h
    linarith
  · have := (lt_div_iff₀ hm).mp (show (⌈(a + m) / m⌉₊ : ℝ) <
        (a + m + m) / m by rwa [add_div (a + m) m m, div_self hm.ne'])
    linarith

private theorem interval_grid_encard (m a C : ℝ) (hm : 0 < m) (hC : 2 * C ≤ m) :
    ({i : ℕ | a + m - C ≤ m * i ∧ m * i < a + 2 * m + C} : Set ℕ).encard ≤ 2 := by
  let I := {i : ℕ | a + m - C ≤ m * i ∧ m * i < a + 2 * m + C}
  change I.encard ≤ 2
  rcases I.eq_empty_or_nonempty with h | h
  · simp [h]
  have hmin : sInf I ∈ I := Nat.sInf_mem h
  have hsub : I ⊆ {sInf I, sInf I + 1} := by
    intro i hi
    have h₁ := Nat.sInf_le hi
    have h₂ : i < sInf I + 2 := by
      by_contra! hbad
      have hc : ((sInf I : ℕ) : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hbad
      have hp := mul_le_mul_of_nonneg_left hc hm.le
      have hlow := hmin.1
      have hupp := hi.2
      linarith
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  exact (encard_le_encard hsub).trans (encard_pair (by omega : sInf I ≠ sInf I + 1)).le

-- A smaller fixed chart supplies one path and one length bound for every
-- source point and every sufficiently large grid size.
private theorem fixed_chart_path (N : ℝ) (hN : 1 < N) :
    ∃ (R L : ℝ) (γ : Path (-1 : ℂ) (-(N : ℂ))),
      Real.log N < R ∧ 0 ≤ L ∧
      IsSimplyConnected (horizontalChartDomain (ENNReal.ofReal R)) ∧
      IsOpen (horizontalChartDomain (ENNReal.ofReal R)) ∧
      horizontalChartDomain (ENNReal.ofReal R) ≠ univ ∧
      range γ ⊆ horizontalChartDomain (ENNReal.ofReal R) ∧
      PiecewiseC1 γ ∧ hyperbolicLength (horizontalChartDomain (ENNReal.ofReal R)) γ ≤
        ENNReal.ofReal L := by
  let R := Real.log N + 1
  let U := horizontalChartDomain (ENNReal.ofReal R)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN.le
  have hR : Real.log N < R := by dsimp [R]; linarith
  have hR₀ : 0 ≤ R := hlog.trans hR.le
  have hradius : ENNReal.ofReal (Real.log N) < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlog).mpr hR
  have hcenter : (-1 : ℂ) ∈ U := by
    apply horizontalChartDomain_neg_mem (ENNReal.ofReal R) 1 le_rfl
    rw [Real.log_one]
    exact (ENNReal.ofReal_le_ofReal hlog).trans_lt hradius
  have htarget : -(N : ℂ) ∈ U := horizontalChartDomain_neg_mem _ _ hN.le hradius
  obtain ⟨b, r, hball⟩ : ∃ (b : ℂ) (r : ℝ), U = ball b r := by
    have hp := (hyperbolicBall_halfPlane 0 (-1 : ℂ) R hR₀).1 (by norm_num)
    exact ⟨_, _, hp⟩
  have hconv : Convex ℝ U := hball ▸ convex_ball b r
  have hUopen : IsOpen U := hball ▸ isOpen_ball
  have hsc : IsSimplyConnected U := by
    change SimplyConnectedSpace U
    let : ContractibleSpace U := hconv.contractibleSpace ⟨-1, hcenter⟩
    infer_instance
  have hproper : U ≠ univ := by
    intro ha
    have ht : (0 : ℂ) ∈ U := ha.symm ▸ mem_univ _
    have hleft := connectedComponentIn_subset _ _ (distance_lt_top_mem_component
      ((show hyperbolicDistance leftHalfPlane (-1) 0 < ENNReal.ofReal R from ht).trans
        ENNReal.ofReal_lt_top))
    change (0 : ℂ).re < 0 at hleft
    norm_num at hleft
  have hr := isRiemannComponent_of_domain hUopen hsc hproper hcenter
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hr
  let p := (normalizedRiemannPair U (-1)).1
  let q := (normalizedRiemannPair U (-1)).2
  have hc := hconv.isPreconnected.connectedComponentIn hcenter
  have hcover : PointedDiskCover planeCharts (connectedComponentIn U (-1)) (-1) p :=
    ⟨pair_cover hp, hp0⟩
  have htcomp : -(N : ℂ) ∈ connectedComponentIn U (-1) := hc.symm ▸ htarget
  have hq := hp.2.2.2.1 htcomp
  have he : p (q (-(N : ℂ))) = -(N : ℂ) := hp.2.2.2.2.2 htcomp
  have hdt : hyperbolicDistance U (-1) (-(N : ℂ)) < ⊤ := by
    change -(N : ℂ) ∈ Specs.YeChenExp.Geometry.hyperbolicBall U (-1) ⊤
    rw [hyperbolicBall_image hUopen hcover]
    refine ⟨q (-(N : ℂ)), ?_, he⟩
    change hyperbolicDistance unitDisk 0 (q (-(N : ℂ))) < ⊤
    rw [disk_distance_zero_value hq]
    exact ENNReal.ofReal_lt_top
  obtain ⟨γ, hγ, hγU, hγfin⟩ := distance_lt_iff.mp hdt
  refine ⟨R, (hyperbolicLength U γ).toReal, γ, hR, ENNReal.toReal_nonneg, hsc,
    hUopen, hproper, hγU, hγ, ?_⟩
  rw [ENNReal.ofReal_toReal hγfin.ne]

private theorem orbit_log_succ (c : Parameter) (n : ℕ) (x : ℂ) :
    orbitLogModulus c (n + 1) x = -Real.log ‖(c : ℂ)‖ - ((f c)^[n] x).re := by
  unfold Specs.YeChenExp.MGaps.orbitLogModulus
  rw [iterate_succ_apply', Specs.YeChenExp.Exp.f, norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr c.property) (Real.exp_ne_zero _), Real.log_exp]
  change -(Real.log ‖(c : ℂ)‖ + ((f c)^[n] x).re) =
    -Real.log ‖(c : ℂ)‖ - ((f c)^[n] x).re
  ring

private theorem endpoint_logModulus {c : Parameter} {x : ℂ}
    (A : HorizontalChart c x) (κ N : ℝ)
    (hh : A.h = -κ - Real.log ‖(c : ℂ)‖)
    (hN : 1 < N) (hR : ENNReal.ofReal (Real.log N) < A.S) :
    orbitLogModulus c (A.k + 1) (A.P (-(N : ℂ))) = κ + N * chartDepth A := by
  have he := (HorizontalChart.stretch_lift A N hN hR).2
  change (f c)^[A.k] (A.P (-(N : ℂ))) = horizontalStretch A.h N (chartValue A) at he
  rw [orbit_log_succ, he, (horizontalStretch_coordinates _ _ _).1, hh]
  change -Real.log ‖(c : ℂ)‖ -
    (-κ - Real.log ‖(c : ℂ)‖ + N * ((chartValue A).re - (-κ - Real.log ‖(c : ℂ)‖))) =
      κ + N * (A.h - (chartValue A).re)
  rw [hh]
  ring


private def gridRadiusConstant : ℝ :=
  4 * Real.pi / Specs.YeChenExp.MCutoffEnergy.cutoffStripWidth 1

private theorem gridRadiusConstant_pos : 0 < gridRadiusConstant :=
  div_pos (by positivity) (cutoffStripWidth_pos (by norm_num))

private theorem grid_chart_exists (c : Parameter) (M : GridSize) (x : ℂ)
    (hc : ¬ Specs.YeChenExp.Exp.Hyperbolic c) (hx : x ≠ 0)
    (hg : ∀ q : ℝ, ∃ n : ℕ, 0 < n ∧ q < recordGap c n x) :
    let m : ℝ := M.val
    let n := firstGapTime c (m ^ 2) x
    let κ := gridLevel c M x
    ∃ A : HorizontalChart c x,
      A.k = n - 1 ∧ A.h = -κ - Real.log ‖(c : ℂ)‖ ∧
      chartDepth A = orbitLogModulus c n x - κ ∧
      ENNReal.ofReal (Real.log (m / gridRadiusConstant)) ≤ A.S ∧
      (∀ j < n, UnivalentOn (horizontalChartDomain A.S) ((f c)^[j] ∘ A.P) ∧
        0 ∉ ((f c)^[j] ∘ A.P) '' horizontalChartDomain A.S) := by
  intro m n κ
  have hm := gridSize_three M
  have ⟨hn, hgap⟩ := firstGapTime_spec (hg (m ^ 2))
  have ⟨hd, hd'⟩ := gridLevel_shift c M x
  have ha : priorLogMax c n x < κ := by linarith
  have hT : κ < orbitLogModulus c n x := by
    change m ^ 2 < orbitLogModulus c n x - priorLogMax c n x at hgap
    nlinarith
  obtain ⟨A, s, hk, hh, hB, _, _, _, hu, _, _, hloss⟩ :=
    first_entry_horizontal_chart c x n κ hc hx hn ha hT
  have hd₁ : 1 ≤ κ - priorLogMax c n x := by linarith
  have hS := (hloss 1 (by norm_num) hd₁).2.2
  refine ⟨A, hk, hh, hB, ?_, ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hS
    apply Real.log_le_log (div_pos (by linarith) gridRadiusConstant_pos)
    exact div_le_div_of_nonneg_right hd gridRadiusConstant_pos.le
  · intro j hj
    have ⟨hjU, hjO⟩ := hu j hj
    refine ⟨hjU, ?_⟩
    rintro ⟨z, hz, he⟩
    exact hjO hz (he.symm ▸ mem_closedBall_self (Real.exp_pos _).le)

private theorem gridRadius_eventually (R : ℝ) :
    ∃ M₀ : ℕ, ∀ M : GridSize, M₀ ≤ M.val →
      ENNReal.ofReal R < ENNReal.ofReal (Real.log ((M.val : ℝ) / gridRadiusConstant)) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (gridRadiusConstant * Real.exp (max R 0))
  refine ⟨M₀, fun M hM => ?_⟩
  have hM' : (M₀ : ℝ) ≤ M.val := by exact_mod_cast hM
  have h : Real.exp (max R 0) < (M.val : ℝ) / gridRadiusConstant :=
    (lt_div_iff₀ gridRadiusConstant_pos).mpr (by linarith)
  exact (ENNReal.ofReal_le_ofReal (le_max_left R 0)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right R 0)).mpr
      ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h)).mpr h))

private theorem chart_logModulus_change {c : Parameter} {x : ℂ}
    (A : HorizontalChart c x) {R L N : ℝ} (γ : Path (-1 : ℂ) (-(N : ℂ)))
    (hS : ENNReal.ofReal R ≤ A.S) (hL : 0 ≤ L)
    (hs : IsSimplyConnected (horizontalChartDomain (ENNReal.ofReal R)))
    (hopen : IsOpen (horizontalChartDomain (ENNReal.ofReal R)))
    (hp : horizontalChartDomain (ENNReal.ofReal R) ≠ univ)
    (hγU : range γ ⊆ horizontalChartDomain (ENNReal.ofReal R)) (hγ : PiecewiseC1 γ)
    (hγL : hyperbolicLength (horizontalChartDomain (ENNReal.ofReal R)) γ ≤ ENNReal.ofReal L)
    (j : ℕ) (hu : UnivalentOn (horizontalChartDomain A.S) ((f c)^[j] ∘ A.P))
    (ho : 0 ∉ ((f c)^[j] ∘ A.P) '' horizontalChartDomain A.S) :
    |orbitLogModulus c j (A.P (-(N : ℂ))) - orbitLogModulus c j x| ≤ 2 * L := by
  let U := horizontalChartDomain (ENNReal.ofReal R)
  have hsub : U ⊆ horizontalChartDomain A.S := fun _ hz => lt_of_lt_of_le hz hS
  have hu' : UnivalentOn U ((f c)^[j] ∘ A.P) :=
    ⟨⟨hopen, fun z hz => hu.1.2 z (hsub hz)⟩, hu.2.mono hsub⟩
  have he := logModulus_path_bound γ hs hp hu'
    (fun h => ho (image_mono hsub h)) hγU hγ
  have hbound := he.trans (show 2 * hyperbolicLength U γ ≤ 2 * ENNReal.ofReal L from by gcongr)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hL)).mp hbound
  change |-Real.log ‖(f c)^[j] (A.P (-(N : ℂ)))‖ - -Real.log ‖(f c)^[j] x‖| ≤ 2 * L
  simpa only [comp_apply, A.mark, neg_sub_neg, abs_sub_comm] using hreal

-- The earlier gaps change by at most twice the bound for the individual logs.
-- The factor N > 2 makes the stretched gap exceed the new threshold.
private theorem stretch_recovers_time {c : Parameter} {M : GridSize} {x y : ℂ}
    {N C B : ℝ} (hN : 2 < N) (hC : 0 ≤ C) (hsmall : 2 * C ≤ (M.val : ℝ))
    (hlarge : 2 * N + C < (N - 2) * (M.val : ℝ))
    (hn : 0 < firstGapTime c ((M.val : ℝ) ^ 2) x)
    (hB : (M.val : ℝ) ^ 2 - 2 * (M.val : ℝ) < B)
    (hchange : ∀ j < firstGapTime c ((M.val : ℝ) ^ 2) x,
      |orbitLogModulus c j y - orbitLogModulus c j x| ≤ C)
    (hT : orbitLogModulus c (firstGapTime c ((M.val : ℝ) ^ 2) x) y =
      gridLevel c M x + N * B) :
    firstGapTime c ((M.val : ℝ) ^ 2) x = firstGapTime c (2 * (M.val : ℝ) ^ 2) y := by
  let m : ℝ := M.val
  let n := firstGapTime c (m ^ 2) x
  have hm : 3 ≤ m := gridSize_three M
  change 2 * N + C < (N - 2) * m at hlarge
  change m ^ 2 - 2 * m < B at hB
  change 2 * C ≤ m at hsmall
  have hmax : priorLogMax c n y - priorLogMax c n x ≤ C :=
    (abs_le.mp (priorLogMax_change hC hchange)).2
  have hd : m ≤ gridLevel c M x - priorLogMax c n x :=
    (gridLevel_shift c M x).1
  have hmul := mul_lt_mul_of_pos_left hB (show 0 < N by linarith)
  have hmul' := mul_lt_mul_of_pos_right hlarge (show 0 < m by linarith)
  have hmul'' := mul_nonneg hC (show 0 ≤ m by linarith)
  apply Eq.symm
  apply firstGapTime_eq hn
  · change 2 * m ^ 2 < orbitLogModulus c n y - priorLogMax c n y
    rw [hT]
    have hlargegap : 2 * m ^ 2 < N * (m ^ 2 - 2 * m) := by
      nlinarith only [hmul', hmul'']
    have hCm : C ≤ m := by linarith
    linarith only [hmax, hd, hmul, hlargegap, hCm]
  · intro j hj hjn
    have hprev := firstGapTime_earlier hj hjn
    have ht := (abs_le.mp (hchange j hjn)).2
    have hp := (abs_le.mp (priorLogMax_change hC
      (fun i hi => hchange i (hi.trans hjn)))).1
    change orbitLogModulus c j x - priorLogMax c j x ≤ m ^ 2 at hprev
    change orbitLogModulus c j y - priorLogMax c j y ≤ 2 * m ^ 2
    have hm₀ : 0 ≤ m := by linarith
    have hm₁ : 0 ≤ m - 1 := by linarith
    have hm₂ : m ≤ m ^ 2 := by nlinarith [mul_nonneg hm₀ hm₁]
    linarith

/-- Grid selection and bounded multiplicity for horizontal stretches at first large gaps. -/
theorem grid_stretch : grid_stretch_type := by
  intro c E hc hE hgap
  choose A hk hh hB hS hu using fun (M : GridSize) (x : E) =>
    grid_chart_exists c M x hc (hgap x x.property).1 (hgap x x.property).2
  have hexhaust (R : ℝ) : ∃ M₀ : ℕ, ∀ M : GridSize, M₀ ≤ M.val →
      ∀ x : E, ENNReal.ofReal R < (A M x).S := by
    obtain ⟨M₀, hM₀⟩ := gridRadius_eventually R
    exact ⟨M₀, fun M hM x => (hM₀ M hM).trans_le (hS M x)⟩
  refine ⟨A, ?_, hexhaust, ?_⟩
  · intro M x m n κ a
    have hm := gridSize_three M
    have ⟨hn, hgn⟩ := firstGapTime_spec ((hgap x x.property).2 (m ^ 2))
    have ⟨hd, hd'⟩ := gridLevel_shift c M x
    have ha : 0 ≤ a := priorLogMax_nonneg c n x
    refine ⟨hn, hgn, fun j hj hjn => firstGapTime_earlier hj hjn, hd, hd',
      hk M x, hh M x, hB M x, ?_, ?_⟩
    · change m ^ 2 < orbitLogModulus c n x - a at hgn
      rw [hB M x]
      linarith
    · rw [hh M x]
      linarith
  · intro N hN
    have hN₁ : 1 < N := by linarith
    obtain ⟨R, L, γ, hR, hL, hs, hopen, hp, hγU, hγ, hγL⟩ := fixed_chart_path N hN₁
    obtain ⟨M₁, hM₁⟩ := hexhaust R
    let C := 2 * L
    have hC : 0 ≤ C := mul_nonneg (by norm_num) hL
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (max (2 * C) ((2 * N + C) / (N - 2)))
    refine ⟨C, hC, max M₁ M₂, ?_⟩
    intro M hM
    let m : ℝ := M.val
    have hm : 0 < m := lt_of_lt_of_le (by norm_num) (gridSize_three M)
    have hM₂' : (M₂ : ℝ) ≤ m := by
      change (M₂ : ℝ) ≤ (M.val : ℝ)
      exact_mod_cast (le_max_right M₁ M₂).trans hM
    have hsmall : 2 * C ≤ m := (le_max_left _ _).trans (hM₂.trans_le hM₂').le
    have hlarge : 2 * N + C < (N - 2) * m := by
      have hm' := (le_max_right (2 * C) _).trans_lt (hM₂.trans_le hM₂')
      linarith [(div_lt_iff₀ (sub_pos.mpr hN)).mp hm']
    have hfull := hM₁ M ((le_max_left M₁ M₂).trans hM)
    have hradius (x : E) : ENNReal.ofReal (Real.log N) < (A M x).S :=
      (ENNReal.ofReal_le_ofReal hR.le).trans_lt (hfull x)
    let label : ℂ → ℕ × ℝ := fun x =>
      (firstGapTime c (m ^ 2) x - 1, -gridLevel c M x - Real.log ‖(c : ℂ)‖)
    have hlabel (x : E) : ((A M x).k, (A M x).h) = label x :=
      Prod.ext (hk M x) (hh M x)
    have hlabelM : Measurable label :=
      ((measurable_of_countable (fun n : ℕ => n - 1)).comp
        (measurable_firstGapTime c _)).prodMk
        ((measurable_gridLevel c M).neg.sub measurable_const)
    let D : MHorizontalLift.StretchData c N :=
      { one_lt := hN₁
        A := E
        measurable_A := hE
        chart := A M
        radius := hradius
        countable_labels := by
          have he : (range fun x : E => ((A M x).k, (A M x).h)) ⊆
              range (fun p : ℕ × ℕ => (p.1, -m * p.2 - Real.log ‖(c : ℂ)‖)) := by
            rintro _ ⟨x, rfl⟩
            refine ⟨((A M x).k, gridIndex c M x), ?_⟩
            simp only [hh, gridLevel, neg_mul, m]
          exact (countable_range _).mono he
        measurable_fiber := by
          intro l
          have he : {x : ℂ | ∃ hx : x ∈ E, ((A M ⟨x, hx⟩).k, (A M ⟨x, hx⟩).h) = l} =
              E ∩ label ⁻¹' {l} := by
            ext x
            simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
            exact ⟨fun ⟨hx, he⟩ => ⟨hx, (hlabel ⟨x, hx⟩).symm.trans he⟩,
              fun ⟨hx, he⟩ => ⟨hx, (hlabel ⟨x, hx⟩).trans he⟩⟩
          rw [he]
          exact hE.inter (hlabelM (measurableSet_singleton l)).nullMeasurableSet }
    have hend (x : E) : MHorizontalLift.endpoint D x = (A M x).P (-(N : ℂ)) :=
      dite_eq_left x.property
    have houtput (x : E) :
        let n := firstGapTime c (m ^ 2) x
        let y := MHorizontalLift.endpoint D x
        (∀ j < n, |orbitLogModulus c j y - orbitLogModulus c j x| ≤ C) ∧
        |priorLogMax c n y - priorLogMax c n x| ≤ C ∧
        orbitLogModulus c n y = gridLevel c M x + N * chartDepth (A M x) ∧
        n = firstGapTime c (2 * m ^ 2) y ∧
        gridIndex c M x ∈ candidateLevels c M C y := by
      intro n y
      have ⟨hn, hgn⟩ := firstGapTime_spec ((hgap x x.property).2 (m ^ 2))
      have ⟨hd, hd'⟩ := gridLevel_shift c M x
      have hchange (j : ℕ) (hj : j < n) :
          |orbitLogModulus c j y - orbitLogModulus c j x| ≤ C := by
        rw [show y = (A M x).P (-(N : ℂ)) from hend x]
        exact chart_logModulus_change (A M x) γ (hfull x).le hL hs hopen hp hγU hγ hγL j
          (hu M x j hj).1 (hu M x j hj).2
      have hmax := priorLogMax_change hC hchange
      have hT := endpoint_logModulus (A M x) (gridLevel c M x) N (hh M x) hN₁ (hradius x)
      rw [hk M x, Nat.sub_add_cancel (Nat.succ_le_of_lt hn), ← hend x] at hT
      have hdeep : m ^ 2 - 2 * m < chartDepth (A M x) := by
        change m ^ 2 < orbitLogModulus c n x - priorLogMax c n x at hgn
        rw [hB M x]
        linarith
      have htime : n = firstGapTime c (2 * m ^ 2) y :=
        stretch_recovers_time hN hC hsmall hlarge hn hdeep hchange hT
      refine ⟨hchange, hmax, hT, htime, ?_⟩
      change priorLogMax c (firstGapTime c (2 * m ^ 2) y) y + m - C ≤ gridLevel c M x ∧
        gridLevel c M x < priorLogMax c (firstGapTime c (2 * m ^ 2) y) y + 2 * m + C
      rw [← htime]
      have hb := abs_le.mp hmax
      constructor <;> linarith
    refine ⟨D, rfl, fun _ => rfl, houtput, ?_⟩
    intro y
    -- On an endpoint fiber the time is fixed. At each of the remaining
    -- grid levels the two marked charts lift the same reversed segment.
    have hcand : (candidateLevels c M C y).encard ≤ 2 :=
      interval_grid_encard m _ C hm hsmall
    refine ⟨hcand, le_trans (encard_le_encard_of_injOn (f := gridIndex c M) ?_ ?_) hcand⟩
    · rintro x ⟨hx, he⟩
      exact he ▸ (houtput ⟨x, hx⟩).2.2.2.2
    · rintro x ⟨hx, hex⟩ z ⟨hz, hez⟩ hi
      let xE : E := ⟨x, hx⟩
      let zE : E := ⟨z, hz⟩
      have htime := ((houtput xE).2.2.2.1.trans
        (congrArg (firstGapTime c (2 * m ^ 2)) (hex.trans hez.symm))).trans
        (houtput zE).2.2.2.1.symm
      apply MHorizontalLift.recover_source (A M xE) (A M zE) hN₁ (hradius xE) (hradius zE)
      · rw [hk, hk, htime]
      · rw [hh, hh]
        change -gridLevel c M x - Real.log ‖(c : ℂ)‖ =
          -gridLevel c M z - Real.log ‖(c : ℂ)‖
        simp only [gridLevel, hi]
      · exact (hend xE).symm.trans ((hex.trans hez.symm).trans (hend zE))

end YeChenExp
