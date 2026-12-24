import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPeriodJordan
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SimpleIndex
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.ResidueCycle
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.IndexComputations

noncomputable section

open Set Metric D12Complex
open scoped BigOperators

namespace YeChenII

open RtPeriodJordanSpec

private def twoPathCycle (p q : PiecewiseC1Path) (hp : p.IsClosed) (hq : q.IsClosed)
    (m n : ℤ) : IntegralCycle :=
  ⟨Finsupp.single p m + Finsupp.single q n, by
    classical
    intro path hpath
    by_cases h : path = p
    · exact h ▸ hp
    by_cases h' : path = q
    · exact h' ▸ hq
    exact (Finsupp.mem_support_iff.mp hpath (by simp [Ne.symm h,
      Ne.symm h'])).elim⟩

private theorem twoPathCycle_trace {p q : PiecewiseC1Path} {hp : p.IsClosed} {hq : q.IsClosed}
    {m n : ℤ} {a : ℂ} (ha : a ∈ (twoPathCycle p q hp hq m n).trace) :
    (m ≠ 0 ∧ a ∈ p.trace) ∨ (n ≠ 0 ∧ a ∈ q.trace) := by
  classical
  obtain ⟨path, hpath, hat⟩ := (IntegralChain.mem_trace_iff _ _).mp ha
  change (Finsupp.single p m + Finsupp.single q n) path ≠ 0 at hpath
  simp only [Finsupp.add_apply, Finsupp.single_apply] at hpath
  by_contra h
  apply hpath
  have hm : (if p = path then m else 0) = 0 := by
    split_ifs with he
    · by_contra hm
      exact h (Or.inl ⟨hm, he.symm ▸ hat⟩)
    · rfl
  have hn : (if q = path then n else 0) = 0 := by
    split_ifs with he
    · by_contra hn
      exact h (Or.inr ⟨hn, he.symm ▸ hat⟩)
    · rfl
  rw [hm, hn, add_zero]

private theorem twoPathCycle_integral (p q : PiecewiseC1Path) (hp : p.IsClosed)
    (hq : q.IsClosed) (m n : ℤ) (f : ℂ → ℂ) :
    (twoPathCycle p q hp hq m n).integral f =
      (m : ℂ) * p.integral f + (n : ℂ) * q.integral f := by
  classical
  change IntegralChain.integral (Finsupp.single p m + Finsupp.single q n) f = _
  rw [IndexOperationsHomotopy.chain_integral_add]
  simp [IntegralChain.integral]

private theorem twoPathCycle_index (p q : PiecewiseC1Path) (hp : p.IsClosed)
    (hq : q.IsClosed) (m n : ℤ) (a : ℂ)
    (hpa : m ≠ 0 → a ∉ p.trace) (hqa : n ≠ 0 → a ∉ q.trace) :
    (twoPathCycle p q hp hq m n).index a = (m : ℂ) * p.index a + (n : ℂ) * q.index a := by
  rw [IntegralCycle.index_eq_integral _ _ (fun h => (twoPathCycle_trace h).elim
    (fun hp' => hpa hp'.1 hp'.2) (fun hq' => hqa hq'.1 hq'.2)), twoPathCycle_integral, mul_add]
  congr 1
  · by_cases hm : m = 0
    · simp [hm]
    · rw [IndexOperationsHomotopy.path_index_eq_integral p a (hpa hm)]
      ring
  · by_cases hn : n = 0
    · simp [hn]
    · rw [IndexOperationsHomotopy.path_index_eq_integral q a (hqa hn)]
      ring

private theorem poles_mem_region (d : PeriodData) {a : ℂ} (ha : a ∈ d.poles) :
    a ∈ d.region := by
  obtain ⟨ho, hi⟩ := d.poles_interior a ha
  refine ⟨ball_subset_closedBall ho, ?_⟩
  rcases hi with h | h
  · simp [h]
  · exact fun hab => h.not_gt (mem_ball.mp hab)

private theorem cycle_residue_formula (d : PeriodData) (Γ : IntegralCycle)
    (htrace : Γ.trace ⊆ d.region) (havoid : Disjoint Γ.trace (d.poles : Set ℂ))
    (hzero : ∀ a ∉ d.region, Γ.index a = 0) :
    Γ.integral d.coefficient = (2 * Real.pi * Complex.I : ℂ) *
      ∑ a ∈ d.poles, Γ.index a * Residue.residue d.coefficient a := by
  classical
  -- The open neighborhood includes the entire closed region, so a cycle
  -- can meet a boundary circle while still satisfying the trace hypothesis.
  obtain ⟨s, hs, he⟩ := ResidueCycle.residue_theorem d.neighborhood
    (d.poles : Set ℂ) d.coefficient Γ d.isOpen_neighborhood
    (fun _ ha => d.region_subset (poles_mem_region d ha))
    (d.poles.finite_toSet.isClosed.preimage continuous_subtype_val) d.poles.finite_toSet.isDiscrete
    d.holomorphic_off_poles (htrace.trans d.region_subset) havoid
    (fun a ha => hzero a (fun h => ha (d.region_subset h)))
  rw [he]
  congr 1
  apply Finset.sum_subset
  · exact fun a ha => ((hs a).mp ha).1
  · intro a ha has
    have hz : Γ.index a = 0 := by
      by_contra h
      exact has ((hs a).mpr ⟨ha, h⟩)
    simp [hz]

private def residueMass (d : PeriodData) : ℝ :=
  2 * Real.pi * ∑ a ∈ d.poles, (Residue.residue d.coefficient a).re

private theorem im_residue_factor (z : ℂ) :
    ((2 * Real.pi * Complex.I : ℂ) * z).im = 2 * Real.pi * z.re := by
  simp [Complex.mul_im, Complex.mul_re]

private theorem cycle_period_bounds (d : PeriodData) (Γ : IntegralCycle)
    (htrace : Γ.trace ⊆ d.region) (havoid : Disjoint Γ.trace (d.poles : Set ℂ))
    (hzero : ∀ a ∉ d.region, Γ.index a = 0)
    (hindex : ∀ a ∈ d.poles, Γ.index a = 0 ∨ Γ.index a = 1) :
    0 ≤ (Γ.integral d.coefficient).im ∧ (Γ.integral d.coefficient).im ≤ residueMass d := by
  rw [cycle_residue_formula d Γ htrace havoid hzero, im_residue_factor]
  rw [show (∑ a ∈ d.poles, Γ.index a * Residue.residue d.coefficient a).re =
    ∑ a ∈ d.poles, (Γ.index a * Residue.residue d.coefficient a).re from
    map_sum Complex.reCLM _ _]
  have hterm (a : ℂ) (ha : a ∈ d.poles) :
      0 ≤ (Γ.index a * Residue.residue d.coefficient a).re ∧
        (Γ.index a * Residue.residue d.coefficient a).re ≤
          (Residue.residue d.coefficient a).re := by
    rcases hindex a ha with h | h <;> simp [h, d.residue_nonneg a ha]
  exact ⟨mul_nonneg Real.two_pi_pos.le (Finset.sum_nonneg (fun a ha => (hterm a ha).1)),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha => (hterm a ha).2))
      Real.two_pi_pos.le⟩

private abbrev circle (c : ℂ) (r : ℝ) := DiskCauchyFormula.circlePath c r

private theorem outerCircle_region (d : PeriodData) :
    (circle d.center d.outerRadius).trace ⊆ d.region := by
  rw [DiskCauchyFormula.circlePath_trace _ _ (d.inner_nonneg.trans d.radii_lt.le)]
  intro a ha
  have hd := mem_sphere.mp ha
  exact ⟨mem_closedBall.mpr hd.le, fun h => d.radii_lt.not_gt (hd ▸ mem_ball.mp h)⟩

private theorem innerCircle_region (d : PeriodData) :
    (circle d.center d.innerRadius).trace ⊆ d.region := by
  rw [DiskCauchyFormula.circlePath_trace _ _ d.inner_nonneg]
  intro a ha
  have hd := mem_sphere.mp ha
  exact ⟨mem_closedBall.mpr (hd.le.trans d.radii_lt.le), fun h => hd.not_lt (mem_ball.mp h)⟩

private theorem outerCircle_avoids (d : PeriodData) {a : ℂ} (ha : a ∈ d.poles) :
    a ∉ (circle d.center d.outerRadius).trace := by
  rw [DiskCauchyFormula.circlePath_trace _ _ (d.inner_nonneg.trans d.radii_lt.le)]
  exact fun h => (mem_ball.mp (d.poles_interior a ha).1).ne (mem_sphere.mp h)

private theorem innerCircle_avoids (d : PeriodData) (hr : d.innerRadius ≠ 0)
    {a : ℂ} (ha : a ∈ d.poles) : a ∉ (circle d.center d.innerRadius).trace := by
  rw [DiskCauchyFormula.circlePath_trace _ _ d.inner_nonneg]
  exact fun h => ((d.poles_interior a ha).2.resolve_left hr).ne' (mem_sphere.mp h)

private theorem circle_index_interior {c a : ℂ} {r : ℝ} (h : dist a c < r) :
    (circle c r).index a = 1 :=
  IndexComputations.circle_index_interior c a r (lt_of_le_of_lt dist_nonneg h)
    (dist_eq_norm a c ▸ h)

private theorem circle_index_exterior {c a : ℂ} {r : ℝ} (hr : 0 < r) (h : r < dist a c) :
    (circle c r).index a = 0 :=
  IndexComputations.circle_index_exterior c a r hr (dist_eq_norm a c ▸ h)

private theorem region_exterior (d : PeriodData) {a : ℂ} (ha : a ∉ d.region) :
    d.outerRadius < dist a d.center ∨ a ∈ ball d.center d.innerRadius := by
  by_contra! h
  exact ha ⟨mem_closedBall.mpr h.1, h.2⟩

private theorem circle_trace_avoids_of_dist {c a : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : dist a c ≠ r) :
    a ∉ (circle c r).trace := by
  rwa [DiskCauchyFormula.circlePath_trace _ _ hr, mem_sphere]

private theorem im_twoPathCycle (p q : PiecewiseC1Path) (hp : p.IsClosed)
    (hq : q.IsClosed) (m n : ℤ) (f : ℂ → ℂ) :
    ((twoPathCycle p q hp hq m n).integral f).im =
      (m : ℝ) * (p.integral f).im + (n : ℝ) * (q.integral f).im := by
  rw [twoPathCycle_integral]
  simp [Complex.mul_im]

theorem boundaryResidueSum : boundaryResidueSum_type := by
  classical
  intro d
  let p := circle d.center d.outerRadius
  let q := circle d.center d.innerRadius
  let n : ℤ := if d.innerRadius = 0 then 0 else -1
  let hp := DiskCauchyFormula.circlePath_closed d.center d.outerRadius
  let hq := DiskCauchyFormula.circlePath_closed d.center d.innerRadius
  let Γ := twoPathCycle p q hp hq 1 n
  have hn (h : n ≠ 0) : d.innerRadius ≠ 0 := fun hr => h (by simp [n, hr])
  have hR := d.inner_nonneg.trans_lt d.radii_lt
  have ht : Γ.trace ⊆ d.region := fun _ ha =>
    (twoPathCycle_trace ha).elim (fun h => outerCircle_region d h.2)
      (fun h => innerCircle_region d h.2)
  have ha : Disjoint Γ.trace (d.poles : Set ℂ) := Set.disjoint_left.mpr fun _ hx hz =>
    (twoPathCycle_trace hx).elim (fun h => outerCircle_avoids d hz h.2)
      (fun h => innerCircle_avoids d (hn h.1) hz h.2)
  have hidx : ∀ a ∈ d.poles, Γ.index a = 1 := by
    intro a ha
    rw [twoPathCycle_index p q hp hq _ _ _ (fun _ => outerCircle_avoids d ha)
      (fun h => innerCircle_avoids d (hn h) ha)]
    have houter : p.index a = 1 := circle_index_interior (mem_ball.mp (d.poles_interior a ha).1)
    by_cases hr : d.innerRadius = 0
    · simp [houter, n, hr]
    · have hi := (d.poles_interior a ha).2.resolve_left hr
      have hinner : q.index a = 0 := circle_index_exterior
        (lt_of_le_of_ne d.inner_nonneg (Ne.symm hr)) hi
      simp [houter, hinner]
  have hz : ∀ a ∉ d.region, Γ.index a = 0 := by
    intro a ha
    rcases region_exterior d ha with ho | hi
    · have hi' := d.radii_lt.trans ho
      rw [twoPathCycle_index p q hp hq _ _ _
        (fun _ => circle_trace_avoids_of_dist hR.le ho.ne')
        (fun _ => circle_trace_avoids_of_dist d.inner_nonneg hi'.ne')]
      have houter : p.index a = 0 := circle_index_exterior hR ho
      by_cases hr : d.innerRadius = 0
      · simp [houter, n, hr]
      · have hinner : q.index a = 0 := circle_index_exterior
          (lt_of_le_of_ne d.inner_nonneg (Ne.symm hr)) hi'
        simp [houter, hinner]
    · have hi' := mem_ball.mp hi
      have ho := hi'.trans d.radii_lt
      rw [twoPathCycle_index p q hp hq _ _ _
        (fun _ => circle_trace_avoids_of_dist hR.le ho.ne)
        (fun _ => circle_trace_avoids_of_dist d.inner_nonneg hi'.ne)]
      have houter : p.index a = 1 := circle_index_interior ho
      have hinner : q.index a = 1 := circle_index_interior hi'
      have hr := (dist_nonneg.trans_lt hi').ne'
      simp [houter, hinner, n, hr]
  have he := cycle_residue_formula d Γ ht ha hz
  rw [Finset.sum_congr rfl (fun a ha => by rw [hidx a ha, one_mul])] at he
  have him := congrArg Complex.im he
  rw [im_residue_factor, show (∑ a ∈ d.poles, Residue.residue d.coefficient a).re =
    ∑ a ∈ d.poles, (Residue.residue d.coefficient a).re from map_sum Complex.reCLM _ _,
    show Γ = twoPathCycle p q hp hq 1 n from rfl, im_twoPathCycle] at him
  by_cases hr : d.innerRadius = 0
  · simpa [p, q, n, PeriodData.outerPeriod, PeriodData.innerPeriod, hr,
      DiskCauchyFormula.circlePath] using him.symm
  · simpa [p, q, n, PeriodData.outerPeriod, PeriodData.innerPeriod, hr,
      DiskCauchyFormula.circlePath] using him.symm

/-- Multiplying by the orientation sign makes every Jordan index zero or one. -/
private theorem normalized_index {k : ℤ} (hk : k = 1 ∨ k = -1) {z : ℂ}
    (hz : z = 0 ∨ z = (k : ℂ)) : (k : ℂ) * z = 0 ∨ (k : ℂ) * z = 1 := by
  rcases hz with rfl | rfl
  · simp
  · rcases hk with rfl | rfl <;> norm_num

private theorem normalized_hole_index (d : PeriodData) (p : PiecewiseC1Path)
    (hp : p.IsClosed) (hs : SimpleIndexSpec.IsJordanLoop (WindingSpec.contourLoop p hp))
    (ht : p.trace ⊆ d.region) {k : ℤ} (hk : k = 1 ∨ k = -1)
    (hindex : ∀ a ∉ p.trace, p.index a = 0 ∨ p.index a = (k : ℂ)) :
    ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ (d.innerRadius = 0 → b = 0) ∧
      ∀ a ∈ ball d.center d.innerRadius, (k : ℂ) * p.index a = (b : ℂ) := by
  by_cases hr : d.innerRadius = 0
  · exact ⟨0, Or.inl rfl, fun _ => rfl, fun a ha => by simp [hr] at ha⟩
  have hr' := lt_of_le_of_ne d.inner_nonneg (Ne.symm hr)
  obtain ⟨j, _, hj⟩ := simpleAnnulusContourIndex p hp hs d.center hr' d.radii_lt ht
  have hc := mem_ball_self hr' (x := d.center)
  have hn := normalized_index hk (hindex d.center (fun h => (ht h).2 hc))
  rw [hj _ hc] at hn
  rcases hn with h | h
  · exact ⟨0, Or.inl rfl, fun _ => rfl, fun a ha => by simpa only [hj a ha, Int.cast_zero] using h⟩
  · exact ⟨1, Or.inr rfl, fun h0 => (hr h0).elim,
      fun a ha => by simpa only [hj a ha, Int.cast_one] using h⟩

private theorem abs_le_of_boundary_interval {x u v : ℝ} {k b : ℤ}
    (hk : k = 1 ∨ k = -1) (hb : b = 0 ∨ b = 1)
    (hlo : 0 ≤ (k : ℝ) * x + (b : ℝ) * v)
    (hhi : (k : ℝ) * x + (b : ℝ) * v ≤ u + v) :
    |x| ≤ |u| + |v| := by
  have he : |(k : ℝ) * x| = |x| := by
    rcases hk with rfl | rfl <;> simp
  rw [← he, abs_le]
  have hu := le_abs_self u
  have hv := le_abs_self v
  have huv := add_nonneg (abs_nonneg u) (abs_nonneg v)
  rcases hb with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, add_zero] at hlo hhi
    constructor <;> linarith
  · simp only [Int.cast_one, one_mul] at hlo hhi
    have hu0 := abs_nonneg u
    have hv0 := abs_nonneg v
    constructor <;> linarith

theorem jordanPeriodBound : jordanPeriodBound_type := by
  intro d p hp hs ht ha
  let q := circle d.center d.innerRadius
  let hq := DiskCauchyFormula.circlePath_closed d.center d.innerRadius
  have hr : ∀ a : ℂ, a ∈ ball d.center d.innerRadius → a ∉ p.trace :=
    fun _ ha hat => (ht hat).2 ha
  obtain ⟨k, hk, hindex⟩ := simpleContourIndex p hp hs
  have hi (a : ℂ) (h : a ∉ p.trace) : p.index a = 0 ∨ p.index a = (k : ℂ) :=
    hindex a (fun t he => h (by
      rw [← contourLoop_range_eq_trace p hp]
      exact ⟨t, he⟩))
  obtain ⟨b, hb, hb0, hhole⟩ := normalized_hole_index d p hp hs ht hk hi
  -- Cancel the normalized index in the open hole with the inner circle.
  -- Every pole outside the hole keeps its normalized index of zero or one.
  let Γ := twoPathCycle p q hp hq k (-b)
  have hbpos (h : -b ≠ 0) : 0 < d.innerRadius :=
    lt_of_le_of_ne d.inner_nonneg (fun he => h (by simp [hb0 he.symm]))
  have htΓ : Γ.trace ⊆ d.region := fun _ hz =>
    (twoPathCycle_trace hz).elim (fun h => ht h.2) (fun h => innerCircle_region d h.2)
  have haΓ : Disjoint Γ.trace (d.poles : Set ℂ) := Set.disjoint_left.mpr fun _ hx hz =>
    (twoPathCycle_trace hx).elim (fun h => Set.disjoint_left.mp ha h.2 hz)
      (fun h => innerCircle_avoids d (hbpos h.1).ne' hz h.2)
  have hzΓ : ∀ a ∉ d.region, Γ.index a = 0 := by
    intro a he
    rcases region_exterior d he with hout | hin
    · have houtside : a ∉ closedBall d.center d.outerRadius := fun h =>
        hout.not_ge (mem_closedBall.mp h)
      have hpoz : p.index a = 0 := IndexComputations.closed_path_index_zero_of_convex p
        (closedBall d.center d.outerRadius) a hp (convex_closedBall _ _)
        (ht.trans sdiff_subset) houtside
      have hdist := d.radii_lt.trans hout
      rw [twoPathCycle_index p q hp hq _ _ _
        (fun _ h => houtside (ht h).1)
        (fun _ => circle_trace_avoids_of_dist d.inner_nonneg hdist.ne'), hpoz]
      by_cases h : -b = 0
      · simp [h]
      · have hqz : q.index a = 0 := circle_index_exterior (hbpos h) hdist
        simp [hqz]
    · have hdist := mem_ball.mp hin
      rw [twoPathCycle_index p q hp hq _ _ _ (fun _ => hr a hin)
        (fun _ => circle_trace_avoids_of_dist d.inner_nonneg hdist.ne), hhole a hin]
      have hqidx : q.index a = 1 := circle_index_interior hdist
      simp [hqidx]
  have hiΓ : ∀ a ∈ d.poles, Γ.index a = 0 ∨ Γ.index a = 1 := by
    intro a hz
    have hpavoid : a ∉ p.trace := fun h => Set.disjoint_left.mp ha h hz
    rw [twoPathCycle_index p q hp hq _ _ _ (fun _ => hpavoid)
      (fun h => innerCircle_avoids d (hbpos h).ne' hz)]
    have hterm : ((-b : ℤ) : ℂ) * q.index a = 0 := by
      by_cases h : -b = 0
      · simp [h]
      · have hdist := (d.poles_interior a hz).2.resolve_left (hbpos h).ne'
        have hqz : q.index a = 0 := circle_index_exterior (hbpos h) hdist
        simp [hqz]
    rw [hterm, add_zero]
    exact normalized_index hk (hi a hpavoid)
  obtain ⟨hl, hu⟩ := cycle_period_bounds d Γ htΓ haΓ hzΓ hiΓ
  have him : (Γ.integral d.coefficient).im =
      (k : ℝ) * (p.integral d.coefficient).im + (b : ℝ) * d.innerPeriod := by
    change ((twoPathCycle p q hp hq k (-b)).integral d.coefficient).im = _
    rw [im_twoPathCycle]
    by_cases h : d.innerRadius = 0
    · simp [hb0 h, PeriodData.innerPeriod, h]
    · simp [PeriodData.innerPeriod, h, q]
  have hmass : residueMass d = d.outerPeriod + d.innerPeriod := boundaryResidueSum d
  rw [him] at hl
  rw [him, hmass] at hu
  exact abs_le_of_boundary_interval hk hb hl hu

end YeChenII
