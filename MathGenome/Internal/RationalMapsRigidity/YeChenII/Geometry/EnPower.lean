import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnPower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter MeasureTheory
open scoped ENNReal Topology
open DiskSpec (S)

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private abbrev frostmanSphericalMetric : MetricSpace S := sphericalSpace

attribute [local instance] frostmanSphericalMetric

private theorem dist_eq_sphericalDist (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem ball_eq_sphericalDisk (z : S) (r : ℝ) :
    Metric.ball z r = DiskSpec.sphericalDisk z r := by
  ext x
  change dist x z < r ↔ DiskSpec.sphericalDist z x < r
  rw [dist_comm x z, dist_eq_sphericalDist]

/-- The uniform product measure gives a length-n binary cylinder mass 2⁻ⁿ. -/
private def fairBit : Measure Bool := Measure.uniformOfFinset Finset.univ

private instance : IsProbabilityMeasure fairBit :=
  ⟨by simp [fairBit, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

private def fairBranch : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairBit

private instance : IsProbabilityMeasure fairBranch := by
  unfold fairBranch
  infer_instance

private def branchPrefix (n : ℕ) (ω : ℕ → Bool) : Fin n → Bool := fun i => ω i

private theorem measurable_prefix (n : ℕ) : Measurable (branchPrefix n) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

private theorem fairBranch_prefix {n : ℕ} (w : Fin n → Bool) :
    fairBranch {ω | branchPrefix n ω = w} = (2 : ℝ≥0∞)⁻¹ ^ n := by
  classical
  let A (i : ℕ) : Set Bool := if h : i < n then {w ⟨i, h⟩} else univ
  have heq : {ω | branchPrefix n ω = w} = Set.pi (↑(Finset.range n) : Set ℕ) A := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, funext_iff]
    constructor
    · intro hw i hi
      simpa [A, hi, branchPrefix] using hw ⟨i, hi⟩
    · intro hw i
      simpa [A, i.isLt, branchPrefix] using hw i i.isLt
  rw [heq, fairBranch, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ≥0∞)⁻¹)]
  · simp
  · intro i hi
    have hil := Finset.mem_range.mp hi
    simp [A, hil, fairBit, Measure.uniformOfFinset_apply_singleton]

private def treeCenter {E : Set S} (a : E) (pick : ℕ → E → E) :
    (n : ℕ) → (Fin n → Bool) → E
  | 0, _ => a
  | n + 1, w =>
    let p := treeCenter a pick n (Fin.init w)
    if w (Fin.last n) then pick n p else p

private theorem treeCenter_step {E : Set S} (a : E) (pick : ℕ → E → E)
    (rad : ℕ → ℝ) (hpos : ∀ n, 0 < rad n)
    (hmove : ∀ n (p : E), dist (p : S) (pick n p : S) ≤ rad n / 2)
    (n : ℕ) (w : Fin (n + 1) → Bool) :
    dist (treeCenter a pick n (Fin.init w) : S) (treeCenter a pick (n + 1) w : S) ≤
      rad n / 2 := by
  rw [treeCenter]
  split
  · exact hmove _ _
  · simpa using (div_nonneg (hpos n).le (by norm_num))

private theorem treeCenter_separated {E : Set S} (a : E) (pick : ℕ → E → E)
    (rad : ℕ → ℝ) (hpos : ∀ n, 0 < rad n)
    (hshrink : ∀ n, rad (n + 1) ≤ rad n / 2)
    (hmove : ∀ n (p : E), dist (p : S) (pick n p : S) ≤ rad n / 2)
    (hsplit : ∀ n (p : E), 4 * rad (n + 1) ≤ dist (p : S) (pick n p : S)) :
    ∀ n (v w : Fin n → Bool), v ≠ w →
      4 * rad n ≤ dist (treeCenter a pick n v : S) (treeCenter a pick n w : S) := by
  intro n
  induction n with
  | zero => intro v w h; exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
    intro v w hne
    by_cases hp : Fin.init v = Fin.init w
    · have hvw : v (Fin.last n) ≠ w (Fin.last n) := by
        intro he
        apply hne
        rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, hp, he]
      have hs := hsplit n (treeCenter a pick n (Fin.init w))
      rw [treeCenter, treeCenter, hp]
      cases hv : v (Fin.last n) <;> cases hw : w (Fin.last n)
      · exact (hvw (hv.trans hw.symm)).elim
      · simpa [hv, hw] using hs
      · simpa [hv, hw, dist_comm (pick n _ : S) _] using hs
      · exact (hvw (hv.trans hw.symm)).elim
    · have hs := ih _ _ hp
      have hv := treeCenter_step a pick rad hpos hmove n v
      have hw := treeCenter_step a pick rad hpos hmove n w
      have ht := dist_triangle4
        (treeCenter a pick n (Fin.init v) : S) (treeCenter a pick (n + 1) v : S)
        (treeCenter a pick (n + 1) w : S) (treeCenter a pick n (Fin.init w) : S)
      rw [dist_comm (treeCenter a pick (n + 1) w : S)] at ht
      linarith [hshrink n, hpos n]

private theorem branch_limit {E : Set S} (hE : IsCompact E) (a : E) (pick : ℕ → E → E)
    (rad : ℕ → ℝ) (hpos : ∀ n, 0 < rad n)
    (hshrink : ∀ n, rad (n + 1) ≤ rad n / 2)
    (hmove : ∀ n (p : E), dist (p : S) (pick n p : S) ≤ rad n / 2)
    (hzero : Tendsto rad atTop (𝓝 0)) (ω : ℕ → Bool) :
    ∃ x ∈ E, Tendsto (fun n => (treeCenter a pick n (branchPrefix n ω) : S)) atTop (𝓝 x) ∧
      ∀ n, dist (treeCenter a pick n (branchPrefix n ω) : S) x ≤ rad n := by
  let c (n : ℕ) : S := treeCenter a pick n (branchPrefix n ω)
  have hstep (n : ℕ) : dist (c n) (c (n + 1)) ≤ rad n / 2 :=
    treeCenter_step a pick rad hpos hmove n (branchPrefix (n + 1) ω)
  have htail (n m : ℕ) (hm : n ≤ m) : dist (c n) (c m) + rad m ≤ rad n := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have ht := dist_triangle (c n) (c m) (c (m + 1))
      linarith [hstep m, hshrink m]
  have hc : CauchySeq c := by
    refine cauchySeq_iff_le_tendsto_0.mpr ⟨rad, fun n => (hpos n).le, ?_, hzero⟩
    intro n m N hn hm
    rcases le_total n m with h | h
    · linarith [htail n m h, htail N n hn, dist_nonneg (x := c N) (y := c n), hpos m]
    · rw [dist_comm]
      linarith [htail m n h, htail N m hm, dist_nonneg (x := c N) (y := c m), hpos n]
  obtain ⟨x, hx, hlim⟩ :=
    cauchySeq_tendsto_of_isComplete hE.isComplete (fun n => (treeCenter a pick n (branchPrefix n ω)).2) hc
  refine ⟨x, hx, hlim, fun n => ?_⟩
  apply le_of_tendsto (tendsto_const_nhds.dist hlim)
  filter_upwards [eventually_ge_atTop n] with m hm
  linarith [htail n m hm, hpos m]

private theorem packed_prefix_mass {n : ℕ} (center : (Fin n → Bool) → S)
    (f : (ℕ → Bool) → S) (hf : Measurable f)
    (z : S) (t ρ : ℝ) (hρ : 0 < ρ) (ht : t ≤ ρ) (hsmall : 3 * ρ ≤ Real.pi / 2)
    (hne : ∀ v w, v ≠ w → 4 * ρ ≤ dist (center v) (center w))
    (hclose : ∀ ω, dist (center (branchPrefix n ω)) (f ω) ≤ ρ) :
    fairBranch.map f (Metric.ball z t) ≤
      ENNReal.ofReal ((Real.pi ^ 2 / 4 * 3 ^ 2) * (2 : ℝ)⁻¹ ^ n) := by
  classical
  let I := Finset.univ.filter fun w => center w ∈ Metric.ball z (2 * ρ)
  have hInj : Function.Injective center := by
    intro v w hvw
    by_contra h
    have hsep := hne v w h
    rw [hvw, dist_self] at hsep
    linarith
  have hcard : (I.card : ℝ) ≤ Real.pi ^ 2 / 4 * 3 ^ 2 := by
    have hpack := sphericalPacking z (2 * ρ) ρ (I.image center) hρ (by positivity)
      (by linarith) (by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        rw [← ball_eq_sphericalDisk]
        exact (Finset.mem_filter.mp hw).2) (by
        intro y hy x hx hyx
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
        rw [← dist_eq_sphericalDist]
        have h := hne v w (fun h => hyx (congrArg center h))
        linarith)
    rw [Finset.card_image_of_injective _ hInj] at hpack
    have hs : (2 * ρ + ρ) / ρ = 3 := by field_simp; ring
    simpa only [hs] using hpack
  rw [Measure.map_apply hf Metric.isOpen_ball.measurableSet]
  have hsub : f ⁻¹' Metric.ball z t ⊆ ⋃ w ∈ I, {ω | branchPrefix n ω = w} := by
    intro ω hω
    refine mem_iUnion.mpr ⟨branchPrefix n ω, mem_iUnion.mpr ⟨?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hd := Metric.mem_ball.mp hω
    exact Metric.mem_ball.mpr
      (by linarith [dist_triangle (center (branchPrefix n ω)) (f ω) z, hclose ω])
  calc
    _ ≤ ∑ w ∈ I, fairBranch {ω | branchPrefix n ω = w} :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = ENNReal.ofReal ((I.card : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
      simp only [fairBranch_prefix, Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity)]
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))

private theorem power_exponent {q : ℝ} (hq : 0 < q) (hqh : q < 1 / 2) :
    let α := Real.log 2 / Real.log q⁻¹
    0 < α ∧ α < 1 ∧ ∀ n : ℕ, (q ^ n) ^ α = (2 : ℝ)⁻¹ ^ n := by
  dsimp
  have htwo : 2 < q⁻¹ := (lt_inv_comm₀ (by norm_num) hq).2 (by simpa using hqh)
  have hlog := Real.log_lt_log (by norm_num) htwo
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log q⁻¹ := hlog2.trans hlog
  refine ⟨div_pos hlog2 hlogq, (div_lt_one hlogq).mpr hlog, fun n => ?_⟩
  have heq : q ^ (Real.log 2 / Real.log q⁻¹) = (2 : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hq]
    have he : Real.log q * (Real.log 2 / Real.log q⁻¹) = - Real.log 2 := by
      rw [Real.log_inv]
      have hn : Real.log q ≠ 0 := by rw [Real.log_inv] at hlogq; linarith
      field_simp
    rw [he, Real.exp_neg, Real.exp_log (by norm_num)]
  rw [← Real.rpow_natCast_mul hq.le, mul_comm, Real.rpow_mul hq.le, heq, Real.rpow_natCast]

/-- The binary construction of a probability measure with uniform power decay. -/
theorem uniformlyThick_complementFrostman : EnPowerSpec.uniformlyThick_complementFrostman_type := by
  classical
  intro 𝒰 hthick
  obtain ⟨l, h, hl, hh, hopen⟩ := hthick.2
  have hperf := (uniformlyThick_iff_uniformlyPerfect_complements
    (fun U hU => (hopen U hU).1) hthick.1).mp hthick
  obtain ⟨θ, η, hθ, hη, hperfect⟩ := hperf
  let θ' := min θ (1 / 2)
  have hθ' : 0 < θ' := lt_min hθ (by norm_num)
  have hθle : θ' ≤ θ := min_le_left _ _
  have hθhalf : θ' ≤ 1 / 2 := min_le_right _ _
  let q := θ' / 16
  have hq : 0 < q := by positivity
  have hqhalf : q < 1 / 2 := by dsimp [q]; linarith
  let α := Real.log 2 / Real.log q⁻¹
  have ⟨hα, hα1, hpower⟩ := power_exponent hq hqhalf
  let K : ℝ := Real.pi ^ 2 / 4 * 3 ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min η (Real.pi / 6), α, 2 * K + 1, lt_min hη (by positivity),
    hα, hα1, by linarith, ?_⟩
  intro U hU a ha r hr hsmall
  let E := Uᶜ
  have hEfam : E ∈ (fun U : Set S => Uᶜ) '' 𝒰 := ⟨U, hU, rfl⟩
  obtain ⟨hE, hchoice⟩ := hperfect E hEfam
  let rad (n : ℕ) := r * q ^ n
  have hpos (n : ℕ) : 0 < rad n := by dsimp [rad]; positivity
  have hrad (n : ℕ) : rad (n + 1) = rad n * q := by simp [rad, pow_succ, mul_assoc]
  have hle (n : ℕ) : rad n ≤ r := by
    dsimp [rad]
    exact mul_le_of_le_one_right hr.le (pow_le_one₀ hq.le (by linarith))
  have hshrink (n : ℕ) : rad (n + 1) ≤ rad n / 2 := by
    rw [hrad, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (hpos n).le
  have hpick (n : ℕ) (p : E) : ∃ b : E,
      4 * rad (n + 1) ≤ dist (p : S) (b : S) ∧ dist (p : S) (b : S) ≤ rad n / 2 := by
    obtain ⟨b, hb, h₁, h₂⟩ := hchoice p p.2 (rad n / 2) (by positivity)
      (by linarith [hle n, lt_of_lt_of_le hsmall (min_le_left η (Real.pi / 6))])
    refine ⟨⟨b, hb⟩, ?_, ?_⟩
    · rw [dist_eq_sphericalDist, hrad]
      have hθn := mul_le_mul_of_nonneg_right hθle (show 0 ≤ rad n / 2 by positivity)
      dsimp [q]
      nlinarith [mul_nonneg hθ'.le (hpos n).le]
    · exact (dist_eq_sphericalDist (p : S) b).trans_le h₂
  choose pick hsplit hmove using hpick
  have hzero : Tendsto rad atTop (𝓝 0) := by
    simpa [rad] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le (by linarith : q < 1)).const_mul r
  let aE : E := ⟨a, ha⟩
  choose f hfE hfLim hfClose using branch_limit hE aE pick rad hpos hshrink hmove hzero
  have hf : Measurable f := by
    apply measurable_of_tendsto_metrizable _ (tendsto_pi_nhds.mpr hfLim)
    intro n
    exact (Measurable.of_discrete (f := fun w : Fin n → Bool => (treeCenter aE pick n w : S))).comp
      (measurable_prefix n)
  let μ := fairBranch.map f
  have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hfBall (ω : ℕ → Bool) : f ω ∈ Metric.ball a r := by
    have hs := treeCenter_step aE pick rad hpos hmove 0 (branchPrefix 1 ω)
    have hlim := hfClose ω 1
    have ht := dist_triangle a (treeCenter aE pick 1 (branchPrefix 1 ω) : S) (f ω)
    have hs' : dist a (treeCenter aE pick 1 (branchPrefix 1 ω) : S) ≤ r / 2 := by
      simpa [treeCenter, rad] using hs
    have hr₁ : rad 1 < r / 2 := by
      simpa [rad, div_eq_mul_inv] using mul_lt_mul_of_pos_left (show q < (2 : ℝ)⁻¹ by simpa using hqhalf) hr
    rw [Metric.mem_ball, dist_comm]
    linarith
  refine ⟨μ, hμ, ?_, ?_⟩
  · have hs : MeasurableSet ((Uᶜ ∩ closure (DiskSpec.sphericalDisk a r))ᶜ) :=
      ((hopen U hU).1.isClosed_compl.measurableSet.inter isClosed_closure.measurableSet).compl
    rw [show μ = fairBranch.map f from rfl, Measure.map_apply hf hs]
    have hempty : f ⁻¹' (Uᶜ ∩ closure (DiskSpec.sphericalDisk a r))ᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω =>
        hω ⟨hfE ω, subset_closure (ball_eq_sphericalDisk a r ▸ hfBall ω)⟩
    simp [hempty]
  · intro z t ht
    by_cases htr : t ≤ r
    · have hex : ∃ j : ℕ, rad j < t := by
        obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos ht hr) (show q < 1 by linarith)
        exact ⟨j, by simpa [rad, mul_comm] using (lt_div_iff₀ hr).mp hj⟩
      have hne : Nat.find hex ≠ 0 := by
        intro he
        have hs := Nat.find_spec hex
        rw [he] at hs
        simp [rad, not_lt_of_ge htr] at hs
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have htlo : rad (n + 1) < t := by
        have hs := Nat.find_spec hex
        rwa [hn] at hs
      have hthi : t ≤ rad n := le_of_not_gt (Nat.find_min hex (by omega))
      have hpacked := packed_prefix_mass (fun w => (treeCenter aE pick n w : S))
        f hf z t (rad n) (hpos n) hthi
        (by linarith [hle n, lt_of_lt_of_le hsmall (min_le_right η (Real.pi / 6))])
        (treeCenter_separated aE pick rad hpos hshrink hmove hsplit n) (fun ω => hfClose ω n)
      rw [← ball_eq_sphericalDisk]
      refine hpacked.trans (ENNReal.ofReal_le_ofReal ?_)
      have hp : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (t / r) ^ α := by
        rw [← hpower (n + 1)]
        apply Real.rpow_le_rpow (by positivity) _ hα.le
        apply (le_div_iff₀ hr).mpr
        simpa [rad, mul_comm] using htlo.le
      have htα : 0 ≤ (t / r) ^ α := by positivity
      rw [pow_succ] at hp
      dsimp [K]
      dsimp [K] at hK
      nlinarith [mul_le_mul_of_nonneg_left hp hK]
    · have htr' : 1 ≤ t / r := (le_div_iff₀ hr).mpr (by simpa using (le_of_not_ge htr))
      have htp : 1 ≤ (t / r) ^ α := Real.one_le_rpow htr' hα.le
      calc
        _ ≤ μ univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [mul_nonneg hK (show 0 ≤ (t / r) ^ α by positivity)]

end YeChenII
