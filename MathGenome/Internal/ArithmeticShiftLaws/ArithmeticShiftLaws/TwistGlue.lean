import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TwistGlue
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.OldPrimes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws

noncomputable section

abbrev archimedeanTwist := TwistGlueSpec.archimedeanTwist

private theorem circle_dist (a b : Circle) : dist a b = ‖(a : ℂ) - (b : ℂ)‖ := by
  change dist (a : ℂ) (b : ℂ) = _
  exact dist_eq_norm _ _

private theorem circle_dist_mul_left (a b c : Circle) :
    dist (a * b) (a * c) = dist b c := by
  rw [circle_dist, circle_dist b c, Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

theorem primeTwistCover : TwistGlueSpec.primeTwistCover := by
  intro Q hQ ε hε
  obtain ⟨c, hc, L, hL, hvisit⟩ :=
    ComplexShiftLimits.PrimeFlow.uniformBoxFraction Q hQ
      (fun _ => Metric.ball (1 : Circle) ε) (fun _ => Metric.isOpen_ball)
      (fun _ => ⟨1, Metric.mem_ball_self hε⟩)
  refine ⟨L, hL.le, fun z => ?_⟩
  have hm := hvisit 0 L le_rfl (fun p => (z p)⁻¹)
  obtain ⟨t, ht, hb⟩ := nonempty_of_measure_ne_zero
    ((ENNReal.ofReal_pos.mpr (mul_pos hc hL)).trans_le hm).ne'
  refine ⟨t, ⟨ht.1.le, by simpa using ht.2.le⟩, fun p => ?_⟩
  have hd := Metric.mem_ball.mp (hb p)
  change dist ((z p)⁻¹ * archimedeanTwist t p.val) 1 < ε at hd
  rw [← circle_dist_mul_left (z p)] at hd
  simpa only [mul_inv_cancel_left, mul_one] using hd

private def oldPrimes (B : ℕ) : Finset ℕ := (Finset.Icc 1 B).filter Nat.Prime

private theorem chooseTwistedRow (l : ℕ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (rows : ℕ → Fin l → ShiftLimits.Phase) (k j : ℕ) (old : Fin l → ℕ → Circle) :
    ∃ (k' : ℕ) (t : Fin l → ℝ),
      k < k' ∧ N k < N k' ∧
      (∀ i, |t i| ≤ (N k' : ℝ) / ((j : ℝ) + 1)) ∧
      (∀ i p, p ∈ oldPrimes (N k) →
        dist (old i p) (rows k' i p * archimedeanTwist (t i) p) <
          1 / (((j : ℝ) + 1) * ((oldPrimes (N k)).card + 1))) := by
  let Q := oldPrimes (N k)
  let ε : ℝ := 1 / (((j : ℝ) + 1) * ((Q.card : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T, _, hT⟩ := primeTwistCover Q (fun p hp => (Finset.mem_filter.mp hp).2) ε hε
  have hNr : Tendsto (fun a => (N a : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  obtain ⟨k', hk', hkN, hsize⟩ := ((eventually_gt_atTop k).and
    ((tendsto_atTop.mp hN (N k + 1)).and
      (tendsto_atTop.mp hNr (((j : ℝ) + 1) * T)))).exists
  -- The cutoff has now been chosen independently of the targets.
  have htarg (i : Fin l) := hT (fun p => (rows k' i p.val)⁻¹ * old i p.val)
  choose t ht happrox using htarg
  refine ⟨k', t, hk', hkN, fun i => ?_, fun i p hp => ?_⟩
  · rw [abs_of_nonneg (ht i).1, le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (ht i).2 (by positivity)).trans hsize
  · have hd := happrox i ⟨p, hp⟩
    rw [← circle_dist_mul_left (rows k' i p)] at hd
    change dist (old i p) (rows k' i p * archimedeanTwist (t i) p) < ε
    simpa only [mul_inv_cancel_left, dist_comm] using hd

private structure GlueStage (l : ℕ) where
  index : ℕ
  values : Fin l → ℕ → Circle
  time : Fin l → ℝ

private theorem extendStage (l : ℕ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (rows : ℕ → Fin l → ShiftLimits.Phase) (j : ℕ) (s : GlueStage l) :
    ∃ s' : GlueStage l,
      s.index < s'.index ∧ N s.index < N s'.index ∧
      (∀ i, |s'.time i| ≤ (N s'.index : ℝ) / ((j : ℝ) + 1)) ∧
      (∀ i p, p ≤ N s.index → s'.values i p = s.values i p) ∧
      (∀ i p, N s.index < p → s'.values i p =
        rows s'.index i p * archimedeanTwist (s'.time i) p) ∧
      (∀ i p, p ∈ oldPrimes (N s.index) →
        dist (s'.values i p) (rows s'.index i p * archimedeanTwist (s'.time i) p) <
          1 / (((j : ℝ) + 1) * ((oldPrimes (N s.index)).card + 1))) := by
  obtain ⟨k', t, hk', hkN, ht, hdist⟩ := chooseTwistedRow l N hN rows s.index j s.values
  refine ⟨⟨k', fun i p => if p ≤ N s.index then s.values i p else
    rows k' i p * archimedeanTwist (t i) p, t⟩, hk', hkN, ht, ?_, ?_, ?_⟩
  · intro i p hp
    simp [hp]
  · intro i p hp
    simp [hp.not_ge]
  · intro i p hp
    have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    simpa [hp'] using hdist i p hp

theorem glueTwists : TwistGlueSpec.glueTwists := by
  intro l N raw hN hraw
  have hb (k : ℕ) (i : Fin l) := (completePhase_iff (raw k i)).mp (hraw k i)
  choose rows hrows using hb
  classical
  let s : ℕ → GlueStage l := fun j =>
    Nat.rec (⟨0, fun _ _ => 1, fun _ => 0⟩ : GlueStage l)
      (fun k prev => Classical.choose (extendStage l N hN.2 rows k prev)) j
  have hs (j : ℕ) := Classical.choose_spec (extendStage l N hN.2 rows j (s j))
  have hindex : StrictMono (fun j => (s j).index) :=
    strictMono_nat_of_lt_succ fun j => (hs j).1
  have hcut : StrictMono (fun j => N (s j).index) :=
    strictMono_nat_of_lt_succ fun j => (hs j).2.1
  have hcutTop := hN.2.comp hindex.tendsto_atTop
  have hex (p : ℕ) : ∃ j, p ≤ N (s j).index := (tendsto_atTop.mp hcutTop p).exists
  let assignment (i : Fin l) (p : ℕ) := (s (Classical.choose (hex p))).values i p
  -- Once a prime is inside a cutoff, all later stages retain its value.
  have stable (i : Fin l) (p a b : ℕ) (hab : a ≤ b) (hp : p ≤ N (s a).index) :
      (s b).values i p = (s a).values i p := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      exact ((hs b).2.2.2.1 i p (hp.trans (hcut.monotone hab))).trans ih
  have hassignment (i : Fin l) (p j : ℕ) (hp : p ≤ N (s j).index) :
      assignment i p = (s j).values i p := by
    rcases le_total (Classical.choose (hex p)) j with h | h
    · exact (stable i p _ _ h (Classical.choose_spec (hex p))).symm
    · exact stable i p _ _ h hp
  let g (i : Fin l) := ShiftLimits.Phase.ofPrimeValues (assignment i)
  let φ (j : ℕ) := (s (j + 1)).index
  let t (j : ℕ) := (s (j + 1)).time
  refine ⟨φ, fun i n => g i n, t, hindex.comp (strictMono_nat_of_lt_succ (f := fun j => j + 1) fun j => by omega),
    fun i => ⟨(g i).one_apply, fun _ _ hm hn => (g i).map_mul hm hn⟩,
    fun j i => (hs j).2.2.1 i, fun i => ?_⟩
  have hmean (j : ℕ) : CoreSpec.prefixAverage (N (φ j)) (fun n =>
      dist (g i n) (raw (φ j) i n * archimedeanTwist (t j i) n)) ≤ 1 / ((j : ℝ) + 1) := by
    let B := N (s j).index
    let K : ℕ+ := ⟨N (φ j), hN.1 _⟩
    let ideal : ShiftLimits.Phase := rows (φ j) i * ShiftLimits.Phase.twist (t j i)
    have hagree (p : ℕ) (hp : p.Prime) (hpB : B < p) (hpK : p ≤ (K : ℕ)) :
        g i p = ideal p := by
      rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp, hassignment i p (j + 1) hpK]
      exact (hs j).2.2.2.2.1 i p hpB
    -- Restoration cost telescopes the errors with the prefix mean valuation bound.
    have hcost := ComplexShiftLimits.OldPrimes.restorationCost B K (g i) ideal hagree 0
    have hcost' : CoreSpec.prefixAverage (N (φ j)) (fun n =>
        dist (g i n) (raw (φ j) i n * archimedeanTwist (t j i) n)) ≤
        ComplexShiftLimits.OldPrimesSpec.discrepancy B (g i) ideal := by
      simp only [Int.natAbs_zero, Nat.cast_zero, mul_zero, zero_div, add_zero] at hcost
      unfold CoreSpec.prefixAverage
      convert hcost using 2 <;> try rfl
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
      change dist (g i n) (raw (φ j) i n * archimedeanTwist (t j i) n) =
        ‖((g i).circleExtend (n : ℤ) : ℂ) - (ideal.circleExtend (n : ℤ) : ℂ)‖
      rw [hrows _ _ n hn', circle_dist]
      simp only [ShiftLimits.Phase.circleExtend, Int.toNat_natCast]
      rfl
    refine hcost'.trans ?_
    let Q := oldPrimes B
    let ε : ℝ := 1 / (((j : ℝ) + 1) * ((Q.card : ℝ) + 1))
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    change (∑ p ∈ Q, ‖(g i p : ℂ) - (ideal p : ℂ)‖ / ((p : ℝ) - 1)) ≤ _
    calc
      _ ≤ ∑ _p ∈ Q, ε := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime := (Finset.mem_filter.mp hp).2
        have hpold := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hpnew := hpold.trans (hcut.monotone (Nat.le_succ j))
        have hpdist : dist (g i p) (ideal p) < ε := by
          rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hprime,
            hassignment i p (j + 1) hpnew]
          exact (hs j).2.2.2.2.2 i p hp
        have hpden : (1 : ℝ) ≤ (p : ℝ) - 1 := by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
          linarith
        rw [circle_dist] at hpdist
        exact (div_le_self (norm_nonneg _) hpden).trans hpdist.le
      _ = (Q.card : ℝ) * ε := by simp
      _ ≤ ((Q.card : ℝ) + 1) * ε := by gcongr; linarith
      _ = 1 / ((j : ℝ) + 1) := by dsimp [ε]; field_simp
  refine squeeze_zero (fun j => ?_) hmean ?_
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (by positivity)
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem circle_dist_le_two (a b : Circle) : dist a b ≤ 2 := by
  rw [circle_dist]
  simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (a : ℂ) (b : ℂ)

private theorem circle_exp_dist_le (x y : ℝ) : dist (Circle.exp x) (Circle.exp y) ≤ |x - y| := by
  rw [← circle_dist_mul_left (Circle.exp (-y)), ← Circle.exp_add, ← Circle.exp_add,
    neg_add_cancel, Circle.exp_zero, circle_dist]
  simpa only [Circle.coe_exp, Circle.coe_one, Real.norm_eq_abs, sub_eq_add_neg, add_comm,
    mul_comm] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private theorem log_displacement {x d : ℝ} (hx : 0 < x) (hd : 2 * |d| < x) :
    |Real.log (x + d) - Real.log x| ≤ 2 * |d| / x := by
  have hy : 0 < x + d := by linarith [neg_abs_le d, abs_nonneg d]
  have hhalf : x ≤ 2 * (x + d) := by linarith [neg_abs_le d]
  apply abs_le.mpr
  constructor
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hlog
    have hfrac : x / (x + d) - 1 ≤ 2 * |d| / x := by
      rw [div_sub_one hy.ne', show x - (x + d) = -d by ring]
      apply (div_le_iff₀ hy).2
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hx).2
      calc
        -d * x ≤ |d| * x := mul_le_mul_of_nonneg_right (neg_le_abs d) hx.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hhalf (abs_nonneg d)]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hlog
    have hfrac : (x + d) / x - 1 ≤ 2 * |d| / x := by
      rw [div_sub_one hx.ne', add_sub_cancel_left]
      apply div_le_div_of_nonneg_right _ hx.le
      linarith [le_abs_self d, abs_nonneg d]
    exact hlog.trans hfrac

private theorem mean_twist_displacement (K : ℕ+) (t : ℝ) (h : ℤ) (v : Circle)
    (m : ℕ) (hm : 0 < m) (hK : (2 * h.natAbs + 1) * m ≤ (K : ℕ)) :
    CoreSpec.prefixAverage K (fun n =>
      dist (CoreSpec.signedExtension v (archimedeanTwist t) ((n : ℤ) + h))
        (CoreSpec.signedExtension v (archimedeanTwist t) n)) ≤
      2 / (m : ℝ) + (2 * (h.natAbs : ℝ) * m) * (|t| / (K : ℕ)) := by
  -- The first B samples carry the trivial bound. The logarithm estimate controls the rest.
  let B := (K : ℕ) / m
  let e : ℝ := (2 * (h.natAbs : ℝ) * m) * (|t| / (K : ℕ))
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hB : B ≤ (K : ℕ) := Nat.div_le_self _ _
  have hlarge (n : ℕ) (hn : B < n) :
      dist (CoreSpec.signedExtension v (archimedeanTwist t) ((n : ℤ) + h))
        (CoreSpec.signedExtension v (archimedeanTwist t) n) ≤ e := by
    have hnM : (K : ℕ) < n * m := (Nat.div_lt_iff_lt_mul hm).mp hn
    have hnpos : 0 < n := Nat.zero_le B |>.trans_lt hn
    have hnh : 2 * h.natAbs < n := by
      by_contra! hcontra
      have hf := Nat.mul_le_mul_right m (show n ≤ 2 * h.natAbs + 1 by omega)
      exact (not_lt_of_ge (hf.trans hK)) hnM
    have hshift : 0 < (n : ℤ) + h := by omega
    have hnatAbs : |(h : ℝ)| = (h.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hnh' : 2 * |(h : ℝ)| < (n : ℝ) := by rw [hnatAbs]; exact_mod_cast hnh
    rw [CoreSpec.signedExtension, ite_eq_left hshift, CoreSpec.signedExtension,
      ite_eq_left (show (0 : ℤ) < n by omega), Int.toNat_natCast]
    simp only [archimedeanTwist, TwistGlueSpec.archimedeanTwist]
    have hcast : (((n : ℤ) + h).toNat : ℝ) = (n : ℝ) + (h : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hshift.le
    rw [hcast]
    refine (circle_exp_dist_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left (log_displacement (by positivity) hnh') (abs_nonneg t)).trans ?_
    rw [hnatAbs]
    have hnMr : ((K : ℕ) : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnM.le
    have hratio : (1 : ℝ) / n ≤ m / (K : ℕ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa [mul_comm] using hnMr
    calc
      _ = (|t| * (2 * (h.natAbs : ℝ))) * (1 / n) := by ring
      _ ≤ (|t| * (2 * (h.natAbs : ℝ))) * (m / (K : ℕ)) := by gcongr
      _ = e := by dsimp [e]; ring
  have hbound : CoreSpec.prefixAverage K (fun n =>
      dist (CoreSpec.signedExtension v (archimedeanTwist t) ((n : ℤ) + h))
        (CoreSpec.signedExtension v (archimedeanTwist t) n)) ≤
      ((B : ℝ) * 2 + (K : ℕ) * e) / (K : ℕ) := by
    unfold CoreSpec.prefixAverage
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 (K : ℕ), ((if n ≤ B then (2 : ℝ) else 0) + e) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n ≤ B
        · simp only [ite_eq_left hn]
          exact (circle_dist_le_two _ _).trans (le_add_of_nonneg_right he)
        · simp only [ite_eq_right hn, zero_add]
          exact hlarge n (lt_of_not_ge hn)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        have hfilter : (Finset.Icc 1 (K : ℕ)).filter (· ≤ B) = Finset.Icc 1 B := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        rw [hfilter]
        simp
  refine hbound.trans ?_
  change _ ≤ 2 / (m : ℝ) + e
  rw [add_div, mul_div_cancel_left₀ _ (show ((K : ℕ) : ℝ) ≠ 0 by positivity)]
  apply add_le_add_left
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hb : (B : ℝ) * m ≤ (K : ℕ) := by exact_mod_cast Nat.div_mul_le_self (K : ℕ) m
  nlinarith

theorem constantTwistLimits : TwistGlueSpec.constantTwistLimits := by
  intro l N t d μ ht hlim
  obtain ⟨φ, hφ, hN, hweak⟩ := hlim
  change Tendsto (fun j => (N (φ j) : ℕ)) atTop atTop at hN
  let law (j : ℕ) := ShiftLawSpec.jointEmpiricalLaw d
    (fun i => archimedeanTwist (t (φ j) i)) (N (φ j))
  change Tendsto law atTop (𝓝 μ) at hweak
  have hcoord (h : ℤ) (i : Fin l) :
      ∀ᵐ x ∂(μ : Measure (ShiftLawSpec.Path (Fin l → Circle))), x h i = x 0 i := by
    let F : C(ShiftLawSpec.Path (Fin l → Circle), ℝ) :=
      ⟨fun x => dist (x h i) (x 0 i),
        ((continuous_apply i).comp (continuous_apply h)).dist
          ((continuous_apply i).comp (continuous_apply 0))⟩
    have hFnonneg : ∀ x, 0 ≤ F x := by
      intro x
      change 0 ≤ dist (x h i) (x 0 i)
      exact dist_nonneg
    have hFint : Integrable F (μ : Measure _) := F.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hconv := (ProbabilityMeasure.continuous_integral_continuousMap F).tendsto μ |>.comp hweak
    have havg (j : ℕ) :
        (∫ x, F x ∂(law j : Measure _)) =
          CoreSpec.prefixAverage (N (φ j)) (fun n =>
            dist (CoreSpec.signedExtension (d i) (archimedeanTwist (t (φ j) i)) ((n : ℤ) + h))
              (CoreSpec.signedExtension (d i) (archimedeanTwist (t (φ j) i)) n)) := by
      let f : ℕ → ShiftLawSpec.Path (Fin l → Circle) :=
        ShiftLimits.ProcessSpec.shiftedRow
          (CoreSpec.signedExtension d (fun n k => archimedeanTwist (t (φ j) k) n))
      have hf : Measurable f := measurable_of_countable f
      change (∫ x, F x ∂(((ShiftLimits.ProcessSpec.uniformPrefix (N (φ j))).map f) : Measure _)) = _
      rw [ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable
        F.continuous.aestronglyMeasurable]
      change _ = prefixAverage (N (φ j)) _
      rw [prefixAverage_eq_integral _ (N (φ j)).pos]
      congr 1
      funext n
      simp only [F, f, ContinuousMap.coe_mk, ShiftLimits.ProcessSpec.shiftedRow, add_zero]
      unfold CoreSpec.signedExtension
      split <;> split <;> rfl
    have hle (m : ℕ) (hm : 0 < m) : (∫ x, F x ∂(μ : Measure _)) ≤ 2 / (m : ℝ) := by
      have hratio := (ht i).comp hφ.tendsto_atTop
      have hb : Tendsto (fun j => 2 / (m : ℝ) +
          (2 * (h.natAbs : ℝ) * m) * (|t (φ j) i| / (N (φ j) : ℕ))) atTop
          (𝓝 (2 / (m : ℝ))) := by
        simpa only [mul_zero, add_zero, Function.comp_apply] using
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hratio))
      apply le_of_tendsto_of_tendsto hconv hb
      filter_upwards [tendsto_atTop.mp hN ((2 * h.natAbs + 1) * m)] with j hj
      change (∫ x, F x ∂(law j : Measure _)) ≤ _
      rw [havg]
      exact mean_twist_displacement (N (φ j)) _ h (d i) m hm hj
    have hz : (∫ x, F x ∂(μ : Measure _)) = 0 := by
      apply le_antisymm _ (integral_nonneg hFnonneg)
      by_contra! hp
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / (∫ x, F x ∂(μ : Measure _)))
      have hmpos : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 2 / _).trans hm
      have hlt := (div_lt_iff₀ hp).mp hm
      have hge := (le_div_iff₀ hmpos).mp (hle m (by exact_mod_cast hmpos))
      linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg hFnonneg hFint).mp hz] with x hx
    exact dist_eq_zero.mp (show dist (x h i) (x 0 i) = 0 from hx)
  filter_upwards [ae_all_iff.mpr (fun h : ℤ => ae_all_iff.mpr (hcoord h))] with x hx h
  exact funext (hx h)

end
end ArithmeticShiftLaws
