import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RealCube
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubePhase
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Hdiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open scoped BigOperators
open Set

namespace LocalUniformity.RealCube

noncomputable section

open CubeDataSpec (CubeTuple cubes)
open CubePhaseSpec (phase oscillation realFactor)

abbrev amplitude : RealCubeSpec.amplitudeType := RealCubeSpec.amplitude
abbrev progressionAverage : RealCubeSpec.progressionAverageType := RealCubeSpec.progressionAverage

private def alternating {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * f (x + ∑ i ∈ t, h i)

private theorem alternating_insert {ι : Type*} [DecidableEq ι] {i : ι}
    {s : Finset ι} (hi : i ∉ s) (h : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    alternating (insert i s) h f x =
      alternating s h f x - alternating s h f (x + h i) := by
  rw [alternating, Finset.sum_powerset_insert hi, alternating, alternating,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hit : i ∉ t := fun hh => hi (Finset.mem_powerset.mp ht hh)
  rw [Finset.card_insert_of_notMem hit, Finset.sum_insert hit, pow_succ]
  rw [← add_assoc x]
  ring

private theorem phase_eq_alternating {j : ℕ} (τ : ℝ) (c : CubeTuple j) (x : ℝ) :
    phase τ c x =
      τ * alternating Finset.univ (fun i => (c.2 i : ℝ)) Real.log (x + (c.1 : ℝ)) := by
  classical
  unfold CubePhaseSpec.phase alternating
  have hu : (Finset.univ : Finset (Finset (Fin j))) = Finset.univ.powerset := by
    ext t
    simp
  rw [← hu]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [CubeSpec.position, Int.cast_add, Int.cast_sum, add_assoc]

theorem zero_phase : RealCubeSpec.zeroPhaseStatement := by
  classical
  intro j X τ c hX hU x
  have hzero : |τ| * (∏ i : Fin j, |(c.2 i : ℝ)|) = 0 :=
    (div_eq_zero_iff.mp hU).resolve_right (pow_ne_zero _ hX.ne')
  rcases mul_eq_zero.mp hzero with ht | hp
  · rw [phase_eq_alternating, abs_eq_zero.mp ht, zero_mul]
  · obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp hp
    have hins : insert i ((Finset.univ : Finset (Fin j)).erase i) = Finset.univ :=
      Finset.insert_erase hi
    rw [phase_eq_alternating, ← hins, alternating_insert (Finset.notMem_erase _ _),
      abs_eq_zero.mp hz, add_zero, sub_self, mul_zero]

/-- An alternating difference equals the product of its signed negative shifts
times a higher derivative at some point in the interval spanned by its vertices. -/
private theorem alternating_mean_value {ι : Type*} [DecidableEq ι]
    (F : ℕ → ℝ → ℝ) {a b : ℝ}
    (hF : ∀ n x, x ∈ Icc a b → HasDerivAt (F n) (F (n + 1) x) x)
    (s : Finset ι) (h : ι → ℝ) (m : ℕ) (x : ℝ)
    (hx : ∀ t ⊆ s, x + ∑ i ∈ t, h i ∈ Icc a b) :
    ∃ y ∈ Icc a b, alternating s h (F m) x =
      (∏ i ∈ s, -h i) * F (m + s.card) y := by
  induction s using Finset.induction_on generalizing m x with
  | empty =>
      refine ⟨x, ?_, by simp [alternating]⟩
      simpa using hx ∅ (Finset.empty_subset _)
  | @insert i s hi ih =>
      rw [alternating_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      by_cases hz : h i = 0
      · have hmem : x ∈ Icc a b := by simpa using hx ∅ (Finset.empty_subset _)
        exact ⟨x, hmem, by simp [hz]⟩
      have hv : ∀ t ⊆ s, x + ∑ k ∈ t, h k ∈ Icc a b ∧
          x + h i + ∑ k ∈ t, h k ∈ Icc a b := by
        intro t ht
        refine ⟨hx t (ht.trans (Finset.subset_insert _ _)), ?_⟩
        have hit : i ∉ t := fun hm => hi (ht hm)
        simpa only [Finset.sum_insert hit, add_assoc] using
          hx (insert i t) (Finset.insert_subset_insert i ht)
      let G : ℝ → ℝ := alternating s h (F m)
      have hverts : ∀ z ∈ Icc (min x (x + h i)) (max x (x + h i)), ∀ t ⊆ s,
          z + ∑ k ∈ t, h k ∈ Icc a b := by
        intro z hz t ht
        obtain ⟨hl, hr⟩ := hv t ht
        constructor
        · have hb : a - (∑ k ∈ t, h k) ≤ min x (x + h i) :=
            le_min (by linarith [hl.1]) (by linarith [hr.1])
          linarith [hb.trans hz.1]
        · have hb : max x (x + h i) ≤ b - (∑ k ∈ t, h k) :=
            max_le (by linarith [hl.2]) (by linarith [hr.2])
          linarith [hz.2.trans hb]
      have hG : ∀ z ∈ Icc (min x (x + h i)) (max x (x + h i)),
          HasDerivAt G (alternating s h (F (m + 1)) z) z := by
        intro z hz
        unfold G alternating
        apply HasDerivAt.fun_sum
        intro t ht
        exact ((hF m _ (hverts z hz t (Finset.mem_powerset.mp ht))).comp z
          ((hasDerivAt_id z).add_const _)).const_mul _ |>.congr_deriv (by rw [mul_one])
      have hcont : ContinuousOn G (Icc (min x (x + h i)) (max x (x + h i))) :=
        fun z hz => (hG z hz).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ G (Ioo (min x (x + h i)) (max x (x + h i))) :=
        fun z hz => (hG z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt
      have hne : x ≠ x + h i := by intro hh; apply hz; linarith
      have hlt : min x (x + h i) < max x (x + h i) := by
        rcases lt_or_gt_of_ne hne with hh | hh
        · rwa [min_eq_left hh.le, max_eq_right hh.le]
        · rwa [min_eq_right hh.le, max_eq_left hh.le]
      obtain ⟨z, hz', heq⟩ := exists_deriv_eq_slope G hlt hcont hdiff
      have hzmem := Ioo_subset_Icc_self hz'
      rw [(hG z hzmem).deriv] at heq
      have hstep : G x - G (x + h i) = -h i * alternating s h (F (m + 1)) z := by
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at heq
        rcases lt_or_gt_of_ne hne with hh | hh
        · rw [min_eq_left hh.le, max_eq_right hh.le] at heq
          linear_combination heq
        · rw [min_eq_right hh.le, max_eq_left hh.le] at heq
          linear_combination -heq
      obtain ⟨y, hy, hy'⟩ := ih (m + 1) z (hverts z hzmem)
      refine ⟨y, hy, ?_⟩
      change G x - G (x + h i) = _
      rw [hstep, hy', mul_assoc]
      rw [Nat.add_right_comm m 1 s.card, Nat.add_assoc]


private def logDerivative : ℕ → ℝ → ℝ
  | 0 => Real.log
  | n + 1 => fun x => (-1 : ℝ) ^ n * n.factorial * x ^ (-(n : ℤ) - 1)

private theorem logDerivative_hasDerivAt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logDerivative n) (logDerivative (n + 1) x) x := by
  cases n with
  | zero =>
      simpa [logDerivative, zpow_neg_one] using Real.hasDerivAt_log hx.ne'
  | succ n =>
      refine ((hasDerivAt_zpow (-(n : ℤ) - 1) x (.inl hx.ne')).const_mul
        ((-1 : ℝ) ^ n * n.factorial)).congr_deriv ?_
      simp only [logDerivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, pow_succ (-1 : ℝ)]
      rw [show -(n : ℤ) - 1 - 1 = -((n : ℤ) + 1) - 1 by ring]
      ring

private theorem logDerivative_succ (n : ℕ) (x : ℝ) :
    logDerivative (n + 1) x = (-1 : ℝ) ^ n * n.factorial / x ^ (n + 1) := by
  have he : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [logDerivative]
  rw [he, zpow_neg, zpow_natCast, div_eq_mul_inv]

private def phaseDerivative {j : ℕ} (τ : ℝ) (c : CubeTuple j) (m : ℕ) (x : ℝ) : ℝ :=
  τ * alternating Finset.univ (fun i => (c.2 i : ℝ)) (logDerivative m) (x + (c.1 : ℝ))

private theorem phaseDerivative_zero {j : ℕ} (τ : ℝ) (c : CubeTuple j) :
    phaseDerivative τ c 0 = phase τ c :=
  funext fun x => (phase_eq_alternating τ c x).symm

private theorem phaseDerivative_hasDerivAt {j N : ℕ} {c : CubeTuple j}
    (hc : c ∈ cubes j N) (τ : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phaseDerivative τ c m) (phaseDerivative τ c (m + 1) x) x := by
  unfold phaseDerivative alternating
  refine HasDerivAt.const_mul τ (HasDerivAt.fun_sum fun t _ => ?_)
  have hpos : 0 < x + (c.1 : ℝ) + ∑ i ∈ t, (c.2 i : ℝ) := by
    have ht : (0 : ℝ) ≤ (CubeSpec.position c.1 c.2 t : ℤ) := by
      exact_mod_cast (zero_le_one.trans ((CubeData.mem_cubes.mp hc) t).1)
    rw [CubeSpec.position, Int.cast_add, Int.cast_sum] at ht
    linarith
  exact ((logDerivative_hasDerivAt m hpos).comp x
    (((hasDerivAt_id x).add_const _).add_const _)).const_mul _ |>.congr_deriv (by rw [mul_one])

private theorem phaseDerivative_eq_iteratedDeriv {j N : ℕ} {c : CubeTuple j}
    (hc : c ∈ cubes j N) (τ : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (phase τ c) x = phaseDerivative τ c m x := by
  induction m generalizing x with
  | zero => simpa [phaseDerivative, logDerivative] using phase_eq_alternating τ c x
  | succ m ih =>
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv m (phase τ c) =ᶠ[nhds x] phaseDerivative τ c m := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih hy
      rw [he.deriv_eq]
      exact (phaseDerivative_hasDerivAt hc τ m hx).deriv

private theorem phaseDerivative_mean_value {j N : ℕ} {c : CubeTuple j}
    (hc : c ∈ cubes j N) {X x : ℝ} (hX : 1 ≤ X) (hN : (N : ℝ) ≤ X + 1)
    (hx : x ∈ Icc X (2 * X)) (τ : ℝ) (m : ℕ) :
    ∃ y ∈ Icc X (4 * X), phaseDerivative τ c m x =
      (τ * ∏ i : Fin j, -(c.2 i : ℝ)) * logDerivative (m + j) y := by
  classical
  have hverts : ∀ t : Finset (Fin j), t ⊆ Finset.univ →
      (x + (c.1 : ℝ)) + (∑ i ∈ t, (c.2 i : ℝ)) ∈ Icc X (4 * X) := by
    intro t _
    obtain ⟨ht₁, ht₂⟩ := (CubeData.mem_cubes.mp hc) t
    have ht₁' : (1 : ℝ) ≤ (CubeSpec.position c.1 c.2 t : ℤ) := by exact_mod_cast ht₁
    have ht₂' : (CubeSpec.position c.1 c.2 t : ℤ) ≤ (N : ℝ) := by exact_mod_cast ht₂
    rw [CubeSpec.position, Int.cast_add, Int.cast_sum] at ht₁' ht₂'
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨y, hy, he⟩ := alternating_mean_value logDerivative
    (a := X) (b := 4 * X)
    (fun n y hy => logDerivative_hasDerivAt n (by linarith [hy.1]))
    (Finset.univ : Finset (Fin j)) (fun i => (c.2 i : ℝ)) m (x + (c.1 : ℝ)) hverts
  refine ⟨y, hy, ?_⟩
  rw [phaseDerivative, he, Finset.card_univ, Fintype.card_fin, mul_assoc]


theorem derivative_bounds : RealCubeSpec.derivativeBoundsStatement := by
  classical
  intro j m hj hm
  let n := m + j - 1
  have hn : n + 1 = m + j := by dsimp [n]; omega
  let F : ℝ := n.factorial
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.factorial_pos n
  refine ⟨F / 4 ^ (m + j), F, by positivity, hF, ?_⟩
  intro X τ N c hX hN hc hU
  let B : ℝ := (τ * ∏ i : Fin j, -(c.2 i : ℝ)) * (-1) ^ n
  have hB : |B| = |τ| * ∏ i : Fin j, |(c.2 i : ℝ)| := by
    simp [B, abs_mul, Finset.abs_prod]
  let s : ℝ := if 0 ≤ B then 1 else -1
  have hsB : s * B = |B| := by
    by_cases hb : 0 ≤ B
    · simp [s, hb, abs_of_nonneg hb]
    · simp [s, hb, abs_of_neg (lt_of_not_ge hb)]
  refine ⟨s, by dsimp [s]; split <;> simp, ?_⟩
  intro x hx
  have hXp : 0 < X := by linarith
  obtain ⟨y, hy, he⟩ := phaseDerivative_mean_value hc hX hN hx τ m
  have hsign :
      s * iteratedDeriv m (phase τ c) x = |B| * F / y ^ (m + j) := by
    rw [phaseDerivative_eq_iteratedDeriv hc τ m (hXp.trans_le hx.1), he,
      ← hn, logDerivative_succ, ← hsB]
    dsimp [F, B]
    ring
  have hscale : amplitude X τ c / X ^ m = |B| / X ^ (m + j) := by
    change (|τ| * (∏ i : Fin j, |(c.2 i : ℝ)|) / X ^ j) / X ^ m = _
    rw [hB, div_div, ← pow_add, Nat.add_comm j m]
  have hypos : 0 < y := hXp.trans_le hy.1
  have hlo : X ^ (m + j) ≤ y ^ (m + j) := pow_le_pow_left₀ hXp.le hy.1 _
  have hhi : y ^ (m + j) ≤ (4 * X) ^ (m + j) := pow_le_pow_left₀ hypos.le hy.2 _
  have hbF : 0 ≤ |B| * F := mul_nonneg (abs_nonneg _) hF.le
  rw [hsign, hscale]
  constructor
  · calc
      _ = |B| * F / (4 * X) ^ (m + j) := by
        rw [mul_pow]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left hbF (by positivity) hhi
  · calc
      _ ≤ |B| * F / X ^ (m + j) :=
        div_le_div_of_nonneg_left hbF (by positivity) hlo
      _ = _ := by ring


private theorem exp_phase_hasDerivAt {q : ℝ → ℝ} {p x : ℝ}
    (hq : HasDerivAt q p x) :
    HasDerivAt (fun t => Complex.exp (Complex.I * (q t : ℂ)))
      (Complex.exp (Complex.I * (q x : ℂ)) * (Complex.I * (p : ℂ))) x :=
  (hq.ofReal_comp.const_mul Complex.I).cexp

private theorem norm_exp_phase_integral_le {q p p' : ℝ → ℝ} {a b P Q : ℝ}
    (hab : a ≤ b) (hP : 0 < P)
    (hq : ∀ x ∈ Icc a b, HasDerivAt q (p x) x)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ContinuousOn p' (Icc a b))
    (hmin : ∀ x ∈ Icc a b, P ≤ |p x|)
    (hmax : ∀ x ∈ Icc a b, |p' x| ≤ Q) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (q x : ℂ))‖ ≤
      2 / P + Q / P ^ 2 * (b - a) := by
  let u (x : ℝ) : ℂ := (↑(p x) : ℂ)⁻¹
  let u' (x : ℝ) : ℂ := -(↑(p' x) : ℂ) / (↑(p x) : ℂ) ^ 2
  let v (x : ℝ) : ℂ := Complex.exp (Complex.I * (q x : ℂ))
  let v' (x : ℝ) : ℂ := v x * (Complex.I * (p x : ℂ))
  have hne (x : ℝ) (hx : x ∈ Icc a b) : (p x : ℂ) ≠ 0 := by
    exact_mod_cast abs_pos.mp (hP.trans_le (hmin x hx))
  have hu (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt u (u' x) x :=
    (hp x hx).ofReal_comp.inv (hne x hx)
  have hv (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt v (v' x) x :=
    exp_phase_hasDerivAt (hq x hx)
  have hcu : ContinuousOn u (Icc a b) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Icc a b) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hcp : ContinuousOn (fun x => (p x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn (fun x hx =>
      (hp x hx).continuousAt.continuousWithinAt)
  have hcu' : ContinuousOn u' (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hp').neg.div (hcp.pow 2)
      (fun x hx => pow_ne_zero _ (hne x hx))
  have hcv' : ContinuousOn v' (Icc a b) :=
    hcv.mul (continuousOn_const.mul hcp)
  have huvi : ∀ x ∈ Icc a b, u x * v' x = Complex.I * v x := by
    intro x hx
    dsimp [u, v']
    field_simp [hne x hx]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (v := v)
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    (by simpa [min_eq_left hab, max_eq_right hab] using
      fun x (hx : x ∈ Ioo a b) => hu x (Ioo_subset_Icc_self hx))
    (by simpa [min_eq_left hab, max_eq_right hab] using
      fun x (hx : x ∈ Ioo a b) => hv x (Ioo_subset_Icc_self hx))
    (hcu'.intervalIntegrable_of_Icc hab) (hcv'.intervalIntegrable_of_Icc hab)
  have he : Complex.I * (∫ x in a..b, v x) =
      u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
    rw [← intervalIntegral.integral_const_mul, ← hibp]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun x hx => (huvi x hx).symm
  have hvnorm (x : ℝ) : ‖v x‖ = 1 := Complex.norm_exp_I_mul_ofReal (q x)
  have huv (x : ℝ) (hx : x ∈ Icc a b) : ‖u x * v x‖ ≤ P⁻¹ := by
    rw [norm_mul, hvnorm, mul_one]
    simp only [u, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ hP (hmin x hx)
  have hUInt : ‖∫ x in a..b, u' x * v x‖ ≤ Q / P ^ 2 * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hx' := Ioc_subset_Icc_self hx
    simp only [u', norm_mul, hvnorm, mul_one, norm_div, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div₀ ((abs_nonneg _).trans (hmax x hx')) (hmax x hx') (by positivity)
      (pow_le_pow_left₀ hP.le (hmin x hx') _)
  change ‖∫ x in a..b, v x‖ ≤ _
  calc
    _ = ‖Complex.I * (∫ x in a..b, v x)‖ := by simp
    _ ≤ (‖u b * v b‖ + ‖u a * v a‖) + ‖∫ x in a..b, u' x * v x‖ := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by
      rw [div_eq_mul_inv 2 P, two_mul]
      exact add_le_add (add_le_add (huv b ⟨hab, le_rfl⟩) (huv a ⟨le_rfl, hab⟩)) hUInt


private theorem absolute_derivative_bounds (j m : ℕ) (hj : 2 ≤ j) (hm : 1 ≤ m) :
    ∃ L C : ℝ, 0 < L ∧ 0 < C ∧
      ∀ (X τ : ℝ) (N : ℕ) (c : CubeTuple j),
        1 ≤ X → (N : ℝ) ≤ X + 1 → c ∈ cubes j N → 0 < amplitude X τ c →
        ∀ x ∈ Icc X (2 * X),
          L * (amplitude X τ c / X ^ m) ≤ |phaseDerivative τ c m x| ∧
          |phaseDerivative τ c m x| ≤ C * (amplitude X τ c / X ^ m) := by
  obtain ⟨L, C, hL, hC, hb⟩ := derivative_bounds j m hj hm
  refine ⟨L, C, hL, hC, ?_⟩
  intro X τ N c hX hN hc hU x hx
  obtain ⟨s, hs, hb⟩ := hb X τ N c hX hN hc hU
  have h := hb x hx
  have hX' : 0 < X := by linarith
  have hp : 0 < s * iteratedDeriv m (phase τ c) x :=
    (mul_pos hL (div_pos hU (pow_pos hX' _))).trans_le h.1
  have he : |iteratedDeriv m (phase τ c) x| = s * iteratedDeriv m (phase τ c) x := by
    rw [← abs_of_pos hp, abs_mul]
    rcases hs with rfl | rfl <;> simp
  rw [phaseDerivative_eq_iteratedDeriv hc τ m (hX'.trans_le hx.1)] at he
  rw [phaseDerivative_eq_iteratedDeriv hc τ m (hX'.trans_le hx.1)] at h
  exact he ▸ h

theorem realFactor_bound : RealCubeSpec.realFactorBoundStatement := by
  intro j hj
  obtain ⟨L, C₁, hL, _, hb₁⟩ := absolute_derivative_bounds j 1 hj (by omega)
  obtain ⟨L₂, C₂, _, hC₂, hb₂⟩ := absolute_derivative_bounds j 2 hj (by omega)
  let C : ℝ := 2 / L + C₂ / L ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro X τ N c hX hN hc hU
  have hXp : 0 < X := by linarith
  let U := amplitude X τ c
  let P := L * (U / X)
  let Q := C₂ * (U / X ^ 2)
  have hP : 0 < P := mul_pos hL (div_pos hU hXp)
  have hD (m : ℕ) (x : ℝ) (hx : x ∈ Icc X (2 * X)) :=
    phaseDerivative_hasDerivAt hc τ m (hXp.trans_le hx.1)
  have hb := norm_exp_phase_integral_le (q := phase τ c)
    (p := phaseDerivative τ c 1) (p' := phaseDerivative τ c 2)
    (a := X) (b := 2 * X) (P := P) (Q := Q) (by linarith) hP
    (fun x hx => by
      simpa only [phaseDerivative_zero] using hD 0 x hx)
    (hD 1) (fun x hx => (hD 2 x hx).continuousAt.continuousWithinAt)
    (fun x hx => by simpa [P, U] using (hb₁ X τ N c hX hN hc hU x hx).1)
    (fun x hx => (hb₂ X τ N c hX hN hc hU x hx).2)
  have hn : ‖realFactor X τ c‖ ≤ C * U⁻¹ := by
    unfold CubePhaseSpec.realFactor
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXp]
    calc
      _ ≤ X⁻¹ * (2 / P + Q / P ^ 2 * (2 * X - X)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hXp.le)
      _ = _ := by
        dsimp [P, Q, C]
        field_simp [hXp.ne', hL.ne', show U ≠ 0 from hU.ne']
        ring
  by_cases hsmall : 1 ≤ U⁻¹
  · rw [min_eq_left hsmall, mul_one]
    exact (CubePhase.norm_realFactor_le_one hXp hc τ).trans (le_max_left _ _)
  · rw [min_eq_right (le_of_not_ge hsmall)]
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hU.le))


private def progressionInterval (X : ℝ) (D : ℕ) (a : ℤ) : ShortInterval :=
  ⟨(X - a) / D, X / D⟩

private def progressionPoint (D : ℕ) (a : ℤ) (x : ℝ) : ℝ :=
  (D : ℝ) * x + a

private theorem progressionPoint_mem {X : ℝ} {D : ℕ} {a : ℤ} (hD : 0 < D) (k : ℤ) :
    k ∈ (progressionInterval X D a).integers ↔
      X < progressionPoint D a k ∧ progressionPoint D a k ≤ 2 * X := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [mem_integers]
  change ((X - a) / D < (k : ℝ) ∧ (k : ℝ) ≤ (X - a) / D + X / D) ↔ _
  unfold progressionPoint
  rw [← add_div, div_lt_iff₀ hd, le_div_iff₀ hd, mul_comm (k : ℝ)]
  constructor <;> rintro ⟨hp, hq⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem sum_progression {X : ℝ} {D : ℕ} (hD : 0 < D) (a : ℤ) (f : ℝ → ℂ) :
    (∑ n ∈ ((ShortInterval.integers ⟨X, X⟩).filter
      fun n => n ≡ a [ZMOD (D : ℤ)]), f (n : ℤ)) =
      ∑ k ∈ (progressionInterval X D a).integers, f (progressionPoint D a k) := by
  classical
  symm
  refine Finset.sum_bij (fun k _ => (D : ℤ) * k + a) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, mem_integers]
    have hh := (progressionPoint_mem hD k).mp hk
    exact ⟨by simpa [ShortInterval.points, progressionPoint, two_mul] using hh,
      Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩⟩
  · intro i _ k _ he
    have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
    exact mul_left_cancel₀ hD' (add_right_cancel he)
  · intro n hn
    obtain ⟨hn, hmod⟩ := Finset.mem_filter.mp hn
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hn' : (D : ℤ) * k + a = n := by linarith
    refine ⟨k, (progressionPoint_mem hD k).mpr ?_, hn'⟩
    have he : progressionPoint D a k = n := by
      unfold progressionPoint
      exact_mod_cast hn'
    rw [he]
    simpa [ShortInterval.points, two_mul] using (mem_integers (J := ⟨X, X⟩) (n := n)).mp hn
  · intro k _
    simp [progressionPoint]

private theorem integral_progression {X : ℝ} {D : ℕ} (hD : 0 < D) (a : ℤ) (f : ℝ → ℂ) :
    (∫ t in (progressionInterval X D a).v..
      (progressionInterval X D a).v + (progressionInterval X D a).length,
      f (progressionPoint D a t)) = (∫ x in X..2 * X, f x) / (D : ℂ) := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  change (∫ t in (X - a) / (D : ℝ)..(X - a) / (D : ℝ) + X / (D : ℝ),
    f ((D : ℝ) * t + (a : ℝ))) = _
  rw [intervalIntegral.integral_comp_mul_add f hd]
  have hleft : (D : ℝ) * ((X - a) / (D : ℝ)) + a = X := by field_simp; ring
  have hright : (D : ℝ) * ((X - a) / (D : ℝ) + X / (D : ℝ)) + a = 2 * X := by
    field_simp
    ring
  rw [hleft, hright]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm]

private theorem norm_integer_quadrature {f : ℝ → ℂ} {a b L : ℝ}
    (hab : 2 ≤ b - a) (hL : 0 ≤ L) (hf : ContinuousOn f (Icc a b))
    (hbounded : ∀ x ∈ Icc a b, ‖f x‖ ≤ 1)
    (hvariation : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤ L * |x - y|) :
    ‖(∑ k ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (k : ℤ)) - ∫ x in a..b, f x‖ ≤
      3 + (b - a) * L := by
  let m := ⌊a⌋ + 1
  let n := ⌊b⌋
  have ham : a ≤ (m : ℝ) := by dsimp [m]; exact_mod_cast (Int.lt_floor_add_one a).le
  have hma : (m : ℝ) - a ≤ 1 := by
    dsimp [m]
    push_cast
    linarith [Int.floor_le a]
  have hnb : (n : ℝ) ≤ b := Int.floor_le b
  have hbn : b - (n : ℝ) ≤ 1 := by unfold n; linarith [Int.lt_floor_add_one b]
  have hmn' : (m : ℝ) ≤ n := by linarith
  have hmn : m ≤ n := by exact_mod_cast hmn'
  have hsector {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v :=
    (hf.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have hwidth (k : ℤ) (hk : k ∈ Finset.Ico m n) :
      a ≤ (k : ℝ) ∧ (k : ℝ) + 1 ≤ b := by
    obtain ⟨hkm, hkn⟩ := Finset.mem_Ico.mp hk
    exact ⟨ham.trans (by exact_mod_cast hkm),
      (show (k : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast (show k + 1 ≤ n by omega)).trans hnb⟩
  have hsum : ∑ k ∈ Finset.Ico m n, (∫ x in (k : ℝ)..(k : ℝ) + 1, f x) =
      ∫ x in (m : ℝ)..(n : ℝ), f x := by
    let N := (n - m).toNat
    have hN : (N : ℤ) = n - m := Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
    rw [Int.Ico_eq_finset_map, Finset.sum_map]
    have he := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k => (m : ℝ) + k) (n := N) (f := f) (μ := MeasureTheory.volume) ?_
    · have hr : (m : ℝ) + (N : ℝ) = n := by exact_mod_cast (show m + (N : ℤ) = n by omega)
      simpa only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
        Int.cast_add, Int.cast_natCast, Nat.cast_succ, ← add_assoc, Nat.cast_zero, add_zero, hr] using he
    · intro k hk
      have hkn : m + (k : ℤ) + 1 ≤ n := by omega
      have hkm : (m : ℝ) ≤ (m : ℝ) + (k : ℝ) := by simp
      apply hsector (ham.trans hkm)
      · exact hnb.trans' (by exact_mod_cast (show m + ((k + 1 : ℕ) : ℤ) ≤ n by omega))
      · simp
  have herr (k : ℤ) (hk : k ∈ Finset.Ico m n) :
      ‖f (k : ℝ) - ∫ x in (k : ℝ)..(k : ℝ) + 1, f x‖ ≤ L := by
    obtain ⟨hak, hkb⟩ := hwidth k hk
    have hki := hsector hak hkb (by linarith)
    have hconst : (∫ _ : ℝ in (k : ℝ)..(k : ℝ) + 1, f (k : ℝ)) = f (k : ℝ) := by
      simp
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hki]
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (k : ℝ)) (b := (k : ℝ) + 1) (C := L) (f := fun x => f (k : ℝ) - f x) ?_
    · simpa using hbnd
    · intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      refine (hvariation k ⟨hak, by linarith⟩ x ⟨hak.trans hx.1.le, hx.2.trans hkb⟩).trans ?_
      exact mul_le_of_le_one_right hL (abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hmiddle : ‖(∑ k ∈ Finset.Ico m n, f (k : ℝ)) -
      ∫ x in (m : ℝ)..(n : ℝ), f x‖ ≤ (b - a) * L := by
    rw [← hsum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ ∈ Finset.Ico m n, L := norm_sum_le_of_le _ herr
      _ = ((n : ℝ) - m) * L := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico]
        exact congrArg (· * L) (by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmn))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL
  have hstart : ‖∫ x in a..(m : ℝ), f x‖ ≤ 1 := by
    calc
      _ ≤ 1 * |(m : ℝ) - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
          rw [uIoc_of_le ham] at hx
          exact hbounded x ⟨hx.1.le, hx.2.trans (hmn'.trans hnb)⟩
      _ ≤ _ := by simpa [abs_of_nonneg (sub_nonneg.mpr ham)] using hma
  have hend : ‖∫ x in (n : ℝ)..b, f x‖ ≤ 1 := by
    calc
      _ ≤ 1 * |b - (n : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
          rw [uIoc_of_le hnb] at hx
          exact hbounded x ⟨(ham.trans hmn').trans hx.1.le, hx.2⟩
      _ ≤ _ := by simpa [abs_of_nonneg (sub_nonneg.mpr hnb)] using hbn
  have hre : Finset.Ioc ⌊a⌋ ⌊b⌋ = insert n (Finset.Ico m n) := by
    rw [Finset.Ico_insert_right hmn]
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc, m, n]
    omega
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hsector le_rfl (hmn'.trans hnb) ham).trans (hsector ham hnb hmn'))
    (hsector (ham.trans hmn') le_rfl hnb)
  have hsplit' : ((∫ x in a..(m : ℝ), f x) +
      (∫ x in (m : ℝ)..(n : ℝ), f x)) + (∫ x in (n : ℝ)..b, f x) =
        ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hsector le_rfl (hmn'.trans hnb) ham)
      (hsector ham hnb hmn'), hsplit]
  rw [hre, Finset.sum_insert (by simp), ← hsplit']
  have he : f (n : ℝ) + (∑ k ∈ Finset.Ico m n, f (k : ℝ)) -
      ((∫ x in a..(m : ℝ), f x) + (∫ x in (m : ℝ)..(n : ℝ), f x) +
        (∫ x in (n : ℝ)..b, f x)) =
      ((∑ k ∈ Finset.Ico m n, f (k : ℝ)) - ∫ x in (m : ℝ)..(n : ℝ), f x) +
        f (n : ℝ) - (∫ x in a..(m : ℝ), f x) - ∫ x in (n : ℝ)..b, f x := by abel
  rw [he]
  have hmid := (norm_add_le _ _).trans
    (add_le_add hmiddle (hbounded n ⟨ham.trans hmn', hnb⟩))
  have hh := (norm_sub_le _ _).trans (add_le_add hmid hstart)
  exact (norm_sub_le _ _).trans (add_le_add hh hend) |>.trans (by linarith)


private theorem progressionPoint_Icc {X : ℝ} {D : ℕ} {a : ℤ} (hD : 0 < D) {x : ℝ}
    (hx : x ∈ Icc (progressionInterval X D a).v
      ((progressionInterval X D a).v + (progressionInterval X D a).length)) :
    progressionPoint D a x ∈ Icc X (2 * X) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨h₁, h₂⟩ := hx
  change (X - a) / D ≤ x at h₁
  change x ≤ (X - a) / D + X / D at h₂
  rw [div_le_iff₀ hd, mul_comm x] at h₁
  rw [← add_div, le_div_iff₀ hd, mul_comm x] at h₂
  exact ⟨by unfold progressionPoint; linarith, by unfold progressionPoint; linarith⟩

private theorem progression_bound_small (j : ℕ) (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X τ : ℝ) (N D : ℕ) (a : ℤ) (c : CubeTuple j),
      1 ≤ X → (N : ℝ) ≤ X + 1 → c ∈ cubes j N → 0 < D → 2 ≤ X / D →
      ‖progressionAverage X τ c D a - realFactor X τ c / (D : ℂ)‖ ≤
        (3 + C * amplitude X τ c) / X := by
  obtain ⟨L, C, _, hC, hb⟩ := absolute_derivative_bounds j 1 hj (by omega)
  refine ⟨C, hC, ?_⟩
  intro X τ N D a c hX hN hc hD hlen
  let J := progressionInterval X D a
  let f := fun t => oscillation τ c (progressionPoint D a t)
  let U := amplitude X τ c
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hXp : 0 < X := by linarith
  have hU : 0 ≤ U := by unfold U amplitude RealCubeSpec.amplitude; positivity
  have hLip : ∀ t ∈ Icc J.v (J.v + J.length), ∀ s ∈ Icc J.v (J.v + J.length),
      ‖f t - f s‖ ≤ (D * (C * (U / X))) * |t - s| := by
    by_cases hU0 : U = 0
    · have hz : ∀ t, f t = 1 := by
        intro t
        simp [f, CubePhaseSpec.oscillation, zero_phase hXp hU0 _]
      simp [hz, hU0]
    · have hU' := lt_of_le_of_ne hU (Ne.symm hU0)
      have hderiv (t : ℝ) (ht : t ∈ Icc J.v (J.v + J.length)) :
          HasDerivAt f
            (f t * (Complex.I * (phaseDerivative τ c 1 (progressionPoint D a t) : ℂ)) *
              (D : ℂ)) t := by
        have hq := phaseDerivative_hasDerivAt hc τ 0
          (hXp.trans_le (progressionPoint_Icc hD ht).1)
        rw [phaseDerivative_zero] at hq
        have hlin : HasDerivAt (progressionPoint D a) (D : ℝ) t := by
          unfold progressionPoint
          have h := (((hasDerivAt_id t).const_mul (D : ℝ)).add_const (a : ℝ))
          rw [mul_one] at h
          exact h
        have h := (exp_phase_hasDerivAt hq).scomp t hlin
        rw [Complex.real_smul, Complex.ofReal_natCast, mul_comm (D : ℂ)] at h
        exact h
      intro t ht s hs
      have h := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hderiv x hx).differentiableAt)
        (C := D * (C * (U / X)))
        (fun x hx => by
          rw [(hderiv x hx).deriv, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
          change ‖oscillation τ c (progressionPoint D a x)‖ * _ * _ ≤ _
          rw [show ‖oscillation τ c (progressionPoint D a x)‖ = 1 from
            Complex.norm_exp_I_mul_ofReal _, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (by simpa using
            (hb X τ N c hX hN hc hU' _ (progressionPoint_Icc hD hx)).2) hd.le)
        (convex_Icc _ _) hs ht
      simpa only [Real.norm_eq_abs] using h
  have hcont : ContinuousOn f (Icc J.v (J.v + J.length)) :=
    (CubePhase.continuousOn_oscillation hXp hc τ).comp
      (by unfold progressionPoint; fun_prop) (fun _ hx => progressionPoint_Icc hD hx)
  have hquad := norm_integer_quadrature (a := J.v) (b := J.v + J.length)
    (L := D * (C * (U / X))) (by rw [add_sub_cancel_left]; exact hlen) (by positivity)
    hcont (fun t _ => (Complex.norm_exp_I_mul_ofReal (phase τ c (progressionPoint D a t))).le) hLip
  have he : (J.v + J.length - J.v) * ((D : ℝ) * (C * (U / X))) = C * U := by
    rw [add_sub_cancel_left]
    change X / (D : ℝ) * ((D : ℝ) * (C * (U / X))) = _
    field_simp
  rw [he] at hquad
  change ‖((X : ℂ)⁻¹ * _) - ((X : ℂ)⁻¹ * _) / (D : ℂ)‖ ≤ _
  rw [sum_progression hD a, mul_div_assoc, ← integral_progression hD a, ← mul_sub,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXp]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr hXp.le)


private def realDifference (h : ℤ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  q (x + h) - q x

private def realDifferences (hs : List ℤ) (q : ℝ → ℝ) : ℝ → ℝ :=
  hs.foldl (fun g h => realDifference h g) q

private def intervalPhase (a b : ℝ) (q : ℝ → ℝ) (k : ℤ) : ℂ :=
  if (k : ℝ) ∈ Ioc a b then additivePhase (q k) else 0

private theorem addPhase_sub (x y : ℝ) :
    additivePhase (x - y) = additivePhase x * conjugate (additivePhase y) := by
  unfold additivePhase conjugate
  change _ = _ * (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem difference_intervalPhase {a b : ℝ} {h : ℤ} (hh : 0 ≤ h)
    (q : ℝ → ℝ) :
    HdiffSpec.difference h (intervalPhase a b q) =
      intervalPhase a (b - h) (realDifference h q) := by
  funext k
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have he : (↑(k + h) : ℝ) ∈ Ioc a b ∧ (k : ℝ) ∈ Ioc a b ↔ (k : ℝ) ∈ Ioc a (b - h) := by
    simp only [Int.cast_add, mem_Ioc]
    constructor
    · rintro ⟨⟨_, hb⟩, ha, _⟩
      exact ⟨ha, by linarith⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨by linarith, by linarith⟩, ha, by linarith⟩
  unfold HdiffSpec.difference intervalPhase
  by_cases h₁ : (↑(k + h) : ℝ) ∈ Ioc a b <;>
    by_cases h₂ : (k : ℝ) ∈ Ioc a b <;>
    simp [← he, *, conjugate, realDifference, addPhase_sub]

private theorem differences_intervalPhase (hs : List ℤ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (a b : ℝ) (q : ℝ → ℝ) :
    HdiffSpec.iteratedDifference hs (intervalPhase a b q) =
      intervalPhase a (b - (hs.sum : ℝ)) (realDifferences hs q) := by
  induction hs generalizing b q with
  | nil => simp [HdiffSpec.iteratedDifference, realDifferences]
  | cons h hs ih =>
      simp only [HdiffSpec.iteratedDifference, realDifferences, List.foldl_cons]
      rw [difference_intervalPhase (hhs h (List.mem_cons_self ..))]
      have he := ih (fun k hk => hhs k (List.mem_cons_of_mem _ hk)) (b - h) (realDifference h q)
      rw [show b - ((h :: hs).sum : ℝ) = b - (h : ℝ) - (hs.sum : ℝ) by
        push_cast [List.sum_cons]; ring]
      exact he

private theorem realDifferences_hasDerivAt {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ m x, x ∈ Icc a b → HasDerivAt (F m) (F (m + 1) x) x)
    (hs : List ℤ) (hhs : ∀ h ∈ hs, 0 ≤ h) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc a (b - (hs.sum : ℝ))) :
    HasDerivAt (realDifferences hs (F m)) (realDifferences hs (F (m + 1)) x) x := by
  induction hs generalizing F b with
  | nil => exact hF m x (by simpa using hx)
  | cons h hs ih =>
      have hh : (0 : ℝ) ≤ h := by exact_mod_cast hhs h (List.mem_cons_self ..)
      have hlt : ∀ y ∈ Icc a (b - (h : ℝ)), y ∈ Icc a b ∧ y + (h : ℝ) ∈ Icc a b := by
        intro y hy
        exact ⟨⟨hy.1, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hd : ∀ n y, y ∈ Icc a (b - (h : ℝ)) →
          HasDerivAt (realDifference h (F n)) (realDifference h (F (n + 1)) y) y := by
        intro n y hy
        obtain ⟨h₁, h₂⟩ := hlt y hy
        unfold realDifference
        have hh := ((hF n _ h₂).comp y
          ((hasDerivAt_id y).add_const (h : ℝ))).sub (hF n y h₁)
        rw [mul_one] at hh
        exact hh
      have hx' : x ∈ Icc a (b - (h : ℝ) - (hs.sum : ℝ)) := by
        simpa only [List.sum_cons, Int.cast_add, sub_sub] using hx
      exact ih hd (fun k hk => hhs k (List.mem_cons_of_mem _ hk)) hx'

private theorem realDifferences_mean_value {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ m x, x ∈ Icc a b → HasDerivAt (F m) (F (m + 1) x) x)
    (hs : List ℤ) (hhs : ∀ h ∈ hs, 0 < h) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc a (b - (hs.sum : ℝ))) :
    ∃ y ∈ Icc a b, realDifferences hs (F m) x =
      (hs.map (fun h : ℤ => (h : ℝ))).prod * F (m + hs.length) y := by
  induction hs generalizing F b with
  | nil => exact ⟨x, by simpa using hx, by simp [realDifferences]⟩
  | cons h hs ih =>
      have hh : (0 : ℝ) < h := by exact_mod_cast hhs h (List.mem_cons_self ..)
      have hseg : ∀ y ∈ Icc a (b - (h : ℝ)), ∀ z ∈ Icc y (y + (h : ℝ)), z ∈ Icc a b :=
        fun y hy z hz => ⟨hy.1.trans hz.1, by linarith [hy.2, hz.2]⟩
      have hd : ∀ n y, y ∈ Icc a (b - (h : ℝ)) →
          HasDerivAt (realDifference h (F n)) (realDifference h (F (n + 1)) y) y := by
        intro n y hy
        have hp : y ≤ y + (h : ℝ) := by linarith
        have h₁ := hseg y hy y ⟨le_rfl, hp⟩
        have h₂ := hseg y hy _ ⟨hp, le_rfl⟩
        unfold realDifference
        have hh := ((hF n _ h₂).comp y
          ((hasDerivAt_id y).add_const (h : ℝ))).sub (hF n y h₁)
        rw [mul_one] at hh
        exact hh
      have hx' : x ∈ Icc a (b - (h : ℝ) - (hs.sum : ℝ)) := by
        simpa only [List.sum_cons, Int.cast_add, sub_sub] using hx
      obtain ⟨z, hz, hval⟩ := ih hd (fun k hk => hhs k (List.mem_cons_of_mem _ hk)) hx'
      have hlt : z < z + (h : ℝ) := by linarith
      obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (F (m + hs.length)) hlt
        (fun v hv => (hF _ v (hseg z hz v hv)).continuousAt.continuousWithinAt)
        (fun v hv => (hF _ v (hseg z hz v (Ioo_subset_Icc_self hv))).differentiableAt.differentiableWithinAt)
      have hy' := hseg z hz y (Ioo_subset_Icc_self hy)
      rw [(hF _ _ hy').deriv, add_sub_cancel_left, eq_div_iff hh.ne'] at he
      refine ⟨y, hy', ?_⟩
      change realDifferences hs (realDifference h (F m)) x = _
      rw [hval, realDifference, ← he, List.map_cons, List.prod_cons, List.length_cons]
      rw [← Nat.add_assoc]
      ring


private theorem sum_intervalPhase (q : ℝ → ℝ) (a M : ℝ) (S : ℤ) (hS : 0 ≤ S) :
    (∑ k ∈ (ShortInterval.integers ⟨a, M⟩), intervalPhase a (a + M - S) q k) =
      ∑ k ∈ Finset.Icc (⌊a⌋ + 1) ⌊a + M - S⌋, additivePhase (q k) := by
  have hS' : (0 : ℝ) ≤ S := by exact_mod_cast hS
  have he (k : ℤ) :
      k ∈ Finset.Icc (⌊a⌋ + 1) ⌊a + M - S⌋ ↔ (k : ℝ) ∈ Ioc a (a + M - S) := by
    rw [Finset.mem_Icc, mem_Ioc, ← Int.floor_lt, ← Int.le_floor]
    omega
  rw [← Finset.sum_subset (s₁ := Finset.Icc (⌊a⌋ + 1) ⌊a + M - S⌋)
    (s₂ := ShortInterval.integers ⟨a, M⟩) (f := intervalPhase a (a + M - S) q)]
  · exact Finset.sum_congr rfl fun k hk => ite_eq_left ((he k).mp hk)
  · intro k hk
    have hb := (he k).mp hk
    exact (mem_integers ⟨a, M⟩ k).mpr ⟨hb.1, by linarith [hb.2]⟩
  · intro k _ hk
    exact ite_eq_right (fun hh => hk ((he k).mpr hh))

private theorem supported_second_derivative
    {F : ℕ → ℝ → ℝ} {a M : ℝ}
    (hF : ∀ m x, x ∈ Icc a (a + M) → HasDerivAt (F m) (F (m + 1) x) x)
    (hs : List ℤ) (hhs : ∀ h ∈ hs, 0 < h)
    {A C lam : ℝ} (hlam : 0 < lam)
    (hlength : 1 ≤ M - (hs.sum : ℝ))
    (hbound : ∀ (q d dd : ℝ → ℝ) (a b lam : ℝ) (m n : ℤ),
      a ≤ (m : ℝ) → (n : ℝ) ≤ b → 1 ≤ b - a → 0 < lam →
      ContinuousOn q (Icc a b) →
      (∀ x ∈ Ioo a b, HasDerivAt q (d x) x) →
      (∀ x ∈ Ioo a b, HasDerivAt d (dd x) x) →
      ((∀ x ∈ Ioo a b, lam ≤ dd x ∧ dd x ≤ A * lam) ∨
        (∀ x ∈ Ioo a b, lam ≤ -dd x ∧ -dd x ≤ A * lam)) →
      ‖∑ k ∈ Finset.Icc m n, additivePhase (q k)‖ ≤
        C * ((b - a) * Real.sqrt lam + (Real.sqrt lam)⁻¹))
    {s : ℝ} (hsign : s = 1 ∨ s = -1)
    (hdd : ∀ x ∈ Icc a (a + M),
      lam ≤ ((hs.map fun h : ℤ => (h : ℝ)).prod) * (s * F (2 + hs.length) x) ∧
      ((hs.map fun h : ℤ => (h : ℝ)).prod) * (s * F (2 + hs.length) x) ≤ A * lam) :
    ‖∑ k ∈ (ShortInterval.integers ⟨a, M⟩),
      HdiffSpec.iteratedDifference hs (intervalPhase a (a + M) (F 0)) k‖ ≤
      C * ((M - (hs.sum : ℝ)) * Real.sqrt lam + (Real.sqrt lam)⁻¹) := by
  have hl : ∀ h ∈ hs, 0 ≤ h := fun h hh => (hhs h hh).le
  have hS : 0 ≤ hs.sum := List.sum_nonneg hl
  rw [differences_intervalPhase hs hl, sum_intervalPhase _ _ _ _ hS]
  let b := a + M - (hs.sum : ℝ)
  let Q := fun m => realDifferences hs (F m)
  have hder (m : ℕ) (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (Q m) (Q (m + 1) x) x :=
    realDifferences_hasDerivAt hF hs hl m hx
  have hsign' (x : ℝ) (hx : x ∈ Ioo a b) :
      lam ≤ s * Q 2 x ∧ s * Q 2 x ≤ A * lam := by
    obtain ⟨y, hy, hval⟩ := realDifferences_mean_value hF hs hhs 2 (Ioo_subset_Icc_self hx)
    dsimp [Q]
    rw [hval, mul_left_comm]
    exact hdd y hy
  have h := hbound (Q 0) (Q 1) (Q 2) a b lam (⌊a⌋ + 1) ⌊b⌋
    (by exact_mod_cast (Int.lt_floor_add_one a).le) (Int.floor_le b)
    (by dsimp [b]; linarith) hlam
    (fun x hx => (hder 0 x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder 0 x (Ioo_subset_Icc_self hx))
    (fun x hx => hder 1 x (Ioo_subset_Icc_self hx))
    (by rcases hsign with rfl | rfl
        · exact Or.inl (by simpa only [one_mul] using hsign')
        · exact Or.inr (by simpa only [neg_one_mul] using hsign'))
  rwa [show b - a = M - (hs.sum : ℝ) by dsimp [b]; ring] at h


private theorem second_derivative_power_bound {X M lam l : ℝ}
    (hX : 1 ≤ X) (hM : X ^ (7 / 8 : ℝ) ≤ M)
    (hl : 0 < l) (hlower : l * X ^ (-(3 / 2) : ℝ) ≤ lam)
    (hupper : lam ≤ l * X ^ (-(3 / 8) : ℝ)) :
    Real.sqrt lam + (Real.sqrt lam)⁻¹ / M ≤
      (Real.sqrt l + (Real.sqrt l)⁻¹) * X ^ (-(1 / 8) : ℝ) := by
  have hXp : 0 < X := by linarith
  have hMp : 0 < M := (Real.rpow_pos_of_pos hXp _).trans_le hM
  have hsqrt (t : ℝ) : Real.sqrt (l * X ^ t) = Real.sqrt l * X ^ (t / 2) := by
    rw [Real.sqrt_mul hl.le, Real.sqrt_eq_rpow (X ^ t), ← Real.rpow_mul hXp.le]
    ring_nf
  have h1 : Real.sqrt lam ≤ Real.sqrt l * X ^ (-(1 / 8) : ℝ) := by
    calc
      _ ≤ Real.sqrt (l * X ^ (-(3 / 8) : ℝ)) := Real.sqrt_le_sqrt hupper
      _ ≤ _ := by
        rw [hsqrt]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))
          (Real.sqrt_nonneg _)
  have h2 : (Real.sqrt lam)⁻¹ / M ≤ (Real.sqrt l)⁻¹ * X ^ (-(1 / 8) : ℝ) := by
    have hpos : 0 < Real.sqrt (l * X ^ (-(3 / 2) : ℝ)) := by positivity
    calc
      _ ≤ (Real.sqrt (l * X ^ (-(3 / 2) : ℝ)))⁻¹ / X ^ (7 / 8 : ℝ) :=
        div_le_div₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (inv_anti₀ hpos (Real.sqrt_le_sqrt hlower)) (by positivity) hM
      _ = _ := by
        rw [hsqrt, mul_inv_rev, ← Real.rpow_neg hXp.le, div_eq_mul_inv,
          ← Real.rpow_neg hXp.le]
        calc
          _ = (Real.sqrt l)⁻¹ * (X ^ (-(-(3 / 2) / 2) : ℝ) * X ^ (-(7 / 8) : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hXp]; norm_num
  rw [add_mul]
  exact add_le_add h1 h2

private theorem eventually_ge_rpow {e : ℝ} (he : 0 < e) (B : ℝ) :
    ∃ Y : ℝ, ∀ X ≥ Y, B ≤ X ^ e := by
  exact Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop he) B

private theorem pow_band (R : ℕ) {X U : ℝ}
    (hlo : X ^ (1 / 2 : ℝ) ≤ U) (hhi : U ≤ X ^ ((R : ℝ) + 3 / 2)) :
    ∃ r ≤ R, X ^ ((r : ℝ) + 1 / 2) ≤ U ∧ U ≤ X ^ ((r : ℝ) + 3 / 2) := by
  induction R with
  | zero =>
      exact ⟨0, le_rfl, by simpa using hlo, by simpa using hhi⟩
  | succ R ih =>
      by_cases h : U ≤ X ^ ((R : ℝ) + 3 / 2)
      · obtain ⟨r, hr, h₁, h₂⟩ := ih h
        exact ⟨r, hr.trans R.le_succ, h₁, h₂⟩
      · refine ⟨R + 1, le_rfl, ?_, hhi⟩
        have he : ((R + 1 : ℕ) : ℝ) + 1 / 2 = (R : ℝ) + 3 / 2 := by push_cast; ring
        rw [he]
        exact le_of_lt (lt_of_not_ge h)


private theorem progression_sum_large (j r : ℕ) (hj : 2 ≤ j) (e : ℝ)
    (he : 0 < e) (hesmall : e ≤ 1 / 16) (her : e * (2 * (r : ℝ) + 2) ≤ 1 / 8) :
    ∃ C Y : ℝ, 0 < C ∧
      ∀ (X τ : ℝ) (N D : ℕ) (a : ℤ) (c : CubeTuple j),
        1 < X → Y ≤ X → (N : ℝ) ≤ X + 1 → c ∈ cubes j N → 0 < D →
        (D : ℝ) ≤ X ^ e →
        X ^ ((r : ℝ) + 1 / 2) ≤ amplitude X τ c →
        amplitude X τ c ≤ X ^ ((r : ℝ) + 3 / 2) →
        ‖progressionAverage X τ c D a‖ ≤ C * X ^ (-(e * ((2 : ℝ) ^ r)⁻¹)) := by
  obtain ⟨L, B, hL, hB, hDeriv⟩ := derivative_bounds j (r + 2) hj (by omega)
  let A := max 1 (B / L)
  obtain ⟨C₂, hC₂, hsecond⟩ := Hdiff.secondDerivative A (le_max_left _ _)
  obtain ⟨C₁, hC₁, hdiff⟩ := Hdiff.iteratedDifferencing r
  obtain ⟨Y₁, hY₁⟩ := eventually_ge_rpow he 2
  obtain ⟨Y₂, hY₂⟩ := eventually_ge_rpow (e := 1 - 2 * e) (by linarith) ((r : ℝ) + 2)
  let l := L / (2 * Real.pi)
  have hl : 0 < l := by dsimp [l]; positivity
  let C₃ := C₂ * (Real.sqrt l + (Real.sqrt l)⁻¹)
  have hC₃ : 0 < C₃ := by dsimp [C₃]; positivity
  let p : ℝ := ((2 : ℝ)^r)⁻¹
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨C₁ * (2 + C₃)^p, max Y₁ Y₂, by positivity, ?_⟩
  intro X τ N D a c hX hY hN hc hD hd hlo hhi
  have hXp : 0 < X := zero_lt_one.trans hX
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  let T := X ^ e
  let K : ℕ := ⌊T⌋₊
  have hT : 2 ≤ T := hY₁ X ((le_max_left _ _).trans hY)
  have hKT : (K : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hTK : T < (K : ℝ) + 1 := Nat.lt_floor_add_one T
  have hK : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by linarith)
  have hKp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let J := progressionInterval X D a
  let b := J.v + J.length
  let M := J.length
  have hM : M = X / (D : ℝ) := rfl
  have hM₁ : X ^ (1 - e) ≤ M := by
    rw [hM, Real.rpow_sub hXp, Real.rpow_one]
    exact div_le_div_of_nonneg_left hXp.le hDp hd
  have hM₂ : X ^ (7 / 8 : ℝ) ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)).trans hM₁
  have hMpos : 0 < M := (Real.rpow_pos_of_pos hXp _).trans_le hM₂
  have hMK : ((r : ℝ) + 2) * (K : ℝ) ≤ M := by
    calc
      _ ≤ ((r : ℝ) + 2) * T := mul_le_mul_of_nonneg_left hKT (by positivity)
      _ ≤ X ^ (1 - 2 * e) * T :=
        mul_le_mul_of_nonneg_right (hY₂ X ((le_max_right _ _).trans hY)) (by positivity)
      _ = X ^ (1 - e) := by
        dsimp [T]
        rw [← Real.rpow_add hXp]
        congr 1
        ring
      _ ≤ M := hM₁
  have hKM : (K : ℝ) ≤ J.length := by
    change (K : ℝ) ≤ M
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hKp.le]
  let U := amplitude X τ c
  have hU : 0 < U := (Real.rpow_pos_of_pos hXp _).trans_le hlo
  let F (m : ℕ) (t : ℝ) :=
    (D : ℝ)^m * phaseDerivative τ c m (progressionPoint D a t) / (2 * Real.pi)
  have hF (m : ℕ) (t : ℝ) (ht : t ∈ Icc J.v b) :
      HasDerivAt (F m) (F (m + 1) t) t := by
    have ht' := progressionPoint_Icc hD ht
    have hlin : HasDerivAt (progressionPoint D a) (D : ℝ) t := by
      unfold progressionPoint
      have h := (((hasDerivAt_id t).const_mul (D : ℝ)).add_const (a : ℝ))
      rw [mul_one] at h
      exact h
    have h := ((phaseDerivative_hasDerivAt hc τ m (hXp.trans_le ht'.1)).comp t hlin).const_mul
      ((D : ℝ)^m) |>.div_const (2 * Real.pi)
    apply h.congr_deriv
    dsimp [F]
    rw [pow_succ]
    ring
  obtain ⟨s, hs, hsize⟩ := hDeriv X τ N c hX.le hN hc hU
  let f := intervalPhase J.v b (F 0)
  have hnorm : OneBoundedOnIntegers f := by
    intro k
    by_cases hk : (k : ℝ) ∈ Ioc J.v b
    · simpa [f, intervalPhase, hk, additivePhase] using
        (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * F 0 k)).le
    · simp [f, intervalPhase, hk]
  have hsupp : HdiffSpec.SupportedOn J f := by
    intro k hk
    exact ite_eq_right (fun h => hk ((mem_integers J k).mpr h))
  have hbase (t : ℝ) : additivePhase (F 0 t) = oscillation τ c (progressionPoint D a t) := by
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    simp only [F, pow_zero, one_mul, phaseDerivative_zero, additivePhase,
      CubePhaseSpec.oscillation, mul_div_cancel₀ _ hp, mul_comm Complex.I]
  have hn (hs' : List ℤ) (hr : hs'.length = r)
      (hk : ∀ h ∈ hs', 1 ≤ h ∧ h < (K : ℤ)) :
      ‖J.average (HdiffSpec.iteratedDifference hs' f)‖ ≤ C₃ * X ^ (-(1 / 8) : ℝ) := by
    have hkpos : ∀ h ∈ hs', 0 < h := fun h hh => by have := (hk h hh).1; omega
    have hsum : (hs'.sum : ℝ) ≤ (r : ℝ) * K := by
      have hle : ∀ h ∈ hs', h ≤ (K : ℤ) := fun h hh => (hk h hh).2.le
      have hh : hs'.sum ≤ hs'.length * (K : ℤ) := List.sum_le_length_nsmul _ _ hle
      exact_mod_cast (hr ▸ hh)
    have hlength : 1 ≤ M - (hs'.sum : ℝ) := by
      have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    let P := (hs'.map fun h : ℤ => (h : ℝ)).prod
    have hprod (ys : List ℝ) (hy : ∀ y ∈ ys, 1 ≤ y ∧ y ≤ T) :
        1 ≤ ys.prod ∧ ys.prod ≤ T ^ ys.length := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
          obtain ⟨hy₁, hyT⟩ := hy y (List.mem_cons_self ..)
          obtain ⟨h₁, h₂⟩ := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
          simp only [List.prod_cons, List.length_cons, pow_succ]
          exact ⟨one_le_mul_of_one_le_of_one_le hy₁ h₁,
            by rw [mul_comm (T ^ ys.length)]
               exact mul_le_mul hyT h₂ (by linarith) (by linarith)⟩
    obtain ⟨hP, hPt⟩ := hprod (hs'.map fun h : ℤ => (h : ℝ)) (by
      intro x hx
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hx
      exact ⟨by exact_mod_cast (hk k hk').1,
        (show (k : ℝ) ≤ K by exact_mod_cast (hk k hk').2.le).trans hKT⟩)
    simp only [List.length_map, hr] at hPt
    let W := (U / X ^ (r + 2)) * (D : ℝ) ^ (r + 2) * P
    let lam := l * W
    have hlam : 0 < lam := by dsimp [lam, W]; positivity
    have hlow : l * X ^ (-(3 / 2) : ℝ) ≤ lam := by
      apply mul_le_mul_of_nonneg_left _ hl.le
      have h₁ : X ^ (-(3 / 2) : ℝ) ≤ U / X ^ (r + 2) := by
        apply (le_div_iff₀ (pow_pos hXp _)).mpr
        rw [← Real.rpow_natCast, ← Real.rpow_add hXp]
        convert hlo using 2
        push_cast
        ring
      calc
        _ ≤ U / X ^ (r + 2) := h₁
        _ ≤ U / X ^ (r + 2) * (D : ℝ) ^ (r + 2) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD₁)
        _ ≤ W := le_mul_of_one_le_right (by positivity) hP
    have hupp : lam ≤ l * X ^ (-(3 / 8) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hl.le
      have h₁ : U / X ^ (r + 2) ≤ X ^ (-(1 / 2) : ℝ) := by
        apply (div_le_iff₀ (pow_pos hXp _)).mpr
        rw [← Real.rpow_natCast, ← Real.rpow_add hXp]
        convert hhi using 2
        push_cast
        ring
      calc
        W ≤ X ^ (-(1 / 2) : ℝ) * T ^ (r + 2) * T ^ r :=
          mul_le_mul (mul_le_mul h₁ (pow_le_pow_left₀ hDp.le hd _) (by positivity) (by positivity))
            hPt (by positivity) (by positivity)
        _ = X ^ (-(1 / 2) + e * (2 * (r : ℝ) + 2)) := by
          dsimp [T]
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hXp.le,
            ← Real.rpow_mul hXp.le, ← Real.rpow_add hXp, ← Real.rpow_add hXp]
          congr 1
          push_cast
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
    have hsg (t : ℝ) (ht : t ∈ Icc J.v b) :
        lam ≤ P * (s * F (2 + hs'.length) t) ∧
          P * (s * F (2 + hs'.length) t) ≤ A * lam := by
      have hh := hsize _ (progressionPoint_Icc hD ht)
      rw [phaseDerivative_eq_iteratedDeriv hc τ _ (hXp.trans_le (progressionPoint_Icc hD ht).1)] at hh
      have hf : P * (s * F (2 + hs'.length) t) =
          P * (D : ℝ) ^ (r + 2) / (2 * Real.pi) *
            (s * phaseDerivative τ c (r + 2) (progressionPoint D a t)) := by
        unfold F
        rw [hr, Nat.add_comm 2 r]
        ring
      let G := P * (D : ℝ) ^ (r + 2) / (2 * Real.pi)
      have hG : 0 ≤ G := by positivity
      have h₁ := mul_le_mul_of_nonneg_left hh.1 hG
      have h₂ := mul_le_mul_of_nonneg_left hh.2 hG
      have he₁ : G * (L * (U / X ^ (r + 2))) = lam := by
        dsimp [G, lam, l, W]
        ring
      have he₂ : G * (B * (U / X ^ (r + 2))) = (B / L) * lam := by
        dsimp [G, lam, l, W]
        field_simp
      rw [hf]
      exact ⟨he₁ ▸ h₁, (he₂ ▸ h₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le)⟩
    have hsbound := supported_second_derivative hF hs' hkpos hlam hlength hsecond hs hsg
    rw [unweighted_average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    have hsumpos : (0 : ℝ) ≤ (List.sum hs' : ℤ) := by
      exact_mod_cast List.sum_nonneg (fun k hk' => (hkpos k hk').le)
    calc
      _ ≤ (C₂ * ((M - _) * Real.sqrt lam + (Real.sqrt lam)⁻¹)) / M :=
        div_le_div_of_nonneg_right hsbound hMpos.le
      _ ≤ C₂ * (Real.sqrt lam + (Real.sqrt lam)⁻¹ / M) := by
        have ht : (M - (hs'.sum : ℝ)) * Real.sqrt lam ≤ M * Real.sqrt lam :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        calc
          _ ≤ (C₂ * (M * Real.sqrt lam + (Real.sqrt lam)⁻¹)) / M :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add_left ht _) hC₂.le) hMpos.le
          _ = _ := by field_simp
      _ ≤ _ := by
        rw [show C₃ * X ^ (-(1 / 8) : ℝ) =
          C₂ * ((Real.sqrt l + (Real.sqrt l)⁻¹) * X ^ (-(1 / 8) : ℝ)) by
          simp [C₃, mul_assoc]]
        exact mul_le_mul_of_nonneg_left (second_derivative_power_bound hX.le hM₂ hl hlow hupp) hC₂.le
  have hbnd := hdiff J K f (C₃ * X ^ (-(1 / 8) : ℝ)) hK hKM hnorm hsupp (by positivity) hn
  have hKdecay : (K : ℝ)⁻¹ ≤ 2 * X ^ (-e) := by
    rw [Real.rpow_neg hXp.le, ← div_eq_mul_inv]
    rw [inv_le_iff_one_le_mul₀ hKp, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hXp _)]
    linarith
  have hdecay : (K : ℝ)⁻¹ + C₃ * X ^ (-(1 / 8) : ℝ) ≤ (2 + C₃) * X ^ (-e) := by
    rw [add_mul]
    exact add_le_add hKdecay (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)) hC₃.le)
  have hjavg : ‖J.average f‖ ≤ C₁ * (2 + C₃)^p * X ^ (-(e * p)) := by
    refine hbnd.trans ?_
    change C₁ * ((K : ℝ)⁻¹ + C₃ * X ^ (-(1 / 8) : ℝ)) ^ p ≤ _
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdecay hp.le) hC₁.le).trans
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXp.le, neg_mul, mul_assoc]
  have hf (k : ℤ) (hk : k ∈ J.integers) :
      f k = oscillation τ c (progressionPoint D a k) := by
    have hh := (mem_integers J k).mp hk
    exact (ite_eq_left hh).trans (hbase k)
  have heq : progressionAverage X τ c D a = J.average f / (D : ℂ) := by
    change (X : ℂ)⁻¹ * _ = _
    rw [sum_progression hD a, unweighted_average, Finset.sum_congr rfl hf, div_div]
    have he' : (J.length : ℂ) * (D : ℂ) = (X : ℂ) := by
      exact_mod_cast (show M * (D : ℝ) = X by rw [hM, div_mul_cancel₀ _ hDp.ne'])
    rw [he']
    ring
  rw [heq, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) hD₁).trans hjavg


private theorem amplitude_le {j N : ℕ} {X τ : ℝ} {c : CubeTuple j}
    (hX : 1 ≤ X) (hN : (N : ℝ) ≤ X + 1) (hc : c ∈ cubes j N) :
    amplitude X τ c ≤ |τ| * (2 : ℝ) ^ j := by
  have hXp : 0 < X := by linarith
  have hprod : (∏ i : Fin j, |(c.2 i : ℝ)|) ≤ (2 * X) ^ j := by
    calc
      _ ≤ ∏ _ : Fin j, (2 * X) := by
        apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        intro i _
        have hi : |(c.2 i : ℝ)| ≤ (N : ℝ) := by
          exact_mod_cast CubeData.shift_bound hc i
        linarith
      _ = _ := by simp
  change |τ| * (∏ i : Fin j, |(c.2 i : ℝ)|) / X ^ j ≤ _
  rw [div_le_iff₀ (pow_pos hXp _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

theorem progression_bound : RealCubeSpec.progressionBoundStatement := by
  classical
  intro j hj A bound hbound
  obtain ⟨R, hR⟩ := exists_nat_ge A
  let e : ℝ := 1 / (32 * ((R : ℝ) + 2))
  have he : 0 < e := by dsimp [e]; positivity
  have hRe : e * (32 * ((R : ℝ) + 2)) = 1 := by dsimp [e]; field_simp
  have he' : e ≤ 1 / 16 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) he.le]
  have hbands (r : Fin (R + 1)) : e * (2 * (r.val : ℝ) + 2) ≤ 1 / 8 := by
    have hr : (r.val : ℝ) ≤ R := by exact_mod_cast Nat.le_of_lt_succ r.isLt
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) he.le]
  choose C Y hC hlarge using fun r : Fin (R + 1) =>
    progression_sum_large j r.val hj e he he' (hbands r)
  obtain ⟨Csmall, hCs, hsmall⟩ := progression_bound_small j hj
  obtain ⟨Cint, hCi, hint⟩ := realFactor_bound j hj
  obtain ⟨Ymod, hYmod⟩ := hbound e he
  obtain ⟨Ylen, hYlen⟩ := eventually_ge_rpow (e := 1 - e) (by linarith) 2
  let S : ℝ := ∑ r : Fin (R + 1), C r
  let T : ℝ := 2 + 3 * 2 ^ j + |Ymod| + |Ylen| + ∑ r : Fin (R + 1), |Y r|
  let p : ℝ := e * ((2 : ℝ) ^ R)⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg (fun r _ => (hC r).le)
  have hT : 2 ≤ T := by
    dsimp [T]
    have hnn : 0 ≤ ∑ r : Fin (R + 1), |Y r| := Finset.sum_nonneg (fun r _ => abs_nonneg _)
    linarith [show 0 ≤ (3 : ℝ) * 2 ^ j by positivity, abs_nonneg Ymod, abs_nonneg Ylen]
  have hp : 0 < p := by dsimp [p]; positivity
  have hpe : p ≤ e := by
    exact mul_le_of_le_one_right he.le
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  refine ⟨p, 3 + Csmall + S + Cint, T, hp, by linarith, by linarith, ?_⟩
  intro X τ N D a c hX hτ hN hc hD hd
  have hDpos : 0 < D := by omega
  have hDp : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hXt : 1 < X := by linarith
  have hXp : 0 < X := by linarith
  have hTmod : Ymod ≤ T := by
    dsimp [T]
    have hnn : 0 ≤ ∑ r : Fin (R + 1), |Y r| := Finset.sum_nonneg (fun r _ => abs_nonneg _)
    linarith [le_abs_self Ymod, abs_nonneg Ylen, show 0 ≤ (3 : ℝ) * 2 ^ j by positivity]
  have hTlen : Ylen ≤ T := by
    dsimp [T]
    have hnn : 0 ≤ ∑ r : Fin (R + 1), |Y r| := Finset.sum_nonneg (fun r _ => abs_nonneg _)
    linarith [le_abs_self Ylen, abs_nonneg Ymod, show 0 ≤ (3 : ℝ) * 2 ^ j by positivity]
  have hTD (r : Fin (R + 1)) : Y r ≤ T := by
    dsimp [T]
    have hn := Finset.single_le_sum (f := fun r : Fin (R + 1) => |Y r|)
      (fun r _ => abs_nonneg (Y r)) (Finset.mem_univ r)
    linarith [le_abs_self (Y r), abs_nonneg Ymod, abs_nonneg Ylen,
      show 0 ≤ (3 : ℝ) * 2 ^ j by positivity]
  have hRX : (3 : ℝ) * 2 ^ j ≤ X := by
    dsimp [T] at hX
    have hnn : 0 ≤ ∑ r : Fin (R + 1), |Y r| := Finset.sum_nonneg (fun r _ => abs_nonneg _)
    linarith [abs_nonneg Ymod, abs_nonneg Ylen]
  have hd' : (D : ℝ) ≤ X ^ e := hd.trans (hYmod X (hTmod.trans hX))
  have hlen : 2 ≤ X / (D : ℝ) := by
    refine (hYlen X (hTlen.trans hX)).trans ?_
    rw [Real.rpow_sub hXp, Real.rpow_one]
    exact div_le_div_of_nonneg_left hXp.le hDp hd'
  let U := amplitude X τ c
  have hUle : U ≤ X ^ ((R : ℝ) + 3 / 2) := by
    calc
      _ ≤ |τ| * 2 ^ j := amplitude_le hXt.le hN hc
      _ ≤ (3 * X ^ A) * 2 ^ j := mul_le_mul_of_nonneg_right hτ (by positivity)
      _ = X ^ A * (3 * 2 ^ j) := by ring
      _ ≤ X ^ A * X := mul_le_mul_of_nonneg_left hRX (by positivity)
      _ = X ^ (A + 1) := by rw [Real.rpow_add hXp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hXt.le (by linarith)
  have hhalf : X ^ (-(1 / 2) : ℝ) ≤ X ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hXt.le (by linarith)
  by_cases hU : U ≤ X ^ (1 / 2 : ℝ)
  · have hroot : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hXt.le (by norm_num)
    calc
      _ ≤ (3 + Csmall * U) / X := hsmall X τ N D a c hXt.le hN hc hDpos hlen
      _ ≤ (3 + Csmall) * X ^ (1 / 2 : ℝ) / X := by
        apply div_le_div_of_nonneg_right _ hXp.le
        rw [add_mul]
        exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hU hCs.le)
      _ = (3 + Csmall) * X ^ (-(1 / 2) : ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hXp.ne']
        norm_num
      _ ≤ _ := mul_le_mul (by linarith) hhalf (by positivity) (by linarith)
  · have hUp : 0 < U :=
      (Real.rpow_pos_of_pos hXp (1 / 2 : ℝ)).trans (lt_of_not_ge hU)
    obtain ⟨r, hr, hlo, hhi⟩ := pow_band R (le_of_lt (lt_of_not_ge hU)) hUle
    let i : Fin (R + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
    have hpr : p ≤ e * ((2 : ℝ)^r)⁻¹ := by
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hr)) he.le
    have hsum := hlarge i X τ N D a c hXt ((hTD i).trans hX) hN hc hDpos hd' hlo hhi
    have hCiS : C i ≤ S :=
      Finset.single_le_sum (fun r _ => (hC r).le) (Finset.mem_univ i)
    have hsum' : ‖progressionAverage X τ c D a‖ ≤ S * X ^ (-p) :=
      hsum.trans (mul_le_mul hCiS (Real.rpow_le_rpow_of_exponent_le hXt.le (neg_le_neg hpr))
        (by positivity) hS)
    have hIntegral : ‖realFactor X τ c / (D : ℂ)‖ ≤ Cint * X ^ (-p) := by
      rw [norm_div, Complex.norm_natCast]
      calc
        _ ≤ ‖realFactor X τ c‖ := div_le_self (norm_nonneg _) hD₁
        _ ≤ Cint * min 1 U⁻¹ := hint X τ N c hXt.le hN hc hUp
        _ ≤ Cint * U⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hCi.le
        _ ≤ Cint * X ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg hXp.le]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.rpow_pos_of_pos hXp _) (le_of_lt (lt_of_not_ge hU))) hCi.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hhalf hCi.le
    calc
      _ ≤ ‖progressionAverage X τ c D a‖ + ‖realFactor X τ c / (D : ℂ)‖ := norm_sub_le _ _
      _ ≤ S * X ^ (-p) + Cint * X ^ (-p) := add_le_add hsum' hIntegral
      _ ≤ _ := by rw [← add_mul]; gcongr; linarith

end

end LocalUniformity.RealCube
