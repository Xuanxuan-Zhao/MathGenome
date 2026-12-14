import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPeriods
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn

open scoped BigOperators Pointwise NNReal ENNReal
open Finset MeasureTheory ProbabilityTheory
open LocalUniformity.InvPeriodsSpec

namespace LocalUniformity.InvPeriods

variable {M : ℕ} [NeZero M]

private theorem root_pow (p : ℕ) (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ p) ^ (1 / (p : ℝ)) = x := by
  rw [← Real.rpow_natCast_mul hx]
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [mul_one_div_cancel this, Real.rpow_one]

private theorem normP_le {p : ℕ} (hp : 0 < p) {f : ZMod M → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : (𝔼 x, |f x| ^ p) ≤ b ^ p) : normP p f ≤ b := by
  unfold normP finiteAverage
  rw [← root_pow p hp hb]
  exact Real.rpow_le_rpow (expect_nonneg fun _ _ => by positivity) h (by positivity)

private theorem normP_add {p : ℕ} (hp : 0 < p) (f g : ZMod M → ℝ) :
    normP p (f + g) ≤ normP p f + normP p g := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have he (u : ZMod M → ℝ) : normP p u =
      (∑ x, |u x| ^ p) ^ (1 / (p : ℝ)) * ((M : ℝ)⁻¹) ^ (1 / (p : ℝ)) := by
    unfold normP finiteAverage
    rw [expect_eq_sum_div_card, card_univ, ZMod.card, div_eq_mul_inv,
      Real.mul_rpow (sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _) (by positivity)]
  rw [he, he, he, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  simpa only [Pi.add_apply, Real.rpow_natCast] using Real.Lp_add_le univ f g hp'

private theorem normP_smul {p : ℕ} (hp : 0 < p) (c : ℚ≥0) (f : ZMod M → ℝ) :
    normP p (c • f) = (c : ℝ) * normP p f := by
  unfold normP finiteAverage
  simp only [Pi.smul_apply, NNRat.smul_def, abs_mul, abs_of_nonneg (NNRat.cast_nonneg c : (0 : ℝ) ≤ c), mul_pow,
    ← mul_expect]
  rw [Real.mul_rpow (by positivity) (expect_nonneg fun _ _ => by positivity),
    root_pow p hp (NNRat.cast_nonneg c : (0 : ℝ) ≤ c)]

private theorem normP_translate (p : ℕ) (f : ZMod M → ℝ) (t : ZMod M) :
    normP p (fun x => f (x + t)) = normP p f := by
  unfold normP finiteAverage
  congr 1
  exact Fintype.expect_equiv (Equiv.addRight t) _ _ (by intro; rfl)

private theorem normP_neg (p : ℕ) (f : ZMod M → ℝ) :
    normP p (fun x => -f x) = normP p f := by
  simp [normP]

private theorem normP_expect_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {p : ℕ} (hp : 0 < p) (f : ι → ZMod M → ℝ) {b : ℝ}
    (h : ∀ i ∈ s, normP p (f i) ≤ b) :
    normP p (fun x => 𝔼 i ∈ s, f i x) ≤ b := by
  have hn := le_expect_nonempty_of_subadditive (f := f) (normP p) (normP_add hp)
    (fun n a => normP_smul hp ((n : ℚ≥0)⁻¹) a) hs
  rw [show (fun x => 𝔼 i ∈ s, f i x) = 𝔼 i ∈ s, f i by
    funext x
    rw [expect_apply]]
  exact hn.trans (expect_le hs h)

private theorem smooth_bound {p : ℕ} (hp : 0 < p) {T : Finset (ZMod M)} (hT : T.Nonempty)
    (g : ZMod M → ℝ) {b : ℝ}
    (ht : ∀ t ∈ T, normP p (fun x => g (x + t) - g x) ≤ b) (n : ℕ) :
    normP p (fun x => smooth T g n x - g x) ≤ n * b := by
  induction n with
  | zero =>
    simp only [smooth, sub_self, Nat.cast_zero, zero_mul]
    apply normP_le hp le_rfl
    simp [hp.ne']
  | succ n ih =>
    have hstep : ∀ t ∈ T, normP p (fun x => g (x - t) - g x) ≤ b := by
      intro t ht'
      have he := normP_translate p (fun x => -(g (x + t) - g x)) (-t)
      rw [show (fun x => -(g ((x + -t) + t) - g (x + -t))) =
          (fun x => g (x - t) - g x) by
        funext x
        rw [neg_sub, ← sub_eq_add_neg, sub_add_cancel]] at he
      exact he.trans_le ((normP_neg p _).trans_le (ht t ht'))
    have hbound : ∀ t ∈ T,
        normP p (fun x => smooth T g n (x - t) - g x) ≤ n * b + b := by
      intro t ht'
      let f := fun x => smooth T g n (x - t) - g (x - t)
      let u := fun x => g (x - t) - g x
      have hf : normP p f ≤ n * b :=
        by simpa only [sub_eq_add_neg, f] using
          (normP_translate p (fun x => smooth T g n x - g x) (-t)).trans_le ih
      rw [show (fun x => smooth T g n (x - t) - g x) = f + u by
        funext x
        simp only [Pi.add_apply, f, u]
        ring]
      exact (normP_add hp f u).trans (add_le_add hf (hstep t ht'))
    simpa only [smooth, finiteAverage, expect_sub_distrib, expect_const hT, Nat.cast_succ, add_mul,
      one_mul] using normP_expect_le T hT hp _ hbound

private theorem abs_expect_le_root {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p : ℕ} (hp : 0 < p) (f : ι → ℝ) :
    |𝔼 a ∈ s, f a| ≤ (𝔼 a ∈ s, |f a| ^ p) ^ (1 / (p : ℝ)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hs₀ : 0 ≤ ∑ a ∈ s, |f a| ^ p := sum_nonneg fun _ _ => by positivity
  have hj := Real.rpow_sum_le_const_mul_sum_rpow s f hp'
  simp only [Real.rpow_natCast] at hj
  rw [expect_eq_sum_div_card (f := fun a => |f a| ^ p)]
  apply (Finset.abs_expect_le _ _).trans
  rw [expect_eq_sum_div_card, ← root_pow p hp (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hc.le)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [div_pow, div_le_div_iff₀ (pow_pos hc _) hc]
  calc
    _ ≤ ((s.card : ℝ) ^ ((p : ℝ) - 1) * ∑ a ∈ s, |f a| ^ p) * s.card :=
      mul_le_mul_of_nonneg_right hj hc.le
    _ = _ := by
      rw [mul_right_comm, ← Real.rpow_add_one hc.ne', sub_add_cancel, Real.rpow_natCast]
      ring

private theorem translate_average_bound {p : ℕ} (hp : 0 < p) {A : Finset (ZMod M)}
    (hA : A.Nonempty) (f : ZMod M → ℝ) (x : ZMod M) :
    |averageTranslate A f x| ≤ density A ^ (-(1 / (p : ℝ))) * normP p f := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hsum : ∑ a ∈ A, |f (x + a)| ^ p ≤ ∑ a, |f (x + a)| ^ p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have he : (𝔼 a ∈ A, |f (x + a)| ^ p) ≤ (density A)⁻¹ * (𝔼 a, |f a| ^ p) := by
    rw [← Fintype.expect_equiv (Equiv.addLeft x) (fun a => |f (x + a)| ^ p)
      (fun a => |f a| ^ p) (by intro; rfl)]
    simp only [expect_eq_sum_div_card, card_univ, ZMod.card, density]
    rw [show ((A.card : ℝ) / M)⁻¹ * ((∑ a, |f (x + a)| ^ p) / M) =
        (∑ a, |f (x + a)| ^ p) / A.card by field_simp]
    exact div_le_div_of_nonneg_right hsum hc.le
  refine (abs_expect_le_root hA hp (fun a => f (x + a))).trans ?_
  have hd : 0 ≤ density A := div_nonneg hc.le hM.le
  have hh := Real.rpow_le_rpow (expect_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
    he (by positivity : 0 ≤ 1 / (p : ℝ))
  have hn : 0 ≤ (𝔼 a, |f a| ^ p) := expect_nonneg fun _ _ => by positivity
  rw [Real.mul_rpow (inv_nonneg.mpr hd) hn, Real.inv_rpow hd] at hh
  simpa only [Real.rpow_neg hd, normP, finiteAverage] using hh

private theorem integral_uniform_expect {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (f : ι → ℝ) :
    (∫ a, f a ∂uniformOn Set.univ) = 𝔼 a, f a := by
  have hm : uniformOn (Set.univ : Set ι) = (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count := by
    ext s
    rw [uniformOn_univ, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hm, integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

private theorem abs_pow_le_exp (p : ℕ) (z : ℝ) :
    |z| ^ p ≤ (p.factorial : ℝ) * (Real.exp z + Real.exp (-z)) := by
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp |z| (abs_nonneg z) p)
  rw [mul_comm] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ hf.le)
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    linarith [Real.exp_pos (-z)]
  · rw [abs_of_nonpos hz]
    linarith [Real.exp_pos z]

private theorem moment_of_exp_bounds {Ω : Type*} [Fintype Ω] {p : ℕ} (hp : 0 < p)
    (Z : Ω → ℝ) (hpos : (𝔼 a, Real.exp (Z a)) ≤ (2 : ℝ)^p)
    (hneg : (𝔼 a, Real.exp (-Z a)) ≤ (2 : ℝ)^p) :
    (𝔼 a, |Z a|^p) ≤ (4 * (p : ℝ))^p := by
  calc
    _ ≤ 𝔼 a, (p.factorial : ℝ) * (Real.exp (Z a) + Real.exp (-Z a)) := by
      apply expect_le_expect
      intro a _
      exact abs_pow_le_exp p (Z a)
    _ ≤ (p.factorial : ℝ) * ((2 : ℝ)^p + 2^p) := by
      rw [← mul_expect, expect_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hpos hneg) (by positivity)
    _ ≤ (4 * (p : ℝ))^p := by
      have hfac : (p.factorial : ℝ) ≤ (p : ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
      have htwo : (2 : ℝ) ≤ (2 : ℝ)^p := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
      rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      calc
        _ ≤ (p : ℝ)^p * ((2 : ℝ)^p + 2^p) := by gcongr
        _ ≤ (p : ℝ)^p * ((2 : ℝ)^p * 2^p) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← two_mul]
          gcongr
        _ = _ := by ring

private theorem empirical_sum_subgaussian {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (m : ℕ) (F : ι → ℝ) (hFmeas₀ : Measurable F)
    (hF : ∀ a, F a ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF
      (fun a : Fin m → ι => ∑ j, (F (a j) - 𝔼 z, F z)) (m : ℝ≥0)
      (uniformOn Set.univ) := by
  classical
  let ν := uniformOn (Set.univ : Set ι)
  let μ := Measure.pi (fun _ : Fin m => ν)
  have hμ : μ = uniformOn Set.univ := by
    simpa only [μ, ν, Set.pi_univ] using
      (uniformOn_pi (ι := Fin m) (f := fun _ => (Set.univ : Set ι))).symm
  let c : ℝ := 𝔼 z, F z
  have hc₀ : 0 ≤ c := expect_nonneg fun z _ => (hF z).1
  have hc₁ : c ≤ 1 := expect_le univ_nonempty fun z _ => (hF z).2
  let Y : Fin m → (Fin m → ι) → ℝ := fun j a => F (a j) - c
  have hFmeas : Measurable (fun a => F a - c) := hFmeas₀.sub_const c
  have hYmeas : ∀ j, Measurable (Y j) := fun j => hFmeas.comp (measurable_pi_apply j)
  have hi : iIndepFun Y μ := iIndepFun_pi (fun _ => hFmeas.aemeasurable)
  have hcenter : ∀ j, (∫ a, Y j a ∂μ) = 0 := by
    intro j
    change (∫ a, (fun z => F z - c) (a j) ∂μ) = 0
    have heval : Measurable (fun a : Fin m → ι => a j) := measurable_pi_apply j
    rw [← integral_map (μ := μ) (f := fun z => F z - c) heval.aemeasurable
      hFmeas.aestronglyMeasurable]
    change (∫ z, (F z - c) ∂(Measure.pi (fun _ : Fin m => ν)).map (fun a => a j)) = 0
    rw [Measure.pi_map_eval]
    simp only [measure_univ, prod_const_one, one_smul, ν]
    rw [integral_uniform_expect, expect_sub_distrib, Fintype.expect_const, sub_self]
  have hsub : ∀ j, HasSubgaussianMGF (Y j) (1 : ℝ≥0) μ := by
    intro j
    have hb : ∀ᵐ a ∂μ, Y j a ∈ Set.Icc (-1 : ℝ) 1 := ae_of_all _ fun a => by
      exact ⟨by dsimp [Y]; linarith [(hF (a j)).1], by dsimp [Y]; linarith [(hF (a j)).2]⟩
    convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hYmeas j).aemeasurable hb
      (hcenter j) using 1
    norm_num [Real.nnnorm_of_nonneg]
  rw [← hμ]
  have hh := HasSubgaussianMGF.sum_of_iIndepFun hi (s := univ) (fun j _ => hsub j)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hh

set_option maxHeartbeats 420000 in
/-- The scaled empirical error has moment at most `(4 * p)^p`. -/
private theorem empirical_scaled_moment {ι : Type*} [Fintype ι] [Nonempty ι]
    {m p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hm : (65536 : ℝ) * p * (k : ℝ)^2 ≤ m) (F : ι → ℝ)
    (hF : ∀ a, F a ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 a : Fin m → ι, |(256 * (k : ℝ) * p) * ((𝔼 j, F (a j)) - (𝔼 z, F z))| ^ p)
      ≤ (4 * (p : ℝ)) ^ p := by
  classical
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm₀ : 0 < (m : ℝ) := (by positivity : 0 < (65536 : ℝ) * p * (k : ℝ)^2).trans_le hm
  let c : ℝ := 𝔼 z, F z
  let S : (Fin m → ι) → ℝ := fun a => ∑ j, (F (a j) - c)
  have hS : HasSubgaussianMGF S (m : ℝ≥0) (uniformOn Set.univ) :=
    empirical_sum_subgaussian m F (fun _ _ => trivial) hF
  let r : ℝ := 256 * (k : ℝ) * p / m
  have hr : (m : ℝ) * r ^ 2 / 2 ≤ (p : ℝ) / 2 := by
    have he : (m : ℝ) * r ^ 2 / 2 = (65536 * (k : ℝ)^2 * p^2) / (2 * m) := by
      dsimp [r]
      field_simp [hm₀.ne']
      ring
    rw [he, div_le_iff₀ (by positivity : 0 < (2 * m : ℝ))]
    calc
      _ = (p : ℝ) * (65536 * p * (k : ℝ)^2) := by ring
      _ ≤ (p : ℝ) * m := mul_le_mul_of_nonneg_left hm hp₀.le
      _ = _ := by ring
  have he : Real.exp ((p : ℝ) / 2) ≤ (2 : ℝ) ^ p := by
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      rw [Real.exp_half]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, Real.exp_one_lt_three.le.trans (by norm_num)⟩
    rw [show (p : ℝ) / 2 = p * (1 / 2) by ring, Real.exp_nat_mul]
    gcongr
  have hmg (sign : ℝ) (hsign : sign ^ 2 = r ^ 2) :
      (𝔼 a, Real.exp (sign * S a)) ≤ (2 : ℝ) ^ p := by
    have hh := hS.mgf_le sign
    rw [mgf, integral_uniform_expect, NNReal.coe_natCast, hsign] at hh
    exact hh.trans ((Real.exp_le_exp.mpr hr).trans he)
  have hcalc (a : Fin m → ι) :
      256 * (k : ℝ) * p * ((𝔼 j, F (a j)) - c) = r * S a := by
    simp only [S, r, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fintype.expect_eq_sum_div_card]
    field_simp [hm₀.ne']
  have hrw : (𝔼 a : Fin m → ι, |256 * (k : ℝ) * p * ((𝔼 j, F (a j)) - c)| ^ p) =
      (𝔼 a : Fin m → ι, |r * S a| ^ p) :=
    expect_congr rfl fun a _ => congrArg (fun z : ℝ => |z| ^ p) (hcalc a)
  exact hrw.trans_le (moment_of_exp_bounds hp (fun a => r * S a) (hmg r rfl)
    (by simpa only [neg_mul] using hmg (-r) (by ring)))

private theorem card_good {ι : Type*} [Fintype ι] {F : ι → ℝ} {B : ℝ}
    (hB : 0 < B) (hF : ∀ i, 0 ≤ F i) (hmean : (𝔼 i, F i) ≤ B / 2) :
    (Fintype.card ι : ℝ) / 2 ≤ ((univ.filter fun i => F i ≤ B).card : ℝ) := by
  classical
  let bad := univ.filter fun i => ¬ F i ≤ B
  have hbad : (bad.card : ℝ) * B ≤ ∑ i, F i := by
    calc
      _ = ∑ _i ∈ bad, B := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, F i := sum_le_sum fun i hi => le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
      _ ≤ ∑ i, F i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hF i)
  have havg := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (Fintype.card ι))
  rw [Fintype.card_mul_expect] at havg
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => F i ≤ B)
  simp only [card_univ] at hc
  have hcr : (((univ : Finset ι).filter fun i => F i ≤ B).card : ℝ) + bad.card =
      Fintype.card ι := by exact_mod_cast hc
  have hb' : (bad.card : ℝ) ≤ (Fintype.card ι : ℝ) / 2 := by
    apply le_of_mul_le_mul_right _ hB
    linarith only [hbad.trans havg, show (Fintype.card ι : ℝ) * (B / 2) =
      (Fintype.card ι : ℝ) / 2 * B by ring]
  linarith

private noncomputable def empirical {m : ℕ} (F : ZMod M → ℝ)
    (a : Fin m → ZMod M) (x : ZMod M) : ℝ := 𝔼 j, F (x + a j)

private theorem many_good_tuples {p m k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hm : (65536 : ℝ) * p * (k : ℝ)^2 ≤ m)
    {A : Finset (ZMod M)} (hA : A.Nonempty) (F : ZMod M → ℝ)
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ U : Finset (Fin m → ZMod M),
      (A.card : ℝ)^m / 2 ≤ U.card ∧
      ∀ a ∈ U, normP p (fun x => empirical F a x - averageTranslate A F x) ≤
        1 / (32 * (k : ℝ)) := by
  classical
  let : Nonempty A := hA.to_subtype
  let emb : (Fin m → A) ↪ (Fin m → ZMod M) :=
    ⟨fun a j => a j, fun a b h => funext fun j => Subtype.ext (congrFun h j)⟩
  let s : ℝ := 256 * (k : ℝ) * p
  have hs : 0 < s := by dsimp [s]; positivity
  let err : (Fin m → A) → ZMod M → ℝ := fun a x => empirical F (emb a) x - averageTranslate A F x
  let J : (Fin m → A) → ℝ := fun a => 𝔼 x, |s * err a x| ^ p
  let B : ℝ := (8 * (p : ℝ))^p
  have hB : 0 < B := by dsimp [B]; positivity
  have heq (x : ZMod M) : averageTranslate A F x = 𝔼 z : A, F (x + z) := by
    unfold averageTranslate finiteAverage
    rw [expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_coe]
    congr 1
    exact (Finset.sum_coe_sort A (fun z => F (x + z))).symm
  have hmean : (𝔼 a, J a) ≤ B / 2 := by
    unfold J
    rw [expect_comm]
    refine (expect_le (a := (4 * (p : ℝ))^p) univ_nonempty fun x _ => ?_).trans ?_
    · have hemb (a : Fin m → A) (j : Fin m) : emb a j = (a j : ZMod M) := rfl
      simp only [err, empirical, heq, s, hemb]
      exact empirical_scaled_moment hp hk hm (fun z : A => F (x + z)) (fun z => hF _)
    · have ht : (2 : ℝ) ≤ 2^p := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      calc
        _ ≤ (4 * (p : ℝ))^p * 2^p := by gcongr
        _ = B := by
          unfold B
          rw [← mul_pow]
          congr 1
          ring
  refine ⟨(univ.filter fun a => J a ≤ B).map emb, ?_, ?_⟩
  · simpa only [card_map, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
      using card_good hB (fun a => expect_nonneg fun _ _ => by positivity) hmean
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
    have hj : J v ≤ B := (mem_filter.mp hv).2
    have he : (𝔼 x, |err v x|^p) ≤ (1 / (32 * (k : ℝ)))^p := by
      have hscale : s * (1 / (32 * (k : ℝ))) = 8 * p := by
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        dsimp [s]
        field_simp
        ring
      change (𝔼 x, |s * err v x|^p) ≤ _ at hj
      simp only [abs_mul, abs_of_pos hs, mul_pow, ← mul_expect] at hj
      unfold B at hj
      rw [← hscale, mul_pow s (1 / (32 * (k : ℝ)))] at hj
      exact le_of_mul_le_mul_left hj (pow_pos hs _)
    exact normP_le hp (by positivity) he

private theorem common_shifts {m : ℕ} (U : Finset (Fin m → ZMod M)) :
    ∃ a : Fin m → ZMod M, (U.card : ℝ) / (M : ℝ)^m * M ≤
      ((univ.filter fun t : ZMod M => (fun j => a j + t) ∈ U).card : ℝ) := by
  classical
  let count : (Fin m → ZMod M) → ℝ := fun a =>
    ((univ.filter fun t : ZMod M => (fun j => a j + t) ∈ U).card : ℝ)
  have hcount (a : Fin m → ZMod M) : count a =
      ∑ t : ZMod M, (if (fun j => a j + t) ∈ U then (1 : ℝ) else 0) := by
    simp [count, sum_boole]
  have havg : (𝔼 a, count a) = (U.card : ℝ) / (M : ℝ)^m * M := by
    have ht (t : ZMod M) : (𝔼 a : Fin m → ZMod M,
        if (fun j => a j + t) ∈ U then (1 : ℝ) else 0) =
        (U.card : ℝ) / (M : ℝ)^m := by
      rw [Fintype.expect_equiv (Equiv.addRight (fun _ : Fin m => t))
        (fun a => if (fun j => a j + t) ∈ U then (1 : ℝ) else 0)
        (fun a => if a ∈ U then 1 else 0) (by intro; rfl)]
      simp [Fintype.expect_eq_sum_div_card, ZMod.card]
    simp_rw [hcount, Fintype.expect_eq_sum_div_card]
    rw [sum_comm, sum_div]
    simp_rw [← Fintype.expect_eq_sum_div_card, ht, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  obtain ⟨a, _, ha⟩ := exists_le_of_le_expect univ_nonempty havg.ge
  exact ⟨a, ha⟩

private theorem period_from_shifts {m p : ℕ} (hp : 0 < p)
    (F g : ZMod M → ℝ) (a : Fin m → ZMod M) (s t : ZMod M) {b : ℝ}
    (hs : normP p (fun x => empirical F (fun j => a j + s) x - g x) ≤ b)
    (ht : normP p (fun x => empirical F (fun j => a j + t) x - g x) ≤ b) :
    normP p (fun x => g (x + (t - s)) - g x) ≤ b + b := by
  let f : ZMod M → ℝ := fun x => empirical F (fun j => a j + s) x - g x
  let u : ZMod M → ℝ := fun x => g x - empirical F (fun j => a j + s) x
  let v : ZMod M → ℝ := fun x => empirical F (fun j => a j + t) x - g x
  have he (x : ZMod M) :
      empirical F (fun j => a j + s) (x + (t - s)) =
        empirical F (fun j => a j + t) x := by
    unfold empirical
    apply expect_congr rfl
    intro j _
    apply congrArg F
    change x + (t - s) + (a j + s) = x + (a j + t)
    calc
      _ = x + a j + ((t - s) + s) := by ac_rfl
      _ = _ := by rw [sub_add_cancel, add_assoc]
  have huv : (fun x => g (x + (t - s)) - g x) = (fun x => u (x + (t - s))) + v := by
    funext x
    simp only [Pi.add_apply, u, v, he]
    ring
  rw [huv]
  apply (normP_add hp _ _).trans
  apply add_le_add _ ht
  rw [normP_translate]
  have hu : u = fun x => -f x := by funext x; simp [u, f]
  rw [hu, normP_neg]
  exact hs

private theorem density_exponent_bound {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    α ^ (-(1 / (exponent α : ℝ))) / 16 < 1 / 8 := by
  have hlog : 0 < Real.log (4 / α) := Real.log_pos ((lt_div_iff₀ hα).mpr (by linarith))
  have hp : (0 : ℝ) < exponent α := (by positivity : 0 < 20 * Real.log (4 / α)).trans_le
    (Nat.le_ceil _)
  have hlog₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb : (20 : ℝ) * Real.log (4 / α) ≤ exponent α := Nat.le_ceil _
  rw [Real.log_div (by norm_num) hα.ne'] at hb
  have hl : -Real.log α / (exponent α : ℝ) ≤ 1 / 20 := by
    apply (div_le_iff₀ hp).mpr
    linarith
  have he : Real.exp (1 / 20) < 2 := by
    apply (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) / 20 < 1 / 2)).trans_le
    rw [Real.exp_half]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, Real.exp_one_lt_three.le.trans (by norm_num)⟩
  rw [Real.rpow_def_of_pos hα, show Real.log α * -(1 / (exponent α : ℝ)) =
    -Real.log α / (exponent α : ℝ) by ring]
  linarith only [(Real.exp_le_exp.mpr hl).trans_lt he]

theorem almostPeriods : almostPeriodsStatement := by
  classical
  refine ⟨65536, by norm_num, ?_⟩
  intro C hC M inst A hA
  dsimp only
  let α := density A
  let p := exponent α
  let m := sampleSize C α
  let F := sumsetIndicator A
  let g := profile A
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hα : 0 < α := div_pos (by exact_mod_cast hA.card_pos) hM
  have hα₁ : α ≤ 1 := by
    apply (div_le_iff₀ hM).mpr
    exact_mod_cast (card_le_univ A).trans_eq (by simp)
  have hp : 0 < p := Nat.ceil_pos.mpr
    (mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hα).mpr (by linarith))))
  have hm : (65536 : ℝ) * p * (p : ℝ)^2 ≤ m := by
    apply le_trans _ (Nat.le_ceil _)
    gcongr
  have hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold F sumsetIndicator
    split <;> simp
  obtain ⟨U, hU, hgood⟩ := many_good_tuples hp hp hm hA F hF
  obtain ⟨a, ha⟩ := common_shifts U
  let S := univ.filter fun t : ZMod M => (fun j => a j + t) ∈ U
  have hS : α^m * M / 2 ≤ (S.card : ℝ) := by
    apply le_trans _ ha
    change ((A.card : ℝ) / M)^m * M / 2 ≤ _
    rw [div_pow]
    calc
      _ = ((A.card : ℝ)^m / 2) / (M : ℝ)^m * M := by ring
      _ ≤ _ := by gcongr
  have hS' : S.Nonempty := card_pos.mp (by
    have ht : 0 < (S.card : ℝ) := (by positivity : 0 < α^m * M / 2).trans_le hS
    exact_mod_cast ht)
  obtain ⟨s, hs⟩ := hS'
  let T := S.map (Equiv.addRight (-s)).toEmbedding
  have hT : T.Nonempty := (show S.Nonempty from ⟨s, hs⟩).map
  have hperiod : ∀ t ∈ T, normP p (fun x => g (x + t) - g x) ≤ 1 / (16 * (p : ℝ)) := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ht
    have hv' : (fun j => a j + v) ∈ U := (mem_filter.mp hv).2
    have hs' : (fun j => a j + s) ∈ U := (mem_filter.mp hs).2
    have h := period_from_shifts hp F g a s v (hgood _ hs') (hgood _ hv')
    change normP p (fun x => g (x + (v + -s)) - g x) ≤ _
    rw [← sub_eq_add_neg]
    exact h.trans_eq (by ring)
  refine ⟨T, hT, by simpa only [T, card_map] using hS, hperiod, ?_⟩
  let g₁ := smooth T g p
  have hg₁ : normP p (fun x => g₁ x - g x) ≤ 1 / 16 := by
    have h := smooth_bound hp hT g hperiod p
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    exact h.trans_eq (by field_simp)
  refine ⟨hg₁, fun x => ⟨?_, density_exponent_bound hα hα₁⟩⟩
  have he : averageTranslate A g₁ x - averageTranslate A g x =
      averageTranslate A (fun y => g₁ y - g y) x := by
    simp only [averageTranslate, finiteAverage, expect_sub_distrib]
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hg₁ (Real.rpow_nonneg hα.le (-(1 / (p : ℝ))))
  refine (translate_average_bound hp hA (fun y => g₁ y - g y) x).trans ?_
  simpa only [div_eq_mul_inv, one_mul] using hh

end LocalUniformity.InvPeriods
