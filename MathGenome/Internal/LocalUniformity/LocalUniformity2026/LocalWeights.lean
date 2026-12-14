import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Fin.Tuple.Finset
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalWeights

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.LocalWeights

noncomputable section

open QuantSpec WeightMomSpec LocalWeightsSpec CubeSpec

theorem longWeightMoments.{w} : LocalWeightsSpec.longWeightMomentsStatement.{w} :=
  WeightMom.longWeightMoments

theorem independentMaximum.{w} : LocalWeightsSpec.independentMaximumStatement.{w} :=
  WeightMom.independentMaximum

theorem intervalGowers_pow_eq {s : ℕ} (hs : 0 < s) (I : ShortInterval)
    (f : IntegerSequence) :
    (intervalGowers s I f) ^ (2 ^ s : ℕ) =
      (intervalCubeMean (j := s) I (fun _ => f)).re := by
  unfold intervalGowers
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Box.intervalCube_nonneg I f hs).2]
  push_cast
  rw [inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ s ≠ 0), Real.rpow_one]

private theorem cubeCongruenceCount_aux {s : ℕ} (I : ShortInterval)
    (p : ℕ) (hp : 0 < p) (v w : CubeVertex (s + 1))
    (e : Fin (s + 1)) (hev : e ∈ v) (hew : e ∉ w) :
    (((intervalCubes (s + 1) I).filter (fun c =>
      Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w))).card : ℝ) ≤
      (I.integers.card : ℝ) ^ (s + 1) * ((I.integers.card : ℝ) / p + 1) := by
  classical
  let lo := ⌊I.v⌋
  let hi := ⌊I.v + I.length⌋
  let b := (hi - lo - 1) / (p : ℤ)
  let T := (I.integers ×ˢ Fintype.piFinset (fun _ : Fin s => I.integers)) ×ˢ
    Finset.Icc (0 : ℤ) b
  let S := (intervalCubes (s + 1) I).filter (fun c =>
    Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w))
  let F (c : ℤ × (Fin (s + 1) → ℤ)) :=
    ((c.1, fun i : Fin s => c.1 + c.2 (e.succAbove i)),
      (c.1 + c.2 e - lo - 1) / (p : ℤ))
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hvx (c) (hc : c ∈ S) : c.1 ∈ I.integers := by
    simpa using (Cube.mem_intervalCubes.mp (Finset.mem_filter.mp hc).1) ∅
  have hvh (c) (hc : c ∈ S) (i : Fin (s + 1)) : c.1 + c.2 i ∈ I.integers := by
    simpa using (Cube.mem_intervalCubes.mp (Finset.mem_filter.mp hc).1) {i}
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn F
    · intro c hc
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hvx c hc, ?_⟩, ?_⟩
      · exact Fintype.mem_piFinset.mpr (fun i => hvh c hc (e.succAbove i))
      · have hy : lo < c.1 + c.2 e ∧ c.1 + c.2 e ≤ hi :=
          Finset.mem_Ioc.mp (hvh c hc e)
        exact Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hpz.le,
          Int.ediv_le_ediv hpz (by omega)⟩
    · intro c hc d hd heq
      have hx : c.1 = d.1 := congrArg (fun a => a.1.1) heq
      have hother (i : Fin (s + 1)) (hi : i ≠ e) : c.2 i = d.2 i := by
        obtain ⟨j, rfl⟩ := Fin.range_succAbove e ▸ Set.mem_compl_singleton_iff.mpr hi
        have h := congrFun (congrArg (fun a => a.1.2) heq) j
        change c.1 + c.2 (e.succAbove j) = d.1 + d.2 (e.succAbove j) at h
        omega
      have hw : position c.1 c.2 w = position d.1 d.2 w := by
        simp only [position, hx]
        rw [Finset.sum_congr rfl (fun i hi => hother i (by rintro rfl; exact hew hi))]
      have hv : position c.1 c.2 v - position d.1 d.2 v = c.2 e - d.2 e := by
        simp only [position, hx]
        rw [← Finset.sum_erase_add _ _ hev, ← Finset.sum_erase_add _ _ hev,
          Finset.sum_congr rfl (fun i hi => hother i (Finset.mem_erase.mp hi).1)]
        ring
      have hmod := (Finset.mem_filter.mp hc).2.trans
        (hw ▸ (Finset.mem_filter.mp hd).2.symm)
      have hdvd := hmod.symm.dvd
      rw [hv] at hdvd
      have hemod : (c.1 + c.2 e - lo - 1) % (p : ℤ) =
          (d.1 + d.2 e - lo - 1) % (p : ℤ) := by
        apply Int.modEq_iff_dvd.mpr
        have hh : (p : ℤ) ∣ d.2 e - c.2 e := by simpa only [Int.neg_sub, Int.dvd_neg] using (Int.dvd_neg.mpr hdvd)
        convert hh using 1
        omega
      have hquot := congrArg Prod.snd heq
      change (c.1 + c.2 e - lo - 1) / (p : ℤ) =
        (d.1 + d.2 e - lo - 1) / (p : ℤ) at hquot
      have he : c.2 e = d.2 e := by
        have h₁ := Int.emod_add_ediv_mul (c.1 + c.2 e - lo - 1) (p : ℤ)
        have h₂ := Int.emod_add_ediv_mul (d.1 + d.2 e - lo - 1) (p : ℤ)
        rw [hemod, hquot] at h₁
        omega
      exact Prod.ext hx (funext fun i => if hi : i = e then hi ▸ he else hother i hi)
  by_cases hN : 0 < I.integers.card
  · have hlohi : lo ≤ hi := by
      obtain ⟨n, hn⟩ := Finset.card_pos.mp hN
      have hn' : lo < n ∧ n ≤ hi := Finset.mem_Ioc.mp hn
      omega
    have hspan : (I.integers.card : ℤ) = hi - lo := Int.card_Ioc_of_le _ _ hlohi
    have hb : 0 ≤ b := Int.ediv_nonneg (by omega) hpz.le
    have hTb : ((Finset.Icc (0 : ℤ) b).card : ℤ) = b + 1 := by
      rw [Int.card_Icc, sub_zero, Int.toNat_of_nonneg (by omega)]
    have hb' : (b : ℝ) ≤ (I.integers.card : ℝ) / p := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < p)).2
      have hdiv := Int.ediv_mul_le (hi - lo - 1) hpz.ne'
      have hbi : b * (p : ℤ) ≤ (I.integers.card : ℤ) := by dsimp [b]; omega
      exact_mod_cast hbi
    have hTb' : ((Finset.Icc (0 : ℤ) b).card : ℝ) ≤ (I.integers.card : ℝ) / p + 1 := by
      have h := congrArg (fun x : ℤ => (x : ℝ)) hTb
      push_cast at h
      linarith
    have hcardR : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    refine hcardR.trans ?_
    simp only [T, Finset.card_product, Fintype.card_piFinset_const, Nat.cast_mul,
      Nat.cast_pow, pow_succ']
    exact mul_le_mul_of_nonneg_left hTb' (by positivity)
  · have hI : I.integers = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
      simpa [hI] using hvx c hc
    change (S.card : ℝ) ≤ _
    simp [hS, hI]

/-- Counting cubes on which two different slots agree modulo `p`. The slots
are distinct as vertices, even when their integer positions coincide. -/
theorem cubeCongruenceFraction {s : ℕ} (I : ShortInterval)
    (p : ℕ) (hp : 0 < p) (v w : CubeVertex s) (hvw : v ≠ w)
    (hI : 0 < I.integers.card) :
    (((intervalCubes s I).filter (fun c =>
      Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w))).card : ℝ) /
      (intervalCubes s I).card ≤
      ((s + 1 : ℕ) : ℝ) ^ (s + 1) * ((p : ℝ)⁻¹ + (I.integers.card : ℝ)⁻¹) := by
  classical
  cases s with
  | zero => exact (hvw (Subsingleton.elim _ _)).elim
  | succ s =>
    have horient : (∃ e ∈ v, e ∉ w) ∨ ∃ e ∈ w, e ∉ v := by
      by_contra! hc
      exact hvw (Finset.Subset.antisymm hc.1 hc.2)
    have hcnt := (Cube.intervalCube_count (s + 1) I hI).1
    have hcntR : (I.integers.card : ℝ) ^ (s + 1 + 1) ≤
        ((s + 1 + 1 : ℕ) : ℝ) ^ (s + 1 + 1) * (intervalCubes (s + 1) I).card := by
      exact_mod_cast hcnt
    have hN : (0 : ℝ) < I.integers.card := by exact_mod_cast hI
    have hCp : (0 : ℝ) < (intervalCubes (s + 1) I).card := by
      by_contra! hn
      have hz := hn.antisymm (Nat.cast_nonneg _)
      rw [hz, mul_zero] at hcntR
      exact (not_lt_of_ge hcntR) (pow_pos hN _)
    have hh : (((intervalCubes (s + 1) I).filter (fun c =>
        Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w))).card : ℝ) ≤
        (I.integers.card : ℝ) ^ (s + 1) * ((I.integers.card : ℝ) / p + 1) := by
      rcases horient with ⟨e, he, hn⟩ | ⟨e, he, hn⟩
      · exact cubeCongruenceCount_aux I p hp v w e he hn
      · have heq : (intervalCubes (s + 1) I).filter (fun c =>
            Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w)) =
          (intervalCubes (s + 1) I).filter (fun c =>
            Int.ModEq (p : ℤ) (position c.1 c.2 w) (position c.1 c.2 v)) := by
          ext c
          simp only [Finset.mem_filter]
          exact and_congr_right (fun _ => ⟨Int.ModEq.symm, Int.ModEq.symm⟩)
        rw [heq]
        exact cubeCongruenceCount_aux I p hp w v e he hn
    apply (div_le_iff₀ hCp).2
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    calc
      _ ≤ (I.integers.card : ℝ) ^ (s + 1) * ((I.integers.card : ℝ) / p + 1) := hh
      _ = (I.integers.card : ℝ) ^ (s + 1 + 1) *
          ((p : ℝ)⁻¹ + (I.integers.card : ℝ)⁻¹) := by
        rw [pow_succ]
        field_simp
        simp [pow_succ]
        ring
      _ ≤ (((s + 1 + 1 : ℕ) : ℝ) ^ (s + 1 + 1) *
          (intervalCubes (s + 1) I).card) *
          ((p : ℝ)⁻¹ + (I.integers.card : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hcntR (by positivity)
      _ = _ := by ring

private theorem previous_inv_le {ι : Type*} {l : Filter ι} {t h R : ι → ℝ}
    {old : ι → Finset ℕ} {μ : ι → ℕ → ℝ}
    (ho : PreviousPrimeBand l t h R old μ) :
    ∀ᶠ i in l, (R i)⁻¹ ≤ h i ^ (-1 / 2 : ℝ) := by
  filter_upwards [ho.1, (tendsto_order.mp ho.2.1).1 (1 / 2) (by norm_num)] with i hp hr
  have hh : 0 < h i := zero_lt_one.trans hp.1
  have hlog := (lt_div_iff₀ (Real.log_pos hp.1)).1 hr
  have hroot : h i ^ (1 / 2 : ℝ) ≤ R i := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hh _) hp.2.1).1
    rw [Real.log_rpow hh]
    linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hh.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hh _) hroot

open private inverse_X_le_inverse_P from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

theorem negligibleCubes_of_cubeBound
    (bound : LocalWeightsSpec.cubeBoundStatement.{w}) :
    LocalWeightsSpec.negligibleCubesStatement.{w} := by
  intro ι l t h P X R Z primes old ν μ useOld hs ho kind s hpos a b c B U ha hab hc hB hZ A hA
  obtain ⟨C, hC, hbound⟩ := bound l t h P X R Z primes old ν μ useOld hs ho
    kind s hpos a b c B U ha hab hc hB hZ
  obtain ⟨Kh, hKh, eh⟩ :=
    (Quant.inverse_powers_negligible l t h P hs.1 (1 / 2) (by norm_num)).1
      (A + C + 1) (by positivity)
  obtain ⟨Kp, hKp, ep⟩ :=
    (Quant.inverse_powers_negligible l t h P hs.1 1 one_pos).2
      (A + C + 1) (by positivity)
  have er : ∀ᶠ i in l, (if useOld then (R i)⁻¹ else 0) ≤ h i ^ (-1 / 2 : ℝ) := by
    cases useOld with
    | false => exact hs.1.2.1.mono fun _ hi => Real.rpow_nonneg (zero_le_one.trans hi.1.le) _
    | true => exact previous_inv_le (ho rfl)
  refine ⟨2 * Kp + (1 + c⁻¹) * Kh, by positivity, ?_⟩
  filter_upwards [hbound (1 / 2) (by norm_num), eh, ep, er, hs.1.2.1,
    hs.1.1.eventually_ge_atTop 2, inverse_X_le_inverse_P hs] with
    i hbound eh ep er hhp ht eX
  intro E V hE hsub hv
  let L := c * h i
  have hL : L⁻¹ ≤ c⁻¹ * h i ^ (-1 / 2 : ℝ) := by
    have hr : h i ^ (-1 : ℝ) ≤ h i ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hhp.1.le (by norm_num)
    rw [Real.rpow_neg_one] at hr
    dsimp [L]
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hpnon : 0 ≤ (P i)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hhp.2.le)
  rw [Real.rpow_neg_one, abs_of_nonneg hpnon] at ep
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hhp.1.le) _)] at eh
  rw [Real.rpow_neg_one] at eX
  have small_exp :
      Real.exp (t i ^ C) * Real.exp (-(t i ^ (A + C + 1))) ≤ Real.exp (-(t i ^ A)) := by
    have ht1 : 1 ≤ t i := by linarith
    have hta := Real.rpow_le_rpow_of_exponent_le ht1 (show A ≤ A + C by linarith)
    have htc := Real.rpow_le_rpow_of_exponent_le ht1 (show C ≤ A + C by linarith)
    have hn : 0 ≤ t i ^ (A + C) := Real.rpow_nonneg (by linarith) _
    rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add (by linarith : 0 < t i), Real.rpow_one]
    nlinarith only [hta, htc, hn, mul_le_mul_of_nonneg_left ht hn]
  have small_exp' : Real.exp (-(t i ^ (A + C + 1))) ≤ Real.exp (-(t i ^ A)) :=
    (le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp (by positivity))).trans small_exp
  obtain hbnd := hbound E L V hE hsub le_rfl hv
  refine hbnd.trans ?_
  have hsum : (P i)⁻¹ + (if useOld then (R i)⁻¹ else 0) + L⁻¹ ≤
      (Kp + (1 + c⁻¹) * Kh) * Real.exp (-(t i ^ (A + C + 1))) := by
    have hh := mul_le_mul_of_nonneg_left eh (inv_nonneg.mpr hc.le)
    nlinarith only [ep, er, hL, eh, hh]
  have hX : X i ^ (-1 + 1 / 2 : ℝ) ≤ Kp * Real.exp (-(t i ^ A)) := by
    rw [show (-1 + 1 / 2 : ℝ) = -1 / 2 by ring]
    exact eX.trans (ep.trans (mul_le_mul_of_nonneg_left small_exp' hKp.le))
  calc
    _ ≤ Real.exp (t i ^ C) *
        ((Kp + (1 + c⁻¹) * Kh) * Real.exp (-(t i ^ (A + C + 1)))) +
        Kp * Real.exp (-(t i ^ A)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)) hX
    _ = (Kp + (1 + c⁻¹) * Kh) *
        (Real.exp (t i ^ C) * Real.exp (-(t i ^ (A + C + 1)))) +
        Kp * Real.exp (-(t i ^ A)) := by ring
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_left small_exp
        (show 0 ≤ Kp + (1 + c⁻¹) * Kh by positivity)
      linarith only [hmul]

/-- If the divisors have disjoint prime supports, the CRT density factor is
one for every choice of offsets. Repetitions within a single divisor are
allowed. -/
theorem compatibleDensity_of_pairwise_coprime {α : Type*} (S : Finset α)
    (d : α → ℕ) (b : α → ℤ) (hd : ∀ i ∈ S, 0 < d i)
    (hc : (S : Set α).Pairwise (fun i j => Nat.Coprime (d i) (d j))) :
    CongruenceSpec.Compatible S d b ∧
      (∏ i ∈ S, (d i : ℝ)) / ((S.lcm d : ℕ) : ℝ) = 1 := by
  classical
  constructor
  · intro i hi j hj
    by_cases he : i = j
    · subst j
      exact Int.ModEq.refl _
    · rw [(hc hi hj he).gcd_eq_one]
      simp [Int.ModEq]
  · have hprod : S.lcm d = ∏ i ∈ S, d i := Finset.lcm_eq_prod hc
    have hpos : (0 : ℝ) < ∏ i ∈ S, (d i : ℝ) :=
      Finset.prod_pos fun i hi => by exact_mod_cast hd i hi
    rw [hprod, Nat.cast_prod, div_self hpos.ne']

/-- The mean CRT density of a tuple of divisors sharing a prime across two
different vertices gains the corresponding congruence proportion. -/
theorem sharedPrime_cubeDensity_le {s : ℕ} (I : ShortInterval)
    (S : Finset (CubeVertex s)) (d : CubeVertex s → ℕ) (p : ℕ)
    (hp : 0 < p) (hI : 0 < I.integers.card)
    (v w : CubeVertex s) (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w)
    (hpv : p ∣ d v) (hpw : p ∣ d w) : by
    classical
    exact (∑ c ∈ intervalCubes s I,
      if CongruenceSpec.Compatible S d (fun j => position c.1 c.2 j) then
        (∏ j ∈ S, (d j : ℝ)) / ((S.lcm d : ℕ) : ℝ)
      else 0) / ((intervalCubes s I).card : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) ^ (s + 1) * ((p : ℝ)⁻¹ + (I.integers.card : ℝ)⁻¹) *
        ((∏ j ∈ S, (d j : ℝ)) / ((S.lcm d : ℕ) : ℝ)) := by
  classical
  let C := intervalCubes s I
  let r := (∏ j ∈ S, (d j : ℝ)) / ((S.lcm d : ℕ) : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmod (c : ℤ × (Fin s → ℤ))
      (h : CongruenceSpec.Compatible S d (fun j => position c.1 c.2 j)) :
      Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w) := by
    apply Int.ModEq.of_dvd _ (h v hv w hw)
    exact_mod_cast Nat.dvd_gcd hpv hpw
  change (∑ c ∈ C, if CongruenceSpec.Compatible S d (fun j => position c.1 c.2 j)
    then r else 0) / (C.card : ℝ) ≤ _ * r
  calc
    _ ≤ (∑ c ∈ C, if Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w)
        then r else 0) / (C.card : ℝ) := by
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
      intro c _
      by_cases h : CongruenceSpec.Compatible S d (fun j => position c.1 c.2 j)
      · simp [h, hmod c h]
      · simp only [h, ite_false]
        exact ite_nonneg hr le_rfl
    _ = (((C.filter (fun c =>
        Int.ModEq (p : ℤ) (position c.1 c.2 v) (position c.1 c.2 w))).card : ℝ) /
        (C.card : ℝ)) * r := by
      rw [← Finset.sum_filter]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (cubeCongruenceFraction I p hp v w hvw hI) hr

/-- Centering the weight cancels the unit contribution of every mixed moment
when the finite averaging law has total mass one. -/
theorem centeredProduct_bound {α β : Type*} (S : Finset α) (T : Finset β)
    (f : β → α → ℝ) (mass : β → ℝ) (δ : ℝ) (hS : S.Nonempty)
    (hδ : ∀ U ⊆ S, |(∑ x ∈ T, mass x * ∏ i ∈ U, f x i) - 1| ≤ δ) :
    |∑ x ∈ T, mass x * ∏ i ∈ S, (f x i - 1)| ≤ (2 : ℝ) ^ S.card * δ := by
  classical
  let sign (U : Finset α) : ℝ := (-1) ^ U.card
  have hexpand (x : β) :
      (∏ i ∈ S, (f x i - 1)) = ∑ U ∈ S.powerset, sign U * ∏ i ∈ sdiff S U, f x i := by
    rw [Finset.prod_sub]
    simp [sign, mul_comm]
  have hsign : ∑ U ∈ S.powerset, sign U = 0 := by
    have h := (Finset.prod_sub (fun _ : α => (1 : ℝ)) (fun _ => 1) S)
    simpa [sign, Finset.card_ne_zero.mpr hS] using h.symm
  have hcenter :
      (∑ x ∈ T, mass x * ∏ i ∈ S, (f x i - 1)) =
        ∑ U ∈ S.powerset, sign U * ((∑ x ∈ T, mass x * ∏ i ∈ sdiff S U, f x i) - 1) := by
    simp only [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum, hsign, sub_zero]
    apply Finset.sum_congr rfl
    intro U _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hcenter]
  calc
    _ ≤ ∑ U ∈ S.powerset, |sign U * ((∑ x ∈ T, mass x * ∏ i ∈ sdiff S U, f x i) - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ S.powerset, δ := by
      apply Finset.sum_le_sum
      intro U _
      simpa [sign, abs_mul] using hδ (sdiff S U) Finset.sdiff_subset
    _ = _ := by simp [Finset.card_powerset]

private def repeatFactor (seen : Finset ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => (if p ∈ seen then p else 1) * repeatFactor (insert p seen) ps

private theorem prod_labels_eq_repeatFactor (seen : Finset ℕ) (ps : List ℕ) :
    (∏ p ∈ seen, p) * ps.prod =
      (∏ p ∈ seen ∪ ps.toFinset, p) * repeatFactor seen ps := by
  induction ps generalizing seen with
  | nil => simp [repeatFactor]
  | cons p ps ih =>
    have hs : seen ∪ (p :: ps).toFinset = insert p seen ∪ ps.toFinset := by
      ext q
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hs, repeatFactor, List.prod_cons]
    rw [← mul_assoc (∏ p ∈ insert p seen ∪ ps.toFinset, p), mul_comm (∏ p ∈ insert p seen ∪ ps.toFinset, p), mul_assoc, ← ih]
    by_cases hp : p ∈ seen
    · rw [ite_eq_left hp, Finset.insert_eq_of_mem hp]
      ring
    · rw [ite_eq_right hp, one_mul, Finset.prod_insert hp]
      ring

/-- A successive draw costs an extra factor of its label only if that label
was already seen. The expected cost is bounded by one plus the number of
previous labels times the uniform bound for probability times label. -/
private theorem sum_repeatLabel_le (seen choices : Finset ℕ) (ν : ℕ → ℝ)
    (hν : IsProbabilityWeight choices ν) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ p ∈ choices, ν p * p ≤ A) :
    ∑ p ∈ choices, ν p * (if p ∈ seen then (p : ℝ) else 1) ≤
      1 + seen.card * A := by
  classical
  calc
    _ ≤ ∑ p ∈ choices, (ν p + if p ∈ seen then A else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with hh
      · linarith [hb p hp, hν.1 p hp]
      · simp
    _ = 1 + ((choices.filter fun p => p ∈ seen).card : ℝ) * A := by
      rw [Finset.sum_add_distrib, hν.2, ← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast Finset.card_le_card
        (fun p hp => (Finset.mem_filter.mp hp).2 :
          choices.filter (fun p => p ∈ seen) ⊆ seen)

private theorem sum_piFinset_cons {n : ℕ} (choices : Fin (n + 1) → Finset ℕ)
    (f : (Fin (n + 1) → ℕ) → ℝ) :
    (∑ a ∈ Fintype.piFinset choices, f a) =
      ∑ p ∈ choices 0, ∑ b ∈ Fintype.piFinset (Fin.tail choices), f (Fin.cons p b) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
  have hset : (choices 0 ×ˢ Fintype.piFinset (Fin.tail choices)).map e.toEmbedding =
      Fintype.piFinset choices := by
    ext a
    constructor
    · intro ha
      obtain ⟨⟨p, b⟩, h, rfl⟩ := Finset.mem_map.mp ha
      rw [Fin.mem_piFinset_iff_zero_tail]
      exact Finset.mem_product.mp h
    · intro ha
      refine Finset.mem_map.mpr ⟨(a 0, Fin.tail a), ?_, Fin.cons_self_tail a⟩
      exact Finset.mem_product.mpr (Fin.mem_piFinset_iff_zero_tail.mp ha)
  rw [← hset, Finset.sum_map, Finset.sum_product]
  rfl

/-- A bound for all equality patterns at once. It controls the product of
the duplicate-prime factors under independent, possibly different laws. -/
private theorem repeatFactor_average_le {n : ℕ} (choices : Fin n → Finset ℕ)
    (ν : Fin n → ℕ → ℝ) (hν : ∀ i, IsProbabilityWeight (choices i) (ν i))
    (K : ℕ) (seen : Finset ℕ) (hs : seen.card + n ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ i p, p ∈ choices i → ν i p * p ≤ A) :
    ∑ a ∈ Fintype.piFinset choices, (∏ i, ν i (a i)) *
      (repeatFactor seen (List.ofFn a) : ℝ) ≤ (1 + K * A) ^ n := by
  classical
  induction n generalizing seen with
  | zero =>
    simp [repeatFactor]
  | succ n ih =>
    rw [sum_piFinset_cons, pow_succ']
    calc
      _ = ∑ p ∈ choices 0, (ν 0 p * (if p ∈ seen then (p : ℝ) else 1)) *
          (∑ b ∈ Fintype.piFinset (Fin.tail choices), (∏ i, ν i.succ (b i)) *
            (repeatFactor (insert p seen) (List.ofFn b) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [Fin.prod_univ_succ, List.ofFn_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, repeatFactor, Nat.cast_mul, Nat.cast_ite, Nat.cast_one]
        ring
      _ ≤ ∑ p ∈ choices 0, (ν 0 p * (if p ∈ seen then (p : ℝ) else 1)) *
          (1 + K * A) ^ n := by
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((hν 0).1 p hp)
          (ite_nonneg (Nat.cast_nonneg _) zero_le_one))
        exact ih (Fin.tail choices) (fun i => ν i.succ) (fun i => hν i.succ) (insert p seen)
          (by have := Finset.card_insert_le p seen; omega) (fun i => hb i.succ)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (sum_repeatLabel_le seen (choices 0) (ν 0) (hν 0) A hA (hb 0)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_right (show (seen.card : ℝ) ≤ K by exact_mod_cast (show seen.card ≤ K by omega)) hA) _)

private def vertexDivisor {n : ℕ} {α : Type*} [DecidableEq α]
    (vertex : Fin n → α) (a : Fin n → ℕ) (j : α) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i => vertex i = j), a i

private theorem label_dvd_vertexDivisor {n : ℕ} {α : Type*} [DecidableEq α]
    (vertex : Fin n → α) (a : Fin n → ℕ) (i : Fin n) :
    a i ∣ vertexDivisor vertex a (vertex i) :=
  Finset.dvd_prod_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

private theorem vertexDivisor_pos {n : ℕ} {α : Type*} [DecidableEq α]
    (vertex : Fin n → α) (a : Fin n → ℕ) (ha : ∀ i, a i = 1 ∨ (a i).Prime)
    (j : α) : 0 < vertexDivisor vertex a j :=
  Finset.prod_pos fun i _ => (ha i).elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos

private theorem vertexDivisor_ratio_le {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset α) (vertex : Fin n → α) (hv : ∀ i, vertex i ∈ S)
    (a : Fin n → ℕ) (ha : ∀ i, a i = 1 ∨ (a i).Prime) :
    (∏ j ∈ S, (vertexDivisor vertex a j : ℝ)) /
      ((S.lcm (vertexDivisor vertex a) : ℕ) : ℝ) ≤
      (repeatFactor ∅ (List.ofFn a) : ℝ) := by
  classical
  let T := (List.ofFn a).toFinset
  have hprod : (∏ j ∈ S, vertexDivisor vertex a j) = ∏ i, a i :=
    Finset.prod_fiberwise_of_maps_to (fun i _ => hv i) a
  have hrep : (∏ i, a i) = (∏ q ∈ T, q) * repeatFactor ∅ (List.ofFn a) := by
    simpa [T, List.prod_ofFn] using prod_labels_eq_repeatFactor ∅ (List.ofFn a)
  have hT (q : ℕ) (hq : q ∈ T) : ∃ i, a i = q :=
    List.mem_ofFn.mp (List.mem_toFinset.mp hq)
  have hdvd : (∏ q ∈ T, q) ∣ S.lcm (vertexDivisor vertex a) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      obtain ⟨i, rfl⟩ := hT p hp
      obtain ⟨j, rfl⟩ := hT q hq
      apply Nat.coprime_iff_isRelPrime.mp
      rcases ha i with hi | hi
      · simp [hi]
      rcases ha j with hj | hj
      · simp [hj]
      exact (Nat.coprime_primes hi hj).mpr hne
    · intro q hq
      obtain ⟨i, rfl⟩ := hT q hq
      exact (label_dvd_vertexDivisor vertex a i).trans (Finset.dvd_lcm (hv i))
  have hM : 0 < S.lcm (vertexDivisor vertex a) := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨j, _, hj⟩ := Finset.lcm_eq_zero_iff.mp hz
    exact (vertexDivisor_pos vertex a ha j).ne' hj
  have hle := Nat.le_of_dvd hM hdvd
  rw [← Nat.cast_prod, hprod, hrep, Nat.cast_mul]
  exact (div_le_iff₀ (by exact_mod_cast hM)).mpr
    (by
      rw [mul_comm (repeatFactor ∅ (List.ofFn a) : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _))

private theorem sharedPrime_of_not_pairwise_coprime {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset α) (vertex : Fin n → α) (a : Fin n → ℕ)
    (ha : ∀ i, a i = 1 ∨ (a i).Prime)
    (h : ¬(S : Set α).Pairwise (fun v w =>
      Nat.Coprime (vertexDivisor vertex a v) (vertexDivisor vertex a w))) :
    ∃ i j : Fin n, vertex i ∈ S ∧ vertex j ∈ S ∧ vertex i ≠ vertex j ∧ a i = a j ∧
      (a i).Prime := by
  classical
  simp only [Set.Pairwise, not_forall] at h
  obtain ⟨v, hv, w, hw, hvw, h⟩ := h
  obtain ⟨p, hp, hpv, hpw⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨i, hi, hpi⟩ := ((Nat.Prime.prime hp).dvd_finsetProd_iff a).mp hpv
  obtain ⟨j, hj, hpj⟩ := ((Nat.Prime.prime hp).dvd_finsetProd_iff a).mp hpw
  have hiv := (Finset.mem_filter.mp hi).2
  have hjw := (Finset.mem_filter.mp hj).2
  have hpN : p.Prime := hp
  have hi' : a i = p := (ha i).elim (fun he => (hpN.not_dvd_one (he ▸ hpi)).elim)
    (fun hprime => (Nat.prime_dvd_prime_iff_eq hpN hprime).mp hpi |>.symm)
  have hj' : a j = p := (ha j).elim (fun he => (hpN.not_dvd_one (he ▸ hpj)).elim)
    (fun hprime => (Nat.prime_dvd_prime_iff_eq hpN hprime).mp hpj |>.symm)
  exact ⟨i, j, hiv ▸ hv, hjw ▸ hw, fun he => hvw (hiv.symm.trans (he.trans hjw)),
    hi'.trans hj'.symm, hi'.symm ▸ hpN⟩

private theorem dvd_repeatFactor (seen : Finset ℕ) (ps : List ℕ) (p : ℕ)
    (h : (p ∈ seen ∧ p ∈ ps) ∨ 1 < ps.count p) : p ∣ repeatFactor seen ps := by
  induction ps generalizing seen with
  | nil => simp at h
  | cons q qs ih =>
    by_cases he : q = p
    · subst q
      by_cases hs : p ∈ seen
      · exact dvd_mul_of_dvd_left (by simp [hs]) _
      · have hq : p ∈ qs := by
          rcases h with ⟨hh, _⟩ | hh
          · exact (hs hh).elim
          · rw [List.count_cons_self] at hh
            exact List.count_pos_iff.mp (by omega)
        have hd := ih (insert p seen) (Or.inl ⟨Finset.mem_insert_self _ _, hq⟩)
        exact dvd_mul_of_dvd_right hd _
    · have hh : (p ∈ insert q seen ∧ p ∈ qs) ∨ 1 < qs.count p := by
        simpa [List.count_cons_of_ne he, he, Ne.symm he] using h
      exact dvd_mul_of_dvd_right (ih (insert q seen) hh) _

private theorem count_ofFn_gt_one {n : ℕ} (a : Fin n → ℕ) (p : ℕ)
    (i j : Fin n) (hij : i ≠ j) (hi : a i = p) (hj : a j = p) :
    1 < (List.ofFn a).count p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun i' => ?_) i hij hi
    · refine Fin.cases ?_ (fun j' => ?_) j hj
      · exact fun _ hh _ => (hh rfl).elim
      · intro hj' _ hi'
        change 1 < (a 0 :: List.ofFn (Fin.tail a)).count p
        rw [hi', List.count_cons_self]
        have hc : p ∈ List.ofFn (Fin.tail a) := List.mem_ofFn.mpr ⟨j', hj'⟩
        have := List.count_pos_iff.mpr hc
        omega
    · refine Fin.cases ?_ (fun j' => ?_) j hj
      · intro hj' _ hi'
        change 1 < (a 0 :: List.ofFn (Fin.tail a)).count p
        rw [hj', List.count_cons_self]
        have hc : p ∈ List.ofFn (Fin.tail a) := List.mem_ofFn.mpr ⟨i', hi'⟩
        have := List.count_pos_iff.mpr hc
        omega
      · intro hj' hne hi'
        have h := ih (Fin.tail a) i' j' (fun e => hne (congrArg Fin.succ e)) hi' hj'
        exact h.trans_le List.count_le_count_cons

private theorem repeatFactor_pos (seen : Finset ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) : 0 < repeatFactor seen ps := by
  induction ps generalizing seen with
  | nil => exact Nat.one_pos
  | cons p ps ih =>
    apply Nat.mul_pos
    · exact ite_pos (hp p (List.mem_cons_self ..)) Nat.one_pos
    · exact ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))

private def cubeDensity {s : ℕ} (I : ShortInterval)
    (S : Finset (CubeVertex s)) (d : CubeVertex s → ℕ) : ℝ := by
  classical
  exact
    (∑ c ∈ intervalCubes s I,
      if CongruenceSpec.Compatible S d (fun j => position c.1 c.2 j) then
        (∏ j ∈ S, (d j : ℝ)) / ((S.lcm d : ℕ) : ℝ)
      else 0) / ((intervalCubes s I).card : ℝ)

/-- The normalized CRT main terms for any subset of cube vertices, averaged
over independent prime labels. A unit label represents an inactive draw. -/
theorem mean_cubeDensity_sub_one_le {s n : ℕ} (I : ShortInterval) (hI : 0 < I.integers.card)
    (S : Finset (CubeVertex s)) (vertex : Fin n → CubeVertex s) (hv : ∀ i, vertex i ∈ S)
    (choices : Fin n → Finset ℕ) (ν : Fin n → ℕ → ℝ)
    (hν : ∀ i, IsProbabilityWeight (choices i) (ν i)) (A M : ℝ)
    (hA : 0 ≤ A) (hM : 0 < M)
    (hb : ∀ i p, p ∈ choices i → ν i p * p ≤ A)
    (hp : ∀ i p, p ∈ choices i → p = 1 ∨ (p.Prime ∧ M ≤ p)) :
    |(∑ a ∈ Fintype.piFinset choices, (∏ i, ν i (a i)) *
      cubeDensity I S (vertexDivisor vertex a)) - 1| ≤
      (((s + 1 : ℕ) : ℝ) ^ (s + 1) *
        (M⁻¹ + (I.integers.card : ℝ)⁻¹) + M⁻¹) * (1 + n * A) ^ n := by
  classical
  let U := Fintype.piFinset choices
  let mass (a : Fin n → ℕ) := ∏ i, ν i (a i)
  let d (a : Fin n → ℕ) := vertexDivisor vertex a
  let R := ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + (I.integers.card : ℝ)⁻¹)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hmass (a : Fin n → ℕ) (ha : a ∈ U) : 0 ≤ mass a :=
    Finset.prod_nonneg fun i _ => (hν i).1 _ (Fintype.mem_piFinset.mp ha i)
  have hone : ∑ a ∈ U, mass a = 1 := by
    dsimp [U, mass]
    rw [← Finset.prod_univ_sum]
    simp only [(hν _).2, Finset.prod_const_one]
  have hbound (a : Fin n → ℕ) (ha : a ∈ U) :
      |cubeDensity I S (d a) - 1| ≤ (R + M⁻¹) * (repeatFactor ∅ (List.ofFn a) : ℝ) := by
    have hprime (i : Fin n) : a i = 1 ∨ (a i).Prime :=
      (hp i _ (Fintype.mem_piFinset.mp ha i)).imp_right And.left
    have hpos := vertexDivisor_pos vertex a hprime
    have hratio := vertexDivisor_ratio_le S vertex hv a hprime
    by_cases hc : (S : Set (CubeVertex s)).Pairwise (fun v w => Nat.Coprime (d a v) (d a w))
    · have hcubes : (intervalCubes s I).Nonempty := by
        have hi := (Cube.intervalCube_count s I hI).1
        by_contra! hn
        rw [hn, Finset.card_empty, mul_zero] at hi
        exact (not_lt_of_ge hi) (Nat.pow_pos hI)
      unfold cubeDensity
      simp_rw [(compatibleDensity_of_pairwise_coprime S (d a) _ (fun j _ => hpos j) hc).1,
        ite_true, (compatibleDensity_of_pairwise_coprime S (d a) (fun _ => 0)
          (fun j _ => hpos j) hc).2]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self (by exact_mod_cast hcubes.card_ne_zero),
        sub_self, abs_zero]
      positivity
    · obtain ⟨i, j, hvi, hvj, hij, he, hpi⟩ :=
        sharedPrime_of_not_pairwise_coprime S vertex a hprime hc
      have hpM := (hp i _ (Fintype.mem_piFinset.mp ha i)).resolve_left hpi.ne_one
      have hinv : (a i : ℝ)⁻¹ ≤ M⁻¹ := inv_anti₀ hM hpM.2
      have hrep : (a i : ℝ) ≤ (repeatFactor ∅ (List.ofFn a) : ℝ) := by
        have hdiv := dvd_repeatFactor ∅ (List.ofFn a) (a i) (Or.inr
          (count_ofFn_gt_one a (a i) i j (fun h => hij (congrArg vertex h)) rfl he.symm))
        have hr := repeatFactor_pos ∅ (List.ofFn a) (fun q hq => by
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
          exact (hprime k).elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos)
        exact_mod_cast Nat.le_of_dvd hr hdiv
      have hratioN : 0 ≤ (∏ k ∈ S, (d a k : ℝ)) / ((S.lcm (d a) : ℕ) : ℝ) := by positivity
      have hDensity := sharedPrime_cubeDensity_le I S (d a) (a i) hpi.pos hI
        (vertex i) (vertex j) hvi hvj hij (label_dvd_vertexDivisor vertex a i)
        (he ▸ label_dvd_vertexDivisor vertex a j)
      have hDensity' : cubeDensity I S (d a) ≤ R * (repeatFactor ∅ (List.ofFn a) : ℝ) :=
        hDensity.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (add_le_add_left hinv _) (by positivity))
          hratio hratioN hR)
      have hDensity0 : 0 ≤ cubeDensity I S (d a) := by
        unfold cubeDensity
        exact div_nonneg (Finset.sum_nonneg fun _ _ => ite_nonneg hratioN le_rfl)
          (Nat.cast_nonneg _)
      have hMrep : 1 ≤ M⁻¹ * (repeatFactor ∅ (List.ofFn a) : ℝ) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hM, one_mul]
        exact hpM.2.trans hrep
      rw [add_mul]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hDensity0, abs_one]
        exact add_le_add hDensity' hMrep)
  change |(∑ a ∈ U, mass a * cubeDensity I S (d a)) - 1| ≤ _
  conv_lhs => rw [← hone, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ U, |mass a * cubeDensity I S (d a) - mass a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ U, (R + M⁻¹) * (mass a * (repeatFactor ∅ (List.ofFn a) : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← mul_sub_one, abs_mul, abs_of_nonneg (hmass a ha)]
      calc
        _ ≤ mass a * ((R + M⁻¹) * (repeatFactor ∅ (List.ofFn a) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbound a ha) (hmass a ha)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (repeatFactor_average_le choices ν hν n ∅ (by simp) A hA hb)
        (add_nonneg hR (inv_nonneg.mpr hM.le))

private def meanDivisorProduct {s n : ℕ} (I J : ShortInterval) (S : Finset (CubeVertex s))
    (vertex : Fin n → CubeVertex s) (choices : Fin n → Finset ℕ) (ν : Fin n → ℕ → ℝ) : ℝ :=
  ∑ c ∈ intervalCubes s I, ∑ a ∈ Fintype.piFinset choices, (∏ i, ν i (a i)) *
    ((∑ k ∈ J.integers, CongruenceSpec.divisorWeight S (vertexDivisor vertex a)
        (fun ω => position c.1 c.2 ω) k) / J.length) / ((intervalCubes s I).card : ℝ)

/-- Arithmetic mixed moment estimate before taking real location windows. The
integer sampling interval can begin anywhere. -/
theorem meanDivisorProduct_sub_one_le {s n : ℕ} (I J : ShortInterval)
    (hI : 0 < I.integers.card) (hJ : 0 < J.length)
    (S : Finset (CubeVertex s)) (vertex : Fin n → CubeVertex s) (hv : ∀ i, vertex i ∈ S)
    (choices : Fin n → Finset ℕ) (ν : Fin n → ℕ → ℝ)
    (hν : ∀ i, IsProbabilityWeight (choices i) (ν i)) (A M B : ℝ)
    (hA : 0 ≤ A) (hM : 0 < M) (_hB : 0 ≤ B)
    (hb : ∀ i p, p ∈ choices i → ν i p * p ≤ A)
    (hp : ∀ i p, p ∈ choices i → p = 1 ∨ (p.Prime ∧ M ≤ p))
    (hpB : ∀ i p, p ∈ choices i → (p : ℝ) ≤ B) :
    |meanDivisorProduct I J S vertex choices ν - 1| ≤
      (((s + 1 : ℕ) : ℝ) ^ (s + 1) *
        (M⁻¹ + (I.integers.card : ℝ)⁻¹) + M⁻¹) * (1 + n * A) ^ n +
        B ^ n / J.length := by
  classical
  let C := intervalCubes s I
  let U := Fintype.piFinset choices
  let mass (a : Fin n → ℕ) := ∏ i, ν i (a i)
  let d (a : Fin n → ℕ) := vertexDivisor vertex a
  let F (c : ℤ × (Fin s → ℤ)) (a : Fin n → ℕ) :=
    (∑ k ∈ J.integers, CongruenceSpec.divisorWeight S (d a)
      (fun ω => position c.1 c.2 ω) k) / J.length
  let G (c : ℤ × (Fin s → ℤ)) (a : Fin n → ℕ) :=
    if CongruenceSpec.Compatible S (d a) (fun ω => position c.1 c.2 ω) then
      (∏ j ∈ S, (d a j : ℝ)) / ((S.lcm (d a) : ℕ) : ℝ)
    else 0
  have hC : (0 : ℝ) < C.card := by
    have hcnt := (Cube.intervalCube_count s I hI).1
    have h := Nat.pow_pos (n := s + 1) hI
    exact_mod_cast (show 0 < C.card by
      by_contra! h0
      have hz : C.card = 0 := Nat.eq_zero_of_le_zero h0
      change I.integers.card ^ (s + 1) ≤ (s + 1) ^ (s + 1) * C.card at hcnt
      rw [hz, mul_zero] at hcnt
      omega)
  have hmass (a : Fin n → ℕ) (ha : a ∈ U) : 0 ≤ mass a :=
    Finset.prod_nonneg fun i _ => (hν i).1 _ (Fintype.mem_piFinset.mp ha i)
  have hone : ∑ a ∈ U, mass a = 1 := by
    dsimp [U, mass]
    rw [← Finset.prod_univ_sum]
    simp only [(hν _).2, Finset.prod_const_one]
  have hFG (c : ℤ × (Fin s → ℤ)) (a : Fin n → ℕ) (ha : a ∈ U) :
      |F c a - G c a| ≤ B ^ n / J.length := by
    have hprime (i : Fin n) : a i = 1 ∨ (a i).Prime :=
      (hp i _ (Fintype.mem_piFinset.mp ha i)).imp_right And.left
    have hpos := vertexDivisor_pos vertex a hprime
    have he : |F c a - G c a| ≤ (∏ j ∈ S, (d a j : ℝ)) / J.length :=
      Congruences.divisorMean S (d a) (fun ω => position c.1 c.2 ω) J
        (fun j _ => hpos j) hJ
    apply he.trans (div_le_div_of_nonneg_right ?_ hJ.le)
    have hprod : (∏ j ∈ S, d a j) = ∏ i, a i :=
      Finset.prod_fiberwise_of_maps_to (fun i _ => hv i) a
    rw [← Nat.cast_prod, hprod, Nat.cast_prod]
    calc
      _ ≤ ∏ _i : Fin n, B := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun i _ => hpB i _ (Fintype.mem_piFinset.mp ha i))
      _ = _ := by simp
  let g := ∑ a ∈ U, mass a * cubeDensity I S (d a)
  have hdiff : |meanDivisorProduct I J S vertex choices ν - g| ≤ B ^ n / J.length := by
    have hG : g = ∑ c ∈ C, ∑ a ∈ U, mass a * G c a / (C.card : ℝ) := by
      simp only [g, cubeDensity, Finset.sum_div, Finset.mul_sum, mul_div_assoc, C, G]
      rw [Finset.sum_comm]
    change |(∑ c ∈ C, ∑ a ∈ U, mass a * F c a / (C.card : ℝ)) - g| ≤ _
    rw [hG, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← sub_div, ← mul_sub]
    calc
      _ ≤ ∑ c ∈ C, |∑ a ∈ U, mass a * (F c a - G c a) / (C.card : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ C, (B ^ n / J.length) / (C.card : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        rw [← Finset.sum_div, abs_div, abs_of_pos hC]
        apply div_le_div_of_nonneg_right _ hC.le
        calc
          _ ≤ ∑ a ∈ U, |mass a * (F c a - G c a)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a ∈ U, mass a * (B ^ n / J.length) := by
            apply Finset.sum_le_sum
            intro a ha
            rw [abs_mul, abs_of_nonneg (hmass a ha)]
            exact mul_le_mul_of_nonneg_left (hFG c a ha) (hmass a ha)
          _ = _ := by rw [← Finset.sum_mul, hone, one_mul]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hC.ne']
  have hg : |g - 1| ≤ _ := mean_cubeDensity_sub_one_le I hI S vertex hv choices ν hν A M hA hM hb hp
  calc
    _ = |(meanDivisorProduct I J S vertex choices ν - g) + (g - 1)| := by ring_nf
    _ ≤ |meanDivisorProduct I J S vertex choices ν - g| + |g - 1| := abs_add_le _ _
    _ ≤ _ := by linarith only [hdiff, hg]

private theorem meanDivisorProduct_eq {s m : ℕ} (I J : ShortInterval)
    (S : Finset (CubeVertex s))
    (choices : Fin m → Finset ℕ) (ν : Fin m → ℕ → ℝ) (D : ℤ → ℝ)
    (hD : ∀ x : ℤ, 0 ≤ x → D x =
      ∑ a ∈ Fintype.piFinset choices, (∏ i, ν i (a i)) *
        (if ((∏ i, a i : ℕ) : ℤ) ∣ x then ((∏ i, a i : ℕ) : ℝ) else 0))
    (hpos : ∀ c ∈ intervalCubes s I, ∀ k ∈ J.integers, ∀ ω ∈ S,
      0 ≤ k + position c.1 c.2 ω) :
    let e := Fintype.equivFin (S × Fin m)
    let vertex := fun i => (e.symm i).1.val
    let choices' := fun i => choices (e.symm i).2
    let ν' := fun i => ν (e.symm i).2
    meanDivisorProduct I J S vertex choices' ν' =
      (∑ c ∈ intervalCubes s I, ∑ k ∈ J.integers,
        ∏ ω ∈ S, D (k + position c.1 c.2 ω)) / J.length /
          ((intervalCubes s I).card : ℝ) := by
  classical
  dsimp only
  let e := Fintype.equivFin (S × Fin m)
  let vertex := fun i => (e.symm i).1.val
  let choices' := fun i => choices (e.symm i).2
  let ν' := fun i => ν (e.symm i).2
  let C := intervalCubes s I
  let U := Fintype.piFinset choices'
  let mass (a : Fin (Fintype.card (S × Fin m)) → ℕ) := ∏ i, ν' i (a i)
  let mass₀ (a : Fin m → ℕ) := ∏ i, ν i (a i)
  let U₀ := Fintype.piFinset choices
  let d (a : Fin (Fintype.card (S × Fin m)) → ℕ) := vertexDivisor vertex a
  have hd (a : Fin (Fintype.card (S × Fin m)) → ℕ) (v : S) :
      d a v = ∏ j : Fin m, a (e (v, j)) := by
    symm
    unfold d vertexDivisor
    apply Finset.prod_bij (fun i _ => e (v, i))
    · intro i _
      simp [vertex]
    · intro i _ j _ h
      exact congrArg Prod.snd (e.injective h)
    · intro i hi
      have hi' : (e.symm i).1 = v := Subtype.ext (Finset.mem_filter.mp hi).2
      exact ⟨(e.symm i).2, Finset.mem_univ _, by
        rw [← hi', Prod.mk.eta, e.apply_symm_apply]⟩
    · simp
  have hm (a : Fin (Fintype.card (S × Fin m)) → ℕ) :
      mass a = ∏ v : S, mass₀ (fun j => a (e (v, j))) := by
    unfold mass mass₀
    rw [← Fintype.prod_prod_type']
    simpa [ν'] using e.symm.prod_comp (fun j => ν j.2 (a (e j)))
  have hp (c : ℤ × (Fin s → ℤ)) (hc : c ∈ C) (k : ℤ) (hk : k ∈ J.integers) :
      (∑ a ∈ U, mass a * CongruenceSpec.divisorWeight S (d a)
        (fun ω => position c.1 c.2 ω) k) =
        ∏ ω ∈ S, D (k + position c.1 c.2 ω) := by
    rw [← Finset.prod_coe_sort S (fun ω => D (k + position c.1 c.2 ω))]
    let f (v : S) (a : Fin m → ℕ) : ℝ :=
      mass₀ a * (if ((∏ i, a i : ℕ) : ℤ) ∣ k + position c.1 c.2 v.val
        then ((∏ i, a i : ℕ) : ℝ) else 0)
    have he : (∏ v : S, D (k + position c.1 c.2 v.val)) = ∏ v : S, ∑ a ∈ U₀, f v a := by
      apply Finset.prod_congr rfl
      intro v _
      exact hD _ (hpos c hc k hk v v.property)
    rw [he, Finset.prod_univ_sum]
    let e' : (Fin (Fintype.card (S × Fin m)) → ℕ) ≃ (S → Fin m → ℕ) :=
      (Equiv.arrowCongr e.symm (Equiv.refl ℕ)).trans (Equiv.curry S (Fin m) ℕ)
    apply Finset.sum_equiv e'
    · intro a
      simp only [U, U₀, Fintype.mem_piFinset]
      change (∀ i, a i ∈ choices (e.symm i).2) ↔ ∀ v j, a (e (v, j)) ∈ choices j
      exact ⟨fun h v j => by simpa using h (e (v, j)),
        fun h i => by simpa only [Prod.mk.eta, e.apply_symm_apply] using h (e.symm i).1 (e.symm i).2⟩
    · intro a _
      rw [hm, CongruenceSpec.divisorWeight,
        ← Finset.prod_coe_sort S (fun v => if ((d a v : ℕ) : ℤ) ∣ k + position c.1 c.2 v
          then (d a v : ℝ) else 0)]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      change _ = f v (fun j => a (e (v, j)))
      simp [f, hd]
  change (∑ c ∈ C, ∑ a ∈ U, mass a *
      ((∑ k ∈ J.integers, CongruenceSpec.divisorWeight S (d a)
        (fun ω => position c.1 c.2 ω) k) / J.length) / (C.card : ℝ)) = _
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c hc
  simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k hk => hp c hc k hk)

/-- Centered cube mean from independent divisor draws at the vertices. Here
the integer starting coordinate is averaged over an arbitrary long interval. -/
theorem centeredCube_integerLocations_bound {s m : ℕ} (I J : ShortInterval)
    (hI : 0 < I.integers.card) (hJ : 0 < J.length)
    (choices : Fin m → Finset ℕ) (ν : Fin m → ℕ → ℝ) (D : ℤ → ℝ)
    (hD : ∀ x : ℤ, 0 ≤ x → D x =
      ∑ a ∈ Fintype.piFinset choices, (∏ i, ν i (a i)) *
        (if ((∏ i, a i : ℕ) : ℤ) ∣ x then ((∏ i, a i : ℕ) : ℝ) else 0))
    (hpos : ∀ c ∈ intervalCubes s I, ∀ k ∈ J.integers, ∀ ω : CubeVertex s,
      0 ≤ k + position c.1 c.2 ω)
    (hν : ∀ i, IsProbabilityWeight (choices i) (ν i)) (A M B : ℝ)
    (hA : 0 ≤ A) (hM : 0 < M) (hB : 1 ≤ B)
    (hb : ∀ i p, p ∈ choices i → ν i p * p ≤ A)
    (hp : ∀ i p, p ∈ choices i → p = 1 ∨ (p.Prime ∧ M ≤ p))
    (hpB : ∀ i p, p ∈ choices i → (p : ℝ) ≤ B) :
    let n := Fintype.card (CubeVertex s) * m
    |(∑ c ∈ intervalCubes s I, ∑ k ∈ J.integers,
        ∏ ω : CubeVertex s, (D (k + position c.1 c.2 ω) - 1)) / J.length /
          ((intervalCubes s I).card : ℝ)| ≤
      (2 : ℝ) ^ Fintype.card (CubeVertex s) *
        ((((s + 1 : ℕ) : ℝ) ^ (s + 1) *
          (M⁻¹ + (I.integers.card : ℝ)⁻¹) + M⁻¹) * (1 + n * A) ^ n +
            B ^ n / J.length) := by
  classical
  dsimp only
  let n := Fintype.card (CubeVertex s) * m
  let C := intervalCubes s I
  let T := C ×ˢ J.integers
  let mass (_ : (ℤ × (Fin s → ℤ)) × ℤ) := (J.length * (C.card : ℝ))⁻¹
  let f (x : (ℤ × (Fin s → ℤ)) × ℤ) (ω : CubeVertex s) :=
    D (x.2 + position x.1.1 x.1.2 ω)
  let R := ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + (I.integers.card : ℝ)⁻¹) + M⁻¹
  let δ := R * (1 + n * A) ^ n + B ^ n / J.length
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have heq (S : Finset (CubeVertex s)) :
      (∑ x ∈ T, mass x * ∏ ω ∈ S, f x ω) =
        (∑ c ∈ C, ∑ k ∈ J.integers, ∏ ω ∈ S, D (k + position c.1 c.2 ω)) /
          J.length / (C.card : ℝ) := by
    rw [Finset.sum_product]
    simp only [mass, f, ← Finset.mul_sum]
    rw [div_div, div_eq_mul_inv, mul_comm]
  have hmain (S : Finset (CubeVertex s)) :
      |(∑ x ∈ T, mass x * ∏ ω ∈ S, f x ω) - 1| ≤ δ := by
    rw [heq, ← meanDivisorProduct_eq I J S choices ν D hD (fun c hc k hk ω _ => hpos c hc k hk ω)]
    let e := Fintype.equivFin (S × Fin m)
    have h := meanDivisorProduct_sub_one_le I J hI hJ S
      (fun i => (e.symm i).1.val) (fun i => (e.symm i).1.property)
      (fun i => choices (e.symm i).2) (fun i => ν (e.symm i).2) (fun i => hν (e.symm i).2)
      A M B hA hM (zero_le_one.trans hB) (fun i => hb (e.symm i).2)
      (fun i => hp (e.symm i).2) (fun i => hpB (e.symm i).2)
    apply h.trans
    have hn : Fintype.card (S × Fin m) ≤ n := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      exact Nat.mul_le_mul_right m S.card_le_univ
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hR) ?_
    · have hbase : ∀ k : ℕ, 1 ≤ (1 : ℝ) + k * A := fun k => le_add_of_nonneg_right (by positivity)
      exact (pow_le_pow_left₀ (zero_le_one.trans (hbase _))
        (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hA) _) _).trans
        (pow_le_pow_right₀ (hbase _) hn)
    · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hB hn) hJ.le
  have hcenter := centeredProduct_bound (Finset.univ : Finset (CubeVertex s)) T f mass δ
    Finset.univ_nonempty (fun S _ => hmain S)
  convert hcenter using 2
  · rw [Finset.sum_product]
    simp only [mass, f, ← Finset.mul_sum]
    rw [div_div, div_eq_mul_inv, mul_comm]
  · simp

open private unitLaw unitLaw_probability from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

private def divisorChoices (kind : WeightKind) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (previous : Option (Finset ℕ × (ℕ → ℝ))) : Fin 3 → Finset ℕ × (ℕ → ℝ) :=
  let current := match kind with
    | .previous => ({1}, unitLaw)
    | _ => (primes, ν)
  let old := match kind with
    | .current => ({1}, unitLaw)
    | _ => previous.getD ({1}, unitLaw)
  Fin.cons current (fun _ => old)

private theorem sum_three_prime_draws (C R : Finset ℕ) (ν μ : ℕ → ℝ) (x : ℕ)
    (hcop : ∀ p ∈ C, ∀ q ∈ R, Nat.Coprime p q) :
    let data : Fin 3 → Finset ℕ × (ℕ → ℝ) := Fin.cons (C, ν) (fun _ => (R, μ))
    (∑ a ∈ Fintype.piFinset (fun i => (data i).1), (∏ i, (data i).2 (a i)) *
      (if (∏ i, a i) ∣ x then ((∏ i, a i : ℕ) : ℝ) else 0)) =
      currentWeight C ν x * previousWeight (some (R, μ)) x := by
  classical
  dsimp only
  let data : Fin 3 → Finset ℕ × (ℕ → ℝ) := Fin.cons (C, ν) (fun _ => (R, μ))
  change (∑ a ∈ Fintype.piFinset (fun i => (data i).1), (∏ i, (data i).2 (a i)) *
    (if (∏ i, a i) ∣ x then ((∏ i, a i : ℕ) : ℝ) else 0)) = _
  have hfst : (fun i => (data i).1) =
      Fin.cons C (fun _ : Fin 2 => R) := by
    funext i
    exact Fin.cases (by simp [data]) (fun _ => by simp [data]) i
  have hsnd : (fun i => (data i).2) =
      (Fin.cons ν (fun _ : Fin 2 => μ) : Fin 3 → ℕ → ℝ) := by
    funext i
    exact Fin.cases (by simp [data]) (fun _ => by simp [data]) i
  rw [hfst]
  conv_lhs =>
    arg 2
    intro a
    rw [show (∏ i, (data i).2 (a i)) =
      ∏ i, (Fin.cons ν (fun _ : Fin 2 => μ) : Fin 3 → ℕ → ℝ) i (a i) from
      congrArg (fun P : Fin 3 → ℕ → ℝ => ∏ i, P i (a i)) hsnd]
  rw [sum_piFinset_cons]
  simp only [Fin.cons_zero, Fin.tail_cons]
  simp_rw [sum_piFinset_cons]
  have hzero : (Finset.univ : Finset (Fin 0 → ℕ)) = {default} := by
    ext a
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
  simp only [Fin.tail, Fintype.piFinset_of_isEmpty, hzero, Finset.sum_singleton,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Quant.current_weight_formula C ν x, Quant.previous_weight_formula.2 R μ x, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro q' hq'
  have he : p * (q * q') ∣ x ↔ p ∣ x ∧ q * q' ∣ x := by
    refine ⟨fun h => ⟨(dvd_mul_right p _).trans h, (dvd_mul_left _ p).trans h⟩, ?_⟩
    exact fun h => ((hcop p hp q hq).mul_right (hcop p hp q' hq')).mul_dvd_of_dvd_of_dvd h.1 h.2
  simp only [he]
  by_cases hp' : p ∣ x <;> by_cases hqq : q * q' ∣ x <;> simp [hp', hqq] <;> ring

private theorem localWeight_eq_independentDraws (kind : WeightKind)
    (primes : Finset ℕ) (ν : ℕ → ℝ) (previous : Option (Finset ℕ × (ℕ → ℝ)))
    (hcop : ∀ r μ, previous = some (r, μ) → ∀ p ∈ primes, ∀ q ∈ r, Nat.Coprime p q)
    (x : ℤ) (hx : 0 ≤ x) :
    let slot := divisorChoices kind primes ν previous
    localWeight kind primes ν previous x.toNat =
      ∑ a ∈ Fintype.piFinset (fun i => (slot i).1), (∏ i, (slot i).2 (a i)) *
        (if ((∏ i, a i : ℕ) : ℤ) ∣ x then ((∏ i, a i : ℕ) : ℝ) else 0) := by
  classical
  dsimp only
  have hdiv (d : ℕ) : ((d : ℤ) ∣ x) ↔ d ∣ x.toNat := by
    rw [← Int.toNat_of_nonneg hx, Int.natCast_dvd_natCast] at *
    rfl
  simp only [hdiv]
  have hunit₁ : currentWeight {1} unitLaw x.toNat = 1 := by
    rw [Quant.current_weight_formula]
    simp [unitLaw]
  have hunit₂ : previousWeight (some ({1}, unitLaw)) x.toNat = 1 := by
    rw [Quant.previous_weight_formula.2]
    simp [unitLaw]
  cases kind <;> cases previous with
  | none =>
      simp only [divisorChoices, localWeight, Option.getD_none]
      first
      | rw [sum_three_prime_draws primes {1} ν unitLaw x.toNat (by simp), hunit₂, mul_one]
      | rw [sum_three_prime_draws {1} {1} unitLaw unitLaw x.toNat (by simp), hunit₁, hunit₂, mul_one]
        rfl
      all_goals simp [previousWeight]
  | some old =>
      obtain ⟨r, μ⟩ := old
      simp only [divisorChoices, localWeight, Option.getD_some]
      first
      | rw [sum_three_prime_draws primes {1} ν unitLaw x.toNat (by simp), hunit₂, mul_one]
      | rw [sum_three_prime_draws {1} r unitLaw μ x.toNat (by simp), hunit₁, one_mul]
      | rw [sum_three_prime_draws primes r ν μ x.toNat (hcop r μ rfl), mul_comm]

/-- The integer-location estimate for the paper's three weights, with
explicit finite band bounds. A prime may be drawn twice in the old band. -/
theorem localWeight_integerLocations_bound {s : ℕ} (I J : ShortInterval)
    (hI : 0 < I.integers.card) (hJ : 0 < J.length)
    (kind : WeightKind) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (previous : Option (Finset ℕ × (ℕ → ℝ)))
    (hpos : ∀ c ∈ intervalCubes s I, ∀ k ∈ J.integers, ∀ ω : CubeVertex s,
      0 ≤ k + position c.1 c.2 ω)
    (A M B : ℝ) (hA : 1 ≤ A) (hM : 0 < M) (hB : 1 ≤ B)
    (hν : IsProbabilityWeight primes ν)
    (hcur : ∀ p ∈ primes, p.Prime ∧ M ≤ p ∧ (p : ℝ) ≤ B ∧ ν p * p ≤ A)
    (hold : ∀ r μ, previous = some (r, μ) → IsProbabilityWeight r μ ∧
      (∀ q ∈ r, q.Prime ∧ M ≤ q ∧ (q : ℝ) ≤ B ∧ μ q * q ≤ A) ∧
      ∀ p ∈ primes, ∀ q ∈ r, Nat.Coprime p q) :
    let n := Fintype.card (CubeVertex s) * 3
    |(∑ c ∈ intervalCubes s I, ∑ k ∈ J.integers, ∏ ω : CubeVertex s,
        (localWeight kind primes ν previous (k + position c.1 c.2 ω).toNat - 1)) /
          J.length / ((intervalCubes s I).card : ℝ)| ≤
      (2 : ℝ) ^ Fintype.card (CubeVertex s) *
        ((((s + 1 : ℕ) : ℝ) ^ (s + 1) *
          (M⁻¹ + (I.integers.card : ℝ)⁻¹) + M⁻¹) * (1 + n * A) ^ n +
            B ^ n / J.length) := by
  let slots := divisorChoices kind primes ν previous
  let Good (data : Finset ℕ × (ℕ → ℝ)) : Prop :=
    IsProbabilityWeight data.1 data.2 ∧
      ∀ p ∈ data.1, (p = 1 ∨ p.Prime ∧ M ≤ p) ∧ (p : ℝ) ≤ B ∧ data.2 p * p ≤ A
  have hunit : Good ({1}, unitLaw) := by
    refine ⟨unitLaw_probability, ?_⟩
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact ⟨Or.inl rfl, by simpa using hB, by simpa [unitLaw] using hA⟩
  have hcur' : Good (primes, ν) := by
    refine ⟨hν, fun p hp => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcur p hp
    exact ⟨Or.inr ⟨h₁, h₂⟩, h₃, h₄⟩
  have hold' : Good (previous.getD ({1}, unitLaw)) := by
    cases h : previous with
    | none => exact hunit
    | some data =>
      obtain ⟨r, μ⟩ := data
      obtain ⟨hprob, hr, _⟩ := hold r μ h
      refine ⟨hprob, fun q hq => ?_⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hr q hq
      exact ⟨Or.inr ⟨h₁, h₂⟩, h₃, h₄⟩
  have hgood (i) : Good (slots i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · cases kind <;> simp only [slots, divisorChoices, Fin.cons_zero] <;>
        first | exact hunit | exact hcur'
    · cases kind <;> simp only [slots, divisorChoices, Fin.cons_succ] <;>
        first | exact hunit | exact hold'
  exact centeredCube_integerLocations_bound I J hI hJ (fun i => (slots i).1) (fun i => (slots i).2)
    (fun x => localWeight kind primes ν previous x.toNat)
    (localWeight_eq_independentDraws kind primes ν previous (fun r μ h => (hold r μ h).2.2))
    hpos (fun i => (hgood i).1) A M B (zero_le_one.trans hA) hM hB
    (fun i p hp => ((hgood i).2 p hp).2.2)
    (fun i p hp => ((hgood i).2 p hp).1)
    (fun i p hp => ((hgood i).2 p hp).2.1)

open private fractional_integral windowSize_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

/-- Integrating a moving-window statistic costs one endpoint error for each
possible integer length in each fractional-part slice. -/
theorem realLocation_bound_of_integerBlocks (a b : ℝ) (hab : a < b)
    (V : ℝ → ℝ) (hV : Monotone V) (K : ℕ) (F : ℕ → ℤ → ℝ)
    (hN : ∀ z ∈ Set.Ioc a b, (ShortInterval.mk z (V z)).integers.card ≤ K)
    (δ err : ℝ) (hδ : 0 ≤ δ) (herr : 0 ≤ err)
    (hblock : ∀ (u : ℝ) (n : ℕ) (c d : ℤ),
      u ∈ Set.Ico (0 : ℝ) 1 → c ≤ d →
      (∀ k ∈ Finset.Icc c d, (k : ℝ) + u ∈ Set.Ioc a b ∧ windowSize V u k = n) →
      (∑ k ∈ Finset.Icc c d, F n k) ≤ ((Finset.Icc c d).card : ℝ) * δ + err) :
    let g := fun z => F (ShortInterval.mk z (V z)).integers.card ⌊z⌋
    Measurable g ∧ IntegrableOn g (Set.Ioc a b) ∧
      (∫ z in Set.Ioc a b, g z) ≤ (b - a + 1) * δ + (K + 1 : ℝ) * err := by
  classical
  dsimp only
  let E := Set.Ioc a b
  let N := fun z => (ShortInterval.mk z (V z)).integers.card
  let g z := F (N z) ⌊z⌋
  have hmeasN : Measurable N := by
    have h : N = fun z => (⌊z + V z⌋ - ⌊z⌋).toNat := by
      funext z
      exact Int.card_Ioc _ _
    rw [h]
    exact (measurable_of_countable Int.toNat).comp
      ((Int.measurable_floor.comp (measurable_id.add hV.measurable)).sub Int.measurable_floor)
  have hmeas : Measurable g :=
    (measurable_of_countable (fun r : ℕ × ℤ => F r.1 r.2)).comp
      (hmeasN.prodMk Int.measurable_floor)
  let A := (Finset.range (K + 1)) ×ˢ Finset.Icc ⌊a⌋ ⌊b⌋
  let M := ∑ r ∈ A, |F r.1 r.2|
  have hM : ∀ z ∈ E, ‖g z‖ ≤ M := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun r => |F r.1 r.2|) (s := A) (a := (N z, ⌊z⌋))
      (fun _ _ => abs_nonneg _) <|
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN z hz)),
      Finset.mem_Icc.mpr ⟨Int.floor_mono hz.1.le, Int.floor_mono hz.2⟩⟩
  have hint : IntegrableOn g E := by
    let : IsFiniteMeasure (volume.restrict E) := ⟨by simp [E, Real.volume_Ioc]⟩
    exact Integrable.of_bound hmeas.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Ioc hM)
  refine ⟨hmeas, hint, ?_⟩
  rw [fractional_integral a b g hmeas hint]
  let U := Set.Ico (0 : ℝ) 1
  let L := Finset.Icc ⌊a⌋ ⌊b⌋
  let H (u : ℝ) := ∑ k ∈ L, E.indicator g ((k : ℝ) + u)
  let target := (b - a + 1) * δ + (K + 1 : ℝ) * err
  have hIntH : IntegrableOn H U := by
    apply integrable_finsetSum
    intro k _
    have hi : Integrable (fun u : ℝ => E.indicator g ((k : ℝ) + u)) :=
      ((measurePreserving_add_right volume (k : ℝ)).integrable_comp_of_integrable
      (hint.integrable_indicator measurableSet_Ioc)).congr
        (ae_of_all _ fun _ => by simp only [Function.comp_apply, add_comm])
    exact hi.integrableOn
  have hvol : volume U = 1 := by simp [U, Real.volume_Ico]
  change (∫ u in U, H u) ≤ target
  have htarg : (∫ _u in U, target) = target := by simp [Measure.real, hvol]
  rw [← htarg]
  apply setIntegral_mono_on hIntH (integrableOn_const (by simp [hvol])) measurableSet_Ico
  intro u hu
  change H u ≤ target
  unfold H L
  let S := Finset.Ioc ⌊a - u⌋ ⌊b - u⌋
  let n := windowSize V u
  have hs (k : ℤ) : k ∈ S ↔ (k : ℝ) + u ∈ E := by
    simp only [S, Finset.mem_Ioc, E, Set.mem_Ioc, Int.floor_lt, Int.le_floor]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  have hSubset : S ⊆ Finset.Icc ⌊a⌋ ⌊b⌋ := by
    intro k hk
    have hz := (hs k).1 hk
    have hu0 : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr (by simpa [U] using hu)
    have hkfloor : ⌊(k : ℝ) + u⌋ = k := by
      rw [Int.floor_intCast_add, hu0, add_zero]
    exact Finset.mem_Icc.mpr ⟨by simpa [hkfloor] using Int.floor_mono hz.1.le,
      by simpa [hkfloor] using Int.floor_mono hz.2⟩
  have hsplit :
      (∑ k ∈ Finset.Icc ⌊a⌋ ⌊b⌋, E.indicator g ((k : ℝ) + u)) =
        ∑ k ∈ S, F (n k) k := by
    simp only [Set.indicator, ← hs, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSubset]
    apply Finset.sum_congr rfl
    intro k _
    have hu0 : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr (by simpa [U] using hu)
    have hkfloor : ⌊(k : ℝ) + u⌋ = k := by
      rw [Int.floor_intCast_add, hu0, add_zero]
    simp only [g, hkfloor, N, windowSize_eq V u hu, n]
  have hmono : Monotone n := by
    intro k l hkl
    have hk : (k : ℝ) ≤ l := by exact_mod_cast hkl
    exact Int.toNat_le_toNat (Int.floor_mono (add_le_add_right (hV (add_le_add_left hk u)) u))
  have hmap (k) (hk : k ∈ S) : n k ∈ Finset.range (K + 1) := by
    change windowSize V u k ∈ _
    rw [← windowSize_eq V u hu k]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hN _ ((hs k).1 hk)))
  rw [hsplit, ← Finset.sum_fiberwise_of_maps_to hmap (fun k => F (n k) k)]
  have hbnd (j : ℕ) :
      (∑ k ∈ S.filter (fun k => n k = j), F (n k) k) ≤
      ((S.filter (fun k => n k = j)).card : ℝ) * δ + err := by
    let T := S.filter (fun k => n k = j)
    by_cases ht : T.Nonempty
    · let c := T.min' ht
      let d := T.max' ht
      have hc : c ∈ T := T.min'_mem ht
      have hd : d ∈ T := T.max'_mem ht
      have hce : c ≤ d := T.min'_le _ hd
      have ht' : T = Finset.Icc c d := by
        ext k
        constructor
        · intro hk
          exact Finset.mem_Icc.mpr ⟨T.min'_le _ hk, T.le_max' _ hk⟩
        · intro hk
          obtain ⟨hck, hkd⟩ := Finset.mem_Icc.mp hk
          obtain ⟨hcS, hcj⟩ := Finset.mem_filter.mp hc
          obtain ⟨hdS, hdj⟩ := Finset.mem_filter.mp hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
            ⟨(Finset.mem_Ioc.mp hcS).1.trans_le hck, hkd.trans (Finset.mem_Ioc.mp hdS).2⟩,
            le_antisymm ((hmono hkd).trans_eq hdj) (hcj.symm.trans_le (hmono hck))⟩
      have hh (k : ℤ) (hk : k ∈ Finset.Icc c d) :
          (k : ℝ) + u ∈ E ∧ n k = j := by
        obtain ⟨hkS, hkj⟩ := Finset.mem_filter.mp (ht'.symm ▸ hk)
        exact ⟨(hs k).1 hkS, hkj⟩
      change (∑ k ∈ T, F (n k) k) ≤ (T.card : ℝ) * δ + err
      rw [ht']
      calc
        _ = ∑ k ∈ Finset.Icc c d, F j k :=
          Finset.sum_congr rfl fun k hk => by rw [(hh k hk).2]
        _ ≤ _ := hblock u j c d hu hce hh
    · change (∑ k ∈ T, F (n k) k) ≤ (T.card : ℝ) * δ + err
      simpa [Finset.not_nonempty_iff_eq_empty.mp ht] using herr
  refine (Finset.sum_le_sum (fun j _ => hbnd j)).trans ?_
  have hcard : (∑ j ∈ Finset.range (K + 1),
      ((S.filter (fun k => n k = j)).card : ℝ)) = (S.card : ℝ) := by
    have he := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ))
    simpa using he
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcard]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ hδ
  have hfloor : ⌊a - u⌋ ≤ ⌊b - u⌋ := Int.floor_mono (by linarith)
  have hcount : (S.card : ℤ) = ⌊b - u⌋ - ⌊a - u⌋ := Int.card_Ioc_of_le _ _ hfloor
  have hcountR := congrArg (fun k : ℤ => (k : ℝ)) hcount
  push_cast at hcountR
  linarith [Int.floor_le (b - u), Int.lt_floor_add_one (a - u)]

private def gridCubeMean (s N : ℕ) (D : ℤ → ℝ) (k : ℤ) : ℝ :=
  let I : ShortInterval := ⟨0, N⟩
  (∑ c ∈ intervalCubes s I, ∏ ω : CubeVertex s, (D (k + position c.1 c.2 ω) - 1)) /
    (intervalCubes s I).card

private theorem window_card_bounds (I : ShortInterval) (hI : 0 ≤ I.length) :
    I.length - 1 ≤ (I.integers.card : ℝ) ∧ (I.integers.card : ℝ) ≤ I.length + 1 := by
  have hmono : ⌊I.v⌋ ≤ ⌊I.v + I.length⌋ := Int.floor_mono (by linarith)
  have hcard : (I.integers.card : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
    Int.card_Ioc_of_le _ _ hmono
  have hh := congrArg (fun n : ℤ => (n : ℝ)) hcard
  push_cast at hh
  constructor <;> linarith [Int.floor_le I.v, Int.floor_le (I.v + I.length),
    Int.lt_floor_add_one I.v, Int.lt_floor_add_one (I.v + I.length)]

private theorem gridCubeMean_eq (s : ℕ) (hs : 0 < s) (D : ℤ → ℝ) (I : ShortInterval)
    (hI : 0 ≤ I.length) :
    gridCubeMean s I.integers.card D ⌊I.v⌋ =
      (intervalGowers s I (fun n => (D n : ℂ) - 1)) ^ (2 ^ s : ℕ) := by
  classical
  rw [intervalGowers_pow_eq hs]
  let k := ⌊I.v⌋
  let N := I.integers.card
  let J : ShortInterval := ⟨0, N⟩
  have hN : k + (N : ℤ) = ⌊I.v + I.length⌋ := by
    have hmono : k ≤ ⌊I.v + I.length⌋ := Int.floor_mono (by linarith)
    have hcard : (N : ℤ) = ⌊I.v + I.length⌋ - k := Int.card_Ioc_of_le _ _ hmono
    omega
  have hmem (x : ℤ) : x ∈ J.integers ↔ k + x ∈ I.integers := by
    simp only [J, ShortInterval.integers, Int.floor_zero, zero_add, Int.floor_natCast,
      Finset.mem_Ioc, ← hN]
    change (0 < x ∧ x ≤ (N : ℤ)) ↔ (k < k + x ∧ k + x ≤ k + N)
    omega
  let e : ℤ × (Fin s → ℤ) ≃ ℤ × (Fin s → ℤ) :=
    (Equiv.addLeft k).prodCongr (Equiv.refl _)
  have hcube (c : ℤ × (Fin s → ℤ)) : c ∈ intervalCubes s J ↔ e c ∈ intervalCubes s I := by
    rw [Cube.mem_intervalCubes]
    have hp (ω : CubeVertex s) : position (e c).1 (e c).2 ω = k + position c.1 c.2 ω := by
      change k + c.1 + _ = k + (c.1 + _)
      exact add_assoc _ _ _
    change (∀ ω, position c.1 c.2 ω ∈ J.integers) ↔ e c ∈ intervalCubes s I
    have heq : (e c).1 = k + c.1 := rfl
    have heq' : (e c).2 = c.2 := rfl
    have hmem' : e c ∈ intervalCubes s I ↔ ∀ ω, position (e c).1 (e c).2 ω ∈ I.integers := by
      obtain ⟨x, h⟩ := e c
      exact Cube.mem_intervalCubes
    rw [hmem']
    simp only [hp, ← hmem]
  have hcard : (intervalCubes s J).card = (intervalCubes s I).card := by
    have hmap : (intervalCubes s J).map e.toEmbedding = intervalCubes s I := by
      ext c
      constructor
      · rintro h
        obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp h
        exact (hcube d).1 hd
      · intro hc
        exact Finset.mem_map.mpr ⟨e.symm c, (hcube _).2 (by simpa using hc), e.apply_symm_apply c⟩
    rw [← hmap, Finset.card_map]
  unfold intervalCubeMean finiteAverage
  simp_rw [cornerProduct]
  have hcorner (x : ℤ) (h : Fin s → ℤ) :
      (∏ ω : CubeVertex s, conjugateAt ω ((D (position x h ω) : ℂ) - 1)) =
        ((∏ ω : CubeVertex s, (D (position x h ω) - 1) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl (fun ω _ => ?_)
    unfold conjugateAt conjugate
    split <;> simp
  rw [Finset.expect_eq_sum_div_card]
  simp_rw [hcorner]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  unfold gridCubeMean
  change (∑ c ∈ intervalCubes s J, ∏ ω : CubeVertex s, (D (k + position c.1 c.2 ω) - 1)) /
    ((intervalCubes s J).card : ℝ) = _
  rw [hcard]
  congr 1
  refine Finset.sum_equiv e hcube (fun c _ => ?_)
  apply Finset.prod_congr rfl
  intro ω _
  change D (k + (c.1 + ∑ i ∈ ω, c.2 i)) - 1 = D (k + c.1 + ∑ i ∈ ω, c.2 i) - 1
  rw [add_assoc]

private theorem gridCubeMean_sum_bound (s N : ℕ) (hN : 0 < N) (c d : ℤ)
    (hc : 0 ≤ c) (hd : c ≤ d)
    (kind : WeightKind) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (previous : Option (Finset ℕ × (ℕ → ℝ)))
    (A M B : ℝ) (hA : 1 ≤ A) (hM : 0 < M) (hB : 1 ≤ B)
    (hν : IsProbabilityWeight primes ν)
    (hcur : ∀ p ∈ primes, p.Prime ∧ M ≤ p ∧ (p : ℝ) ≤ B ∧ ν p * p ≤ A)
    (hold : ∀ r μ, previous = some (r, μ) → IsProbabilityWeight r μ ∧
      (∀ q ∈ r, q.Prime ∧ M ≤ q ∧ (q : ℝ) ≤ B ∧ μ q * q ≤ A) ∧
      ∀ p ∈ primes, ∀ q ∈ r, Nat.Coprime p q) :
    let n := Fintype.card (CubeVertex s) * 3
    (∑ k ∈ Finset.Icc c d, gridCubeMean s N (fun x =>
      localWeight kind primes ν previous x.toNat) k) ≤
      ((Finset.Icc c d).card : ℝ) *
        ((2 : ℝ) ^ Fintype.card (CubeVertex s) *
          ((((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + (N : ℝ)⁻¹) + M⁻¹) *
            (1 + n * A) ^ n)) + (2 : ℝ) ^ Fintype.card (CubeVertex s) * B ^ n := by
  classical
  dsimp only
  let K := Finset.Icc c d
  let J : ShortInterval := ⟨(c : ℝ) - 1, K.card⟩
  let I : ShortInterval := ⟨0, N⟩
  have hne : K.Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩
  have hJ : 0 < J.length := by
    change (0 : ℝ) < K.card
    exact_mod_cast hne.card_pos
  have hJe : J.integers = K := by
    have hcard : (K.card : ℤ) = d + 1 - c := by
      dsimp [K]
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hh : (K.card : ℝ) = (d : ℝ) + 1 - c := by exact_mod_cast hcard
    have hend : (c : ℝ) - 1 + K.card = d := by linarith
    ext k
    have hstart : ⌊(c : ℝ) - 1⌋ = c - 1 := by
      rw [← Int.floor_intCast (R := ℝ) (c - 1 : ℤ)]
      push_cast
      rfl
    simp only [J, ShortInterval.integers, hend, Int.floor_intCast, hstart, Finset.mem_Ioc,
      K, Finset.mem_Icc]
    omega
  have hIe : I.integers.card = N := by
    simp [I, ShortInterval.integers, Int.card_Ioc]
  have hbound := localWeight_integerLocations_bound (s := s) I J (by rwa [hIe]) hJ kind primes ν previous
    (fun b hb k hk v => by
      have hv := Cube.mem_intervalCubes.mp hb v
      have hv' : 0 < position b.1 b.2 v := by simpa [I] using (Finset.mem_Ioc.mp hv).1
      have hk' := (Finset.mem_Icc.mp (hJe ▸ hk)).1
      omega) A M B hA hM hB hν hcur hold
  let n := Fintype.card (CubeVertex s) * 3
  let W := (2 : ℝ) ^ Fintype.card (CubeVertex s)
  let r := (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + (N : ℝ)⁻¹) + M⁻¹) * (1 + n * A) ^ n
  let sum := ∑ k ∈ K, gridCubeMean s N (fun x => localWeight kind primes ν previous x.toNat) k
  have hsumeq :
      sum / J.length =
        (∑ b ∈ intervalCubes s I, ∑ k ∈ J.integers, ∏ ω : CubeVertex s,
          (localWeight kind primes ν previous (k + position b.1 b.2 ω).toNat - 1)) /
            J.length / ((intervalCubes s I).card : ℝ) := by
    unfold sum gridCubeMean
    rw [hJe, ← Finset.sum_div, Finset.sum_comm, div_right_comm]
  change sum ≤ (K.card : ℝ) * (W * r) + W * B ^ n
  apply (div_le_div_iff_of_pos_right hJ).mp
  rw [show (K.card : ℝ) = J.length by rfl, add_div, mul_div_cancel_left₀ _ hJ.ne',
    mul_div_assoc, ← mul_add, hsumeq]
  exact (le_abs_self _).trans (by simpa only [hIe] using hbound)

private theorem realWindow_cube_bound (s : ℕ) (hs : 0 < s) (a b : ℝ) (ha : 1 ≤ a)
    (hab : a < b) (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ Set.Icc a b)
    (L : ℝ) (hL : 2 ≤ L) (K : ℕ) (V : ℝ → ℝ) (hV : Monotone V)
    (hLen : ∀ z ∈ Set.Icc a b, L ≤ V z ∧ (ShortInterval.mk z (V z)).integers.card ≤ K)
    (kind : WeightKind) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (previous : Option (Finset ℕ × (ℕ → ℝ)))
    (A M B : ℝ) (hA : 1 ≤ A) (hM : 0 < M) (hB : 1 ≤ B)
    (hν : IsProbabilityWeight primes ν)
    (hcur : ∀ p ∈ primes, p.Prime ∧ M ≤ p ∧ (p : ℝ) ≤ B ∧ ν p * p ≤ A)
    (hold : ∀ r μ, previous = some (r, μ) → IsProbabilityWeight r μ ∧
      (∀ q ∈ r, q.Prime ∧ M ≤ q ∧ (q : ℝ) ≤ B ∧ μ q * q ≤ A) ∧
      ∀ p ∈ primes, ∀ q ∈ r, Nat.Coprime p q) :
    let n := Fintype.card (CubeVertex s) * 3
    (∫ z in E, (intervalGowers s ⟨z, V z⟩ (centered kind primes ν previous)) ^ (2 ^ s : ℕ)
      ∂locationMeasure) ≤
      a⁻¹ * ((b - a + 1) * ((2 : ℝ) ^ Fintype.card (CubeVertex s) *
        ((((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + 2 * L⁻¹) + M⁻¹) * (1 + n * A) ^ n)) +
          (K + 1 : ℝ) * ((2 : ℝ) ^ Fintype.card (CubeVertex s) * B ^ n)) := by
  classical
  dsimp only
  let n := Fintype.card (CubeVertex s) * 3
  let W := (2 : ℝ) ^ Fintype.card (CubeVertex s)
  let δ := W * ((((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + 2 * L⁻¹) + M⁻¹) * (1 + n * A) ^ n)
  let err := W * B ^ n
  let D (x : ℤ) := localWeight kind primes ν previous x.toNat
  let F := fun N k => gridCubeMean s N D k
  let g z := F (ShortInterval.mk z (V z)).integers.card ⌊z⌋
  have hg (z : ℝ) (hz : z ∈ Set.Icc a b) :
      g z = (intervalGowers s ⟨z, V z⟩ (centered kind primes ν previous)) ^ (2 ^ s : ℕ) :=
    gridCubeMean_eq s hs D ⟨z, V z⟩ (by linarith [(hLen z hz).1])
  have hnon (z : ℝ) (hz : z ∈ Set.Icc a b) : 0 ≤ g z := by
    rw [hg z hz]
    exact pow_nonneg (Real.rpow_nonneg (Box.intervalCube_nonneg _ _ hs).2 _) _
  have hblock (u : ℝ) (N : ℕ) (c d : ℤ) (hu : u ∈ Set.Ico (0 : ℝ) 1) (hcd : c ≤ d)
      (huN : ∀ k ∈ Finset.Icc c d, (k : ℝ) + u ∈ Set.Ioc a b ∧ windowSize V u k = N) :
      ∑ k ∈ Finset.Icc c d, F N k ≤ ((Finset.Icc c d).card : ℝ) * δ + err := by
    obtain ⟨hz, hN⟩ := huN c (Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩)
    have hcR : 0 ≤ (c : ℝ) := by linarith [hz.1, hu.2]
    have hc : 0 ≤ c := by exact_mod_cast hcR
    have hlen := (hLen _ ⟨hz.1.le, hz.2⟩).1
    rw [← windowSize_eq V u hu c] at hN
    have hh := (window_card_bounds ⟨(c : ℝ) + u, V ((c : ℝ) + u)⟩
      (by dsimp; linarith)).1
    change V ((c : ℝ) + u) - 1 ≤ _ at hh
    rw [hN] at hh
    have hlo : (0 : ℝ) < L / 2 := by linarith
    have hNlo : L / 2 ≤ (N : ℝ) := by linarith
    have hN0 : 0 < N := by exact_mod_cast hlo.trans_le hNlo
    have hinv : (N : ℝ)⁻¹ ≤ 2 * L⁻¹ := by
      have hi := inv_anti₀ hlo hNlo
      simpa [div_eq_mul_inv, mul_inv, mul_comm] using hi
    have he := gridCubeMean_sum_bound s N hN0 c d hc hcd kind primes ν previous A M B
      hA hM hB hν hcur hold
    refine he.trans (add_le_add_left ?_ _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_left (add_le_add_right hinv _) (by positivity)
  obtain ⟨hmeas, hint, hvol⟩ := realLocation_bound_of_integerBlocks a b hab V hV K F
    (fun z hz => (hLen z ⟨hz.1.le, hz.2⟩).2) δ err (by dsimp [δ, W]; positivity)
    (by dsimp [err, W]; positivity) hblock
  have hint' : IntegrableOn g (Set.Icc a b) := by
    unfold IntegrableOn at *
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hh := (WeightMom.logarithmicUpperBound E g a 1 1 (by positivity) one_pos one_pos
    (fun z hz => by simpa using (hsub hz).1) hE hmeas
    (fun z hz => hnon z (hsub hz)) (hint'.mono_set hsub)).1
  have hmono := setIntegral_mono_set hint'
    (ae_restrict_of_forall_mem measurableSet_Icc hnon) hsub.eventuallySubset
  rw [integral_Icc_eq_integral_Ioc] at hmono
  have heq :
      (∫ z in E, (intervalGowers s ⟨z, V z⟩ (centered kind primes ν previous)) ^
        (2 ^ s : ℕ) ∂locationMeasure) = ∫ z in E, g z ∂locationMeasure :=
    setIntegral_congr_fun hE fun z hz => (hg z (hsub hz)).symm
  rw [heq]
  exact (by simpa only [mul_one] using hh : _ ≤ a⁻¹ * (∫ z in E, g z)).trans
    (mul_le_mul_of_nonneg_left (hmono.trans hvol) (by positivity))

open private old_scale_le_new qBound_const qBound_mul qBound_add qBound_pow qBound_le_prime
  log_X_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
open private log_h_ge_rpow log_P_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem band_label_le (S : Finset ℕ) (ν : ℕ → ℝ) (P : ℝ)
    (hS : PrimeBandLaw P S ν) (p : ℕ) (hp : p ∈ S) :
    ν p * p ≤ 4 * (P / S.card) := by
  have h := mul_le_mul (hS.2 p hp).2.2.2.2 (hS.2 p hp).2.2.1
    (Nat.cast_nonneg p) (by positivity : (0 : ℝ) ≤ 2 / S.card)
  convert h using 1
  ring

private theorem band_parameters {ι : Type*} (l : Filter ι) (t h P X R : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (hs : LocalScale l t h P X primes ν)
    (ho : useOld = true → PreviousPrimeBand l t h R old μ) :
    ∃ A : ι → ℝ, QBound l t A ∧ ∀ᶠ i in l,
      let M := if useOld then min (P i) (R i) else P i
      let previous := oldLaw useOld old μ i
      1 ≤ A i ∧ 0 < M ∧
      M⁻¹ ≤ (P i)⁻¹ + (if useOld then (R i)⁻¹ else 0) ∧
      IsProbabilityWeight (primes i) (ν i) ∧
      (∀ p ∈ primes i, p.Prime ∧ M ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P i ∧ ν i p * p ≤ A i) ∧
      (∀ r m, previous = some (r, m) → IsProbabilityWeight r m ∧
        (∀ q ∈ r, q.Prime ∧ M ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * P i ∧ m q * q ≤ A i) ∧
        ∀ p ∈ primes i, ∀ q ∈ r, Nat.Coprime p q) := by
  obtain ⟨C, hC, hcur⟩ := hs.2
  have ht := hs.1.1
  let cur := fun i => P i / ((primes i).card : ℝ)
  let prev := fun i => if useOld then R i / ((old i).card : ℝ) else 0
  have hQcur : QBound l t cur := by
    refine ⟨C, hC, ?_⟩
    filter_upwards [hcur, hs.1.2.1] with i hi hP
    have hPi := zero_lt_one.trans hP.2
    have hcard : 0 < ((primes i).card : ℝ) :=
      (mul_pos hPi (Real.exp_pos _)).trans_le hi.2.2.2
    rw [show |cur i| = cur i from abs_of_nonneg (div_nonneg hPi.le hcard.le)]
    apply (div_le_iff₀ hcard).mpr
    calc
      P i = (P i * Real.exp (-(t i ^ C))) * Real.exp (t i ^ C) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ ((primes i).card : ℝ) * Real.exp (t i ^ C) :=
        mul_le_mul_of_nonneg_right hi.2.2.2 (Real.exp_nonneg _)
      _ = _ := mul_comm _ _
  have hQprev : QBound l t prev := by
    cases useOld
    · exact qBound_const ht 0
    · exact (ho rfl).2.2
  let A := fun i => (1 : ℝ) + (4 * cur i + 4 * prev i)
  refine ⟨A, qBound_add ht (qBound_const ht 1)
    (qBound_add ht (qBound_mul ht (qBound_const ht 4) hQcur)
      (qBound_mul ht (qBound_const ht 4) hQprev)), ?_⟩
  have hband := hcur.mono (fun _ hx => hx.2.2.1)
  cases useOld with
  | false =>
    filter_upwards [hband, hs.1.2.1] with i hband hi
    have hc : 0 ≤ cur i := div_nonneg (zero_le_one.trans hi.2.le) (Nat.cast_nonneg _)
    refine ⟨by dsimp [A, prev]; linarith, zero_lt_one.trans hi.2, by simp, hband.1,
      fun p hp => ?_, by simp [oldLaw]⟩
    exact ⟨(hband.2 p hp).1, (hband.2 p hp).2.1, (hband.2 p hp).2.2.1,
      (band_label_le _ _ _ hband p hp).trans (by dsimp [A, prev]; linarith)⟩
  | true =>
    have ho' := ho rfl
    filter_upwards [hband, hs.1.2.1, ho'.1, old_scale_le_new hs.1 ho',
      Quant.previous_band_disjoint l t h P R primes old ν μ hs.1 ho' hband] with
      i hband hi hoi hRP hdis
    have hPi := zero_lt_one.trans hi.2
    have hRi := hoi.2.1
    have hc : 0 ≤ cur i := div_nonneg hPi.le (Nat.cast_nonneg _)
    have hp : 0 ≤ prev i := div_nonneg hRi.le (Nat.cast_nonneg _)
    have hι : (min (P i) (R i))⁻¹ ≤ (P i)⁻¹ + (R i)⁻¹ := by
      rw [min_eq_right hRP]
      linarith only [inv_nonneg.mpr hPi.le]
    refine ⟨by dsimp [A]; linarith, lt_min hPi hRi, hι, hband.1, fun p hp' => ?_, ?_⟩
    · exact ⟨(hband.2 p hp').1, (min_le_left _ _).trans (hband.2 p hp').2.1,
        (hband.2 p hp').2.2.1, (band_label_le _ _ _ hband p hp').trans (by dsimp [A]; linarith)⟩
    · intro r m heq
      simp only [oldLaw, ite_true, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨hoi.2.2.1, fun q hq => ?_, fun p hp q hq => ?_⟩
      · have hq' := hoi.2.2.2 q hq
        exact ⟨hq'.1, (min_le_right _ _).trans hq'.2.1,
          hq'.2.2.1.trans (by linarith), (band_label_le _ _ _ hoi.2.2 q hq).trans
            (by change 4 * prev i ≤ A i; dsimp [A]; linarith)⟩
      · exact (Nat.coprime_primes (hband.2 p hp).1 (hoi.2.2.2 q hq).1).2
          (fun he => Finset.disjoint_left.mp hdis hp (he ▸ hq))

private theorem h_tendsto {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) : Tendsto h l atTop := by
  apply tendsto_atTop_mono' l _ (Real.tendsto_exp_atTop.comp hs.1)
  filter_upwards [log_h_ge_rpow hs 1, hs.2.1] with i hlog hi
  rw [Real.rpow_one] at hlog
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (zero_lt_one.trans hi.1))

private theorem P_tendsto {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) : Tendsto P l atTop := by
  apply tendsto_atTop_mono' l _ (Real.tendsto_exp_atTop.comp (log_P_tendsto hs))
  exact hs.2.1.mono fun _ hi => (Real.exp_log (zero_lt_one.trans hi.2)).le

private theorem location_error {ι : Type*} {l : Filter ι} {t h P X Z : ι → ℝ}
    {primes : ι → Finset ℕ} {ν : ι → ℕ → ℝ} (hs : LocalScale l t h P X primes ν)
    (B C : ℝ) (hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i) :
    InverseScaleError l X (fun i => P i ^ C / Z i) := by
  intro ε hε
  have he := WeightMom.periodEstimate l t h P X h primes (fun _ => ∅) ν (fun _ _ => 0) hs
    (Or.inl (Eventually.of_forall fun _ => rfl)) C B ε hε
  obtain ⟨_, _, hX⟩ := hs.2
  filter_upwards [he, hX, hZ, hs.1.2.1] with i he hx hz hp
  have hpos : 0 < X i * Real.log (X i) ^ (-B) :=
    mul_pos (zero_lt_one.trans hx.1) (Real.rpow_pos_of_pos (Real.log_pos hx.1) _)
  have hPn := Real.rpow_nonneg (zero_le_one.trans hp.2.le) C
  rw [abs_of_nonneg (div_nonneg hPn (hpos.le.trans hz))]
  have hm : (1 : ℝ) ≤ (squarePeriod (primes i) ∅ : ℝ) := by
    have hpr p (hp : p ∈ primes i) := (hx.2.2.1.2 p hp).1
    have h : 1 ≤ squarePeriod (primes i) ∅ := by
      unfold squarePeriod
      simp only [Finset.union_empty]
      exact Finset.prod_pos (fun p hp => Nat.pow_pos (hpr p hp).pos)
    exact_mod_cast h
  exact (div_le_div_of_nonneg_left hPn hpos hz).trans
    ((div_le_div_of_nonneg_right (le_mul_of_one_le_right hPn hm) hpos.le).trans
      ((le_abs_self _).trans he))

private theorem location_tendsto {ι : Type*} {l : Filter ι} {t h P X Z : ι → ℝ}
    {primes : ι → Finset ℕ} {ν : ι → ℕ → ℝ} (hs : LocalScale l t h P X primes ν)
    (B : ℝ) (hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i) : Tendsto Z l atTop := by
  obtain ⟨_, _, hX⟩ := hs.2
  have hx : Tendsto X l atTop := by
    apply tendsto_atTop_mono' l _ (Real.tendsto_exp_atTop.comp (log_X_tendsto hs))
    exact hX.mono fun _ hi => (Real.exp_log (zero_lt_one.trans hi.1)).le
  have hroot : Tendsto (fun i => X i ^ (1 / 2 : ℝ)) l atTop :=
    (tendsto_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).comp hx
  apply tendsto_atTop_mono' l _ hroot
  filter_upwards [location_error hs B 0 hZ (1 / 2) (by norm_num), hX, hZ] with
    i he hX hZ
  have hpos : 0 < Z i := (mul_pos (zero_lt_one.trans hX.1)
    (Real.rpow_pos_of_pos (Real.log_pos hX.1) _)).trans_le hZ
  rw [Real.rpow_zero, one_div, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    show (-1 + 1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg (zero_le_one.trans hX.1.le)] at he
  exact (inv_le_inv₀ hpos (Real.rpow_pos_of_pos (zero_lt_one.trans hX.1) _)).mp he

theorem cubeBound.{w} : LocalWeightsSpec.cubeBoundStatement.{w} := by
  intro ι l t h P X R Z primes old ν μ useOld hs ho kind s hpos a b c B U ha hab hc _ hZ
  obtain ⟨A, hA, hband⟩ := band_parameters l t h P X R primes old ν μ useOld hs ho
  let n := Fintype.card (CubeVertex s) * 3
  let W := (2 : ℝ) ^ Fintype.card (CubeVertex s)
  let K₀ := (b - a) / a + 1
  let K₁ := 2 * ((s + 1 : ℕ) : ℝ) ^ (s + 1) + 1
  have ht := hs.1.1
  have hQ : QBound l t (fun i => (K₀ * W * K₁) * (1 + n * A i) ^ n) :=
    qBound_mul ht (qBound_const ht _) (qBound_pow ht
      (qBound_add ht (qBound_const ht 1) (qBound_mul ht (qBound_const ht (n : ℝ)) hA)) n)
  obtain ⟨C, hC, hQC⟩ := hQ
  refine ⟨C, hC, fun ε hε => ?_⟩
  let Cₑ := max U 0 + n + 2
  have hconst := qBound_le_prime hs.1 (qBound_const ht (a⁻¹ * W * (2 : ℝ) ^ n))
  have hZ' := hZ.mono fun _ => And.left
  filter_upwards [hband, hQC, hconst, (h_tendsto hs.1).eventually_ge_atTop (2 / c),
    (P_tendsto hs.1).eventually_ge_atTop 4, (location_tendsto hs B hZ').eventually_ge_atTop a⁻¹,
    location_error hs B Cₑ hZ' ε hε] with i hb hQ hconst hh hP hZ he
  intro E L V hE hsub hL hv
  let a' := a * Z i
  let b' := b * Z i
  have ha' : 1 ≤ a' := by
    dsimp [a']
    simpa [mul_inv_cancel₀ ha.ne'] using mul_le_mul_of_nonneg_left hZ ha.le
  have ha'pos := zero_lt_one.trans_le ha'
  have hzpos : 0 < Z i := lt_of_lt_of_le (inv_pos.mpr ha) hZ
  have hp : 0 < P i := by linarith
  have hab' : a' < b' := mul_lt_mul_of_pos_right hab hzpos
  have hL' : 2 ≤ L := by
    have hc' := mul_le_mul_of_nonneg_left hh hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at hc'
    exact hc'.trans hL
  have hLP : 0 < L := by linarith
  obtain ⟨K, hK, hKlen⟩ := WeightMom.integerWindowBound V (Set.Icc a' b') (P i ^ U)
    (Real.rpow_nonneg hp.le _) (fun z hz => ⟨(hLP.trans_le (hv.1 z hz).1).le, (hv.1 z hz).2⟩)
  have hrep : ∃ V' : ℝ → ℝ, Monotone V' ∧ ∀ z ∈ Set.Icc a' b', V' z = V z := by
    rcases hv.2 with ⟨v, _, hv⟩ | ⟨θ, hθ, hθeq⟩
    · exact ⟨fun _ => v, monotone_const, fun z hz => (hv z hz).symm⟩
    · exact ⟨fun z => θ * z, fun _ _ hr => mul_le_mul_of_nonneg_left hr hθ,
        fun z hz => (hθeq z hz).symm⟩
  obtain ⟨V', hmono, heq⟩ := hrep
  let M := if useOld then min (P i) (R i) else P i
  let r := (P i)⁻¹ + (if useOld then (R i)⁻¹ else 0)
  let prev := oldLaw useOld old μ i
  obtain ⟨hAi, hM, hMr, hprob, hcur, hold⟩ := hb
  have hr : 0 ≤ r := (inv_pos.mpr hM).le.trans hMr
  have hreal := realWindow_cube_bound s hpos a' b' ha' hab' E hE hsub L hL' K V' hmono
    (fun z hz => by rw [heq z hz]; exact ⟨(hv.1 z hz).1, (hKlen z hz).2⟩)
    kind (primes i) (ν i) prev (A i) M (2 * P i) hAi hM (by linarith) hprob hcur hold
  have hinterm :
      (∫ z in E, (intervalGowers s ⟨z, V z⟩ (centered kind (primes i) (ν i) prev)) ^
        (2 ^ s : ℕ) ∂locationMeasure) =
      ∫ z in E, (intervalGowers s ⟨z, V' z⟩ (centered kind (primes i) (ν i) prev)) ^
        (2 ^ s : ℕ) ∂locationMeasure := by
    apply setIntegral_congr_fun hE
    intro z hz
    dsimp only
    rw [heq z (hsub hz)]
  change _ ≤ Real.exp (t i ^ C) * (r + L⁻¹) + X i ^ (-1 + ε)
  rw [hinterm]
  apply hreal.trans
  have hK₀ : a'⁻¹ * (b' - a' + 1) ≤ K₀ := by
    have hai : a'⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos ha'
    dsimp [K₀]
    rw [mul_add, mul_one]
    have heq' : a'⁻¹ * (b' - a') = (b - a) / a := by
      dsimp [a', b']
      field_simp
    rw [heq']
    linarith
  have hK₀pos : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hmain : a'⁻¹ * (b' - a' + 1) *
        (W * ((((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + 2 * L⁻¹) + M⁻¹) *
          (1 + n * A i) ^ n)) ≤ Real.exp (t i ^ C) * (r + L⁻¹) := by
    have haux : ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (M⁻¹ + 2 * L⁻¹) + M⁻¹ ≤
        K₁ * (r + L⁻¹) := by
      have hnon : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ (s + 1) := by positivity
      have hle := mul_le_mul_of_nonneg_left
        (show M⁻¹ + 2 * L⁻¹ ≤ 2 * (r + L⁻¹) by linarith) hnon
      dsimp [K₁]
      nlinarith only [hle, hMr, inv_nonneg.mpr hLP.le]
    have hmain' : _ ≤ K₀ * (W * ((K₁ * (r + L⁻¹)) * (1 + n * A i) ^ n)) :=
      mul_le_mul hK₀
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haux
          (pow_nonneg (by positivity : 0 ≤ 1 + (n : ℝ) * A i) n)) (show 0 ≤ W by positivity))
        (by positivity) hK₀pos
    calc
      _ ≤ K₀ * (W * ((K₁ * (r + L⁻¹)) * (1 + n * A i) ^ n)) := hmain'
      _ = ((K₀ * W * K₁) * (1 + n * A i) ^ n) * (r + L⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hQ) (by positivity)
  have hKpow : (K + 1 : ℝ) ≤ P i ^ (max U 0 + 1) := by
    have hp1 : 1 ≤ P i := by linarith
    have hpu := Real.rpow_le_rpow_of_exponent_le hp1 (le_max_left U 0)
    have hlarge := Real.one_le_rpow hp1 (le_max_right U 0)
    have hmul := mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hp.le (max U 0))
    rw [Real.rpow_add hp, Real.rpow_one]
    nlinarith only [hK, hpu, hlarge, hmul]
  have herror : a'⁻¹ * ((K + 1 : ℝ) * (W * (2 * P i) ^ n)) ≤ X i ^ (-1 + ε) := by
    have hvp : a⁻¹ * W * (2 : ℝ) ^ n ≤ P i := (le_abs_self _).trans hconst
    calc
      _ = ((a⁻¹ * W * (2 : ℝ) ^ n) * ((K + 1 : ℝ) * P i ^ n)) / Z i := by
        dsimp [a']
        rw [mul_inv, mul_pow]
        ring
      _ ≤ (P i * (P i ^ (max U 0 + 1) * P i ^ n)) / Z i :=
        div_le_div_of_nonneg_right
          (mul_le_mul hvp (mul_le_mul_of_nonneg_right hKpow (by positivity)) (by positivity) hp.le)
          hzpos.le
      _ = P i ^ Cₑ / Z i := by
        dsimp [Cₑ]
        congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one (P i)]
        rw [← Real.rpow_natCast, ← Real.rpow_add hp, ← Real.rpow_add hp]
        congr 1
        ring
      _ ≤ _ := (le_abs_self _).trans he
  rw [mul_add, ← mul_assoc]
  exact add_le_add hmain herror

theorem negligibleCubes.{w} : LocalWeightsSpec.negligibleCubesStatement.{w} :=
  negligibleCubes_of_cubeBound cubeBound

private theorem intervalGowers_order_one (I : ShortInterval) (f : ℤ → ℝ) :
    intervalGowers 1 I (fun n => (f n : ℂ)) =
      |∑ n ∈ I.integers, f n| / (I.integers.card : ℝ) := by
  classical
  let C := intervalCubes 1 I
  let T := I.integers ×ˢ I.integers
  let e : (ℤ × (Fin 1 → ℤ)) ≃ ℤ × ℤ :=
    { toFun := fun c => (c.1, c.1 + c.2 0)
      invFun := fun q => (q.1, fun _ => q.2 - q.1)
      left_inv := fun c => Prod.ext rfl (funext fun j => by
        have hj : j = 0 := Subsingleton.elim _ _
        simp [hj])
      right_inv := fun q => Prod.ext rfl (by dsimp; omega) }
  have hv (ω : CubeVertex 1) : ω = ∅ ∨ ω = {0} := by
    by_cases h : (0 : Fin 1) ∈ ω
    · right
      ext i
      have he : i = 0 := Subsingleton.elim _ _
      simp [he, h]
    · left
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ h
  have hcube (c : ℤ × (Fin 1 → ℤ)) : c ∈ C ↔ e c ∈ T := by
    rcases c with ⟨x, h⟩
    change (x, h) ∈ intervalCubes 1 I ↔ (x, x + h 0) ∈ T
    rw [Cube.mem_intervalCubes, Finset.mem_product]
    refine ⟨fun h => ⟨by simpa using h ∅, by simpa using h {0}⟩, ?_⟩
    rintro ⟨hx, hh⟩ ω
    rcases hv ω with rfl | rfl <;> simpa using ‹_›
  have hcard : C.card = T.card := Finset.card_equiv e hcube
  have heq : (Finset.univ : Finset (CubeVertex 1)) = {∅, {0}} := by
    ext ω
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hv ω
  have hcorner (c : ℤ × (Fin 1 → ℤ)) :
      cornerProduct (fun _ n => (f n : ℂ)) c.1 c.2 =
      (f (e c).1 : ℂ) * (f (e c).2 : ℂ) := by
    unfold cornerProduct conjugateAt conjugate
    rw [heq, Finset.prod_insert (by simp), Finset.prod_singleton]
    change _ = (f c.1 : ℂ) * (f (c.1 + c.2 0) : ℂ)
    simp [Cube.position_empty, Cube.position_singleton]
  have hn :
      (intervalGowers 1 I (fun n => (f n : ℂ))) ^ 2 =
        ((∑ n ∈ I.integers, f n) / (I.integers.card : ℝ)) ^ 2 := by
    rw [show (2 : ℕ) = 2 ^ (1 : ℕ) by rfl, intervalGowers_pow_eq Nat.one_pos]
    unfold intervalCubeMean finiteAverage
    rw [Finset.expect_eq_sum_div_card]
    change ((∑ c ∈ C, cornerProduct (fun _ n => (f n : ℂ)) c.1 c.2) /
      (C.card : ℂ)).re = _
    simp_rw [hcorner]
    have heSum : (∑ x ∈ C, (f (e x).1 : ℂ) * (f (e x).2 : ℂ)) =
        ∑ x ∈ T, (f x.1 : ℂ) * (f x.2 : ℂ) :=
      Finset.sum_equiv e hcube (fun _ _ => rfl)
    rw [heSum, hcard, Finset.card_product, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, Nat.cast_mul, ← sq, ← sq, ← div_pow,
      ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, Complex.ofReal_re, pow_one]
  have hnn : 0 ≤ intervalGowers 1 I (fun n => (f n : ℂ)) :=
    Real.rpow_nonneg (Box.intervalCube_nonneg _ _ Nat.one_pos).2 _
  have hh := (sq_eq_sq_iff_abs_eq_abs _ _).mp hn
  simpa only [abs_of_nonneg hnn, abs_div, abs_of_nonneg (Nat.cast_nonneg I.integers.card : (0 : ℝ) ≤ _)] using hh

private theorem centered_absAverage_le (I : ShortInterval) (hI : 2 ≤ I.length)
    (D : ℤ → ℝ) (hD : ∀ n ∈ I.integers, 0 ≤ D n) :
    ((∑ n ∈ I.integers, ‖(D n : ℂ) - 1‖) / I.length) ≤
      4 + 2 * intervalGowers 1 I (fun n => (D n : ℂ) - 1) := by
  let f := fun n => D n - 1
  have hG : intervalGowers 1 I (fun n => (D n : ℂ) - 1) =
    |∑ n ∈ I.integers, f n| / I.integers.card := by
    simpa [f] using intervalGowers_order_one I f
  have hN := window_card_bounds I (by linarith)
  have hNpos : (0 : ℝ) < I.integers.card := by linarith [hN.1]
  have hV : 0 < I.length := by linarith
  have hrat : (I.integers.card : ℝ) / I.length ≤ 2 := (div_le_iff₀ hV).mpr (by linarith [hN.2])
  rw [hG]
  calc
    _ ≤ (∑ n ∈ I.integers, (D n + 1)) / I.length := by
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) hV.le
      intro n hn
      have hn' : ‖(D n : ℂ) - 1‖ = |D n - 1| := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one, Real.norm_eq_abs] using Complex.norm_real (D n - 1)
      rw [hn']
      exact (abs_sub _ _).trans_eq (by simp [abs_of_nonneg (hD n hn)])
    _ = (∑ n ∈ I.integers, f n) / I.length + 2 * ((I.integers.card : ℝ) / I.length) := by
      simp [f, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    _ ≤ _ := by
      have h₁ := div_le_div_of_nonneg_right (le_abs_self (∑ n ∈ I.integers, f n)) hV.le
      have h₂ := mul_le_mul_of_nonneg_left hrat
        (div_nonneg (abs_nonneg (∑ n ∈ I.integers, f n)) hNpos.le)
      rw [div_mul_div_cancel₀ hNpos.ne'] at h₂
      linarith

private def numeratorSup (T : Set IntegerSequence) (f : IntegerSequence) (S : Finset ℤ) : ℝ :=
  sSup (insert 0 ((fun B : IntegerSequence => ‖∑ n ∈ S, f n * B n‖) '' T))

private theorem numerator_bdd (T : Set IntegerSequence) (f : IntegerSequence) (S : Finset ℤ)
    (ht : ∀ B ∈ T, OneBoundedOnIntegers B) :
    BddAbove (insert 0 ((fun B : IntegerSequence => ‖∑ n ∈ S, f n * B n‖) '' T)) := by
  refine ⟨∑ n ∈ S, ‖f n‖, ?_⟩
  rintro r (rfl | ⟨B, hB, rfl⟩)
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ht B hB n)

private theorem testSup_eq (T : Set IntegerSequence) (f : IntegerSequence) (I : ShortInterval)
    (ht : ∀ B ∈ T, OneBoundedOnIntegers B) (hI : 0 < I.length) :
    testSup T I f = numeratorSup T f I.integers / I.length := by
  unfold testSup numeratorSup
  simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hI.le]
  have he : insert 0 ((fun B : IntegerSequence => ‖∑ n ∈ I.integers, f n * B n‖ / I.length) '' T) =
      (fun x : ℝ => x / I.length) ''
        (insert 0 ((fun B : IntegerSequence => ‖∑ n ∈ I.integers, f n * B n‖) '' T)) := by
    ext x
    simp [Set.mem_image, Set.mem_insert_iff]
  rw [he]
  let e : ℝ ≃o ℝ := OrderIso.mulRight₀ I.length⁻¹ (inv_pos.mpr hI)
  have eapp (x : ℝ) : e x = x / I.length := by
    rw [div_eq_mul_inv]
    rfl
  simpa only [eapp] using
    (e.map_csSup' (Set.insert_nonempty _ _) (numerator_bdd T f I.integers ht)).symm

private theorem testSup_le (T : Set IntegerSequence) (f : IntegerSequence) (I : ShortInterval)
    (ht : ∀ B ∈ T, OneBoundedOnIntegers B) (hI : 0 < I.length)
    (H : ℝ) (hH : 0 ≤ H)
    (hB : ∀ B ∈ T, ‖I.average (fun n => f n * B n)‖ ≤ H) :
    0 ≤ testSup T I f ∧ testSup T I f ≤ H := by
  constructor
  · rw [testSup_eq T f I ht hI]
    exact div_nonneg (le_csSup (numerator_bdd T f I.integers ht) (Set.mem_insert _ _)) hI.le
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨B, hB', rfl⟩)
    · exact hH
    · exact hB B hB'

private theorem measurable_integerWindow (V : ℝ → ℝ) (hV : Measurable V) :
    Measurable (fun z => (ShortInterval.mk z (V z)).integers) :=
  (measurable_of_countable (fun p : ℤ × ℤ => Finset.Ioc p.1 p.2)).comp
    (Int.measurable_floor.prodMk (measurable_id.add hV).floor)

private theorem aemeasurable_testSup (T : Set IntegerSequence) (f : IntegerSequence)
    (ht : ∀ B ∈ T, OneBoundedOnIntegers B) (V : ℝ → ℝ) (hV : Measurable V)
    (E : Set ℝ) (hE : MeasurableSet E) (hL : ∀ z ∈ E, 0 < V z) :
    AEMeasurable (fun z => testSup T ⟨z, V z⟩ f) (locationMeasure.restrict E) := by
  have hm := (measurable_of_countable (numeratorSup T f)).comp (measurable_integerWindow V hV)
  exact (hm.div hV).aemeasurable.congr (ae_restrict_of_forall_mem hE (fun z hz =>
    (testSup_eq T f ⟨z, V z⟩ ht (hL z hz)).symm))

private theorem location_measure_le (a b Z : ℝ) (ha : 0 < a) (hZ : 0 < Z)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b) (hab : a < b) :
    locationMeasure E ≤ ENNReal.ofReal ((b - a) / a) := by
  rw [locationMeasure, withDensity_apply _ hE]
  calc
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal (a * Z)⁻¹ := by
      apply lintegral_mono_ae
      exact ae_restrict_of_forall_mem hE fun z hz => ENNReal.ofReal_le_ofReal
        (inv_anti₀ (mul_pos ha hZ) (hsub hz).1)
    _ ≤ ENNReal.ofReal (a * Z)⁻¹ * volume (Set.Icc (a * Z) (b * Z)) := by
      rw [setLIntegral_const]
      exact mul_le_mul (le_refl _) (measure_mono (μ := volume) hsub) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      congr 1
      field_simp

private theorem le_add_inv_pow_mul_pow (x tau : ℝ) (hx : 0 ≤ x) (htau : 0 < tau)
    (k : ℕ) : x ≤ tau + (tau⁻¹) ^ k * x ^ (k + 1) := by
  by_cases h : x ≤ tau
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hbase : 1 ≤ tau⁻¹ * x := by
      rw [← div_eq_inv_mul, le_div_iff₀ htau, one_mul]
      exact (lt_of_not_ge h).le
    have hp := Real.one_le_rpow hbase (Nat.cast_nonneg k)
    rw [Real.rpow_natCast, mul_pow] at hp
    have hm := mul_le_mul_of_nonneg_left hp hx
    rw [mul_one] at hm
    exact (hm.trans_eq (by ring)).trans (le_add_of_nonneg_left htau.le)

private theorem exp_mul_neg_exp_le {T A C : ℝ} (hT : 2 ≤ T) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.exp (T ^ C) * Real.exp (-(T ^ (A + C + 1))) ≤ Real.exp (-(T ^ A)) := by
  have ht1 : 1 ≤ T := by linarith
  have hta := Real.rpow_le_rpow_of_exponent_le ht1 (show A ≤ A + C by linarith)
  have htc := Real.rpow_le_rpow_of_exponent_le ht1 (show C ≤ A + C by linarith)
  have hn : 0 ≤ T ^ (A + C) := Real.rpow_nonneg (by linarith) _
  rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add (by linarith : 0 < T), Real.rpow_one]
  nlinarith only [hta, htc, hn, mul_le_mul_of_nonneg_left hT hn]

private theorem cubePower_integrableOn (s : ℕ) (hs : 0 < s) (D : ℤ → ℝ)
    (V : ℝ → ℝ) (hV : Measurable V) (E : Set ℝ) (hE : MeasurableSet E)
    (hfin : locationMeasure E < ⊤) (a b : ℝ) (hsub : E ⊆ Set.Icc a b)
    (K : ℕ) (hL : ∀ z ∈ E, 0 ≤ V z ∧ (ShortInterval.mk z (V z)).integers.card ≤ K) :
    IntegrableOn (fun z => (intervalGowers s ⟨z, V z⟩ (fun n => (D n : ℂ) - 1)) ^ (2 ^ s : ℕ))
      E locationMeasure := by
  classical
  let N := fun z => (ShortInterval.mk z (V z)).integers.card
  let F := fun (p : ℕ × ℤ) => gridCubeMean s p.1 D p.2
  let g := fun z => F (N z, ⌊z⌋)
  have hm : Measurable g := (measurable_of_countable F).comp
    (((measurable_of_countable Finset.card).comp (measurable_integerWindow V hV)).prodMk
      Int.measurable_floor)
  let U := (Finset.range (K + 1)) ×ˢ Finset.Icc ⌊a⌋ ⌊b⌋
  have hf : IntegrableOn g E locationMeasure := by
    let : IsFiniteMeasure (locationMeasure.restrict E) := ⟨by simpa [hE] using hfin⟩
    apply Integrable.of_bound hm.aestronglyMeasurable (∑ p ∈ U, ‖F p‖)
    exact ae_restrict_of_forall_mem hE fun z hz =>
      Finset.single_le_sum (f := fun p => ‖F p‖) (s := U) (a := (N z, ⌊z⌋))
        (fun _ _ => norm_nonneg _)
        (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hL z hz).2), Finset.mem_Icc.mpr
            ⟨Int.floor_mono (hsub hz).1, Int.floor_mono (hsub hz).2⟩⟩)
  exact hf.congr_fun (fun z hz => gridCubeMean_eq s hs D ⟨z, V z⟩ (hL z hz).1) hE

private theorem localWeight_nonneg (kind : WeightKind)
    (primes : Finset ℕ) (ν : ℕ → ℝ) (prev : Option (Finset ℕ × (ℕ → ℝ)))
    (hν : IsProbabilityWeight primes ν)
    (hprev : ∀ r μ, prev = some (r, μ) → IsProbabilityWeight r μ) (n : ℕ) :
    0 ≤ localWeight kind primes ν prev n := by
  have hcur : 0 ≤ currentWeight primes ν n := by
    rw [Quant.current_weight_formula]
    exact Finset.sum_nonneg (fun p hp => mul_nonneg (hν.1 p hp) (ite_nonneg (Nat.cast_nonneg _) le_rfl))
  have hold : 0 ≤ previousWeight prev n := by
    cases h : prev with
    | none => exact zero_le_one
    | some data =>
      obtain ⟨r, μ⟩ := data
      have hh := hprev r μ h
      rw [Quant.previous_weight_formula.2]
      exact Finset.sum_nonneg (fun p hp => Finset.sum_nonneg (fun q hq =>
        mul_nonneg (mul_nonneg (hh.1 p hp) (hh.1 q hq)) (ite_nonneg (Nat.cast_nonneg _) le_rfl)))
  cases kind
  · exact hcur
  · exact hold
  · exact mul_nonneg hold hcur

private theorem controlled_isOneBounded {d : ℕ} {t C : ℝ} {B : IntegerSequence}
    (h : ControlledSpec.IsTestAt.{u,v} d t C B) :
    OneBoundedOnIntegers B := by
  intro n
  obtain ⟨N, j, hj, X, k, basis, F, hdim, hM, hL, hLip, hunit, p, rfl⟩ := h
  exact hunit _

private theorem controlledTests_of_dual.{w} (TestAt : ℕ → ℝ → ℝ → IntegerSequence → Prop)
    (hOne : ∀ {d t D B}, TestAt d t D B → OneBoundedOnIntegers B)
    (hQuant : ∀ {ι : Type w} (l : Filter ι) (t : ι → ℝ), Tendsto t l atTop →
      ∀ (d : ℕ) (D : ℝ), 0 < D → ∀ A : ℝ, 0 < A →
      ∃ Q : ι → ℝ, QBound l t Q ∧ ∀ᶠ i in l,
        0 ≤ Q i ∧ ∀ G, TestAt d (t i) D G →
          DualSpec.RealLengthEstimate (max 2 (d + 1)) (Real.exp (-(t i ^ (A + 1)))) (Q i) G) :
    LocalWeightsSpec.testFamilyStatement.{w} TestAt := by
  intro ι l t h P X R Z primes old ν μ useOld hs ho kind d D hD
    a b c B U ha hab hc hB hZ A hA
  let s := max 2 (d + 1)
  let p := 2 ^ s
  have hs' : 0 < s := zero_lt_two.trans_le (le_max_left _ _)
  have hp : 2 ≤ p := by
    dsimp [p]
    exact (show 2 ^ 1 ≤ 2 ^ s from Nat.pow_le_pow_right (by decide) hs').trans' (by norm_num)
  have ht := hs.1.1
  let ζ := fun i => Real.exp (-(t i ^ (A + 1)))
  obtain ⟨Q, hQ, hdual⟩ := hQuant l t ht d D hD A hA
  let q := fun i => Q i + 2
  have hq : QBound l t q := qBound_add ht hQ (qBound_const ht 2)
  obtain ⟨C, hC, hqbound⟩ := hq
  let τ := fun i => Real.exp (-(t i ^ (A + C + 1)))
  let amp := fun i => q i * ((τ i)⁻¹) ^ p
  have hτQ : QBound l t (fun i => (τ i)⁻¹) := by
    refine ⟨A + C + 1, by positivity, Eventually.of_forall fun i => ?_⟩
    simp [τ, Real.exp_neg]
  obtain ⟨F, hF, hAmp⟩ := qBound_mul ht ⟨C, hC, hqbound⟩ (qBound_pow ht hτQ p)
  have hexp : 0 < A + F + 1 := by positivity
  obtain ⟨K₁, hK₁, hG₁⟩ := negligibleCubes l t h P X R Z primes old ν μ useOld
    hs ho kind 1 Nat.one_pos a b c B U ha hab hc hB hZ (A + F + 1) hexp
  obtain ⟨Ks, hKs, hGs⟩ := negligibleCubes l t h P X R Z primes old ν μ useOld
    hs ho kind s hs' a b c B U ha hab hc hB hZ (A + F + 1) hexp
  obtain ⟨_, _, hband⟩ := band_parameters l t h P X R primes old ν μ useOld hs ho
  let Mloc := (b - a) / a
  have hMloc : 0 < Mloc := div_pos (sub_pos.mpr hab) ha
  refine ⟨5 * Mloc + (K₁ + Ks), by positivity, ?_⟩
  filter_upwards [hG₁, hGs, hqbound, hAmp, hband, hdual, ht.eventually_ge_atTop 2, hs.1.2.1,
    (h_tendsto hs.1).eventually_ge_atTop (2 / c),
    (location_tendsto hs B (hZ.mono fun _ => And.left)).eventually_ge_atTop 1] with
    i hG₁ hGs hqbound hAmp hband hdual hti hhp hh hZi
  intro E V T hE hsub hv htest
  have hL : 2 ≤ c * h i := by
    have ht := mul_le_mul_of_nonneg_left hh hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at ht
  have ht1 : 1 ≤ t i := by linarith
  have ht0 : 0 < t i := by linarith
  have hZpos : 0 < Z i := zero_lt_one.trans_le hZi
  have hvol := location_measure_le a b (Z i) ha hZpos E hE hsub hab
  change locationMeasure E ≤ ENNReal.ofReal Mloc at hvol
  have hfin := hvol.trans_lt ENNReal.ofReal_lt_top
  have hvolR : locationMeasure.real E ≤ Mloc := by
    unfold Measure.real
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
      (ENNReal.toReal_ofReal hMloc.le)
  let prev := oldLaw useOld old μ i
  let weight (n : ℤ) := localWeight kind (primes i) (ν i) prev n.toNat
  let f := centered kind (primes i) (ν i) prev
  have hweight (n : ℤ) : 0 ≤ weight n := localWeight_nonneg kind _ _ prev
    hband.2.2.2.1 (fun r m he => (hband.2.2.2.2.2 r m he).1) _
  have htestBounded : ∀ G ∈ T, OneBoundedOnIntegers G := fun G hG => hOne (htest G hG)
  have hζ : 0 < ζ i := Real.exp_pos _
  have hζ1 : ζ i < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos ht0 _))
  obtain ⟨hQnon, hdual⟩ := hdual
  have htestDual (G : IntegerSequence) (hG : G ∈ T) :
      DualSpec.RealLengthEstimate s (ζ i) (Q i) G := hdual G (htest G hG)
  obtain ⟨V', hV', heq⟩ : ∃ V' : ℝ → ℝ, Measurable V' ∧
      ∀ z ∈ locationRange (Z i) a b, V' z = V z := by
    rcases hv.2 with ⟨v, _, h⟩ | ⟨θ, _, h⟩
    · exact ⟨fun _ => v, measurable_const, fun z hz => (h z hz).symm⟩
    · exact ⟨fun z => θ * z, measurable_const.mul measurable_id, fun z hz => (h z hz).symm⟩
  let I z : ShortInterval := ⟨z, V' z⟩
  have hVL (z : ℝ) (hz : z ∈ E) : 2 ≤ (I z).length := by
    change 2 ≤ V' z
    rw [heq z (hsub hz)]
    exact hL.trans (hv.1 z (hsub hz)).1
  let g (j : ℕ) (z : ℝ) := intervalGowers j (I z) f
  have hnn (j : ℕ) (hj : 0 < j) (z : ℝ) : 0 ≤ g j z :=
    Real.rpow_nonneg (Box.intervalCube_nonneg _ _ hj).2 _
  let G₁ := fun z => (g 1 z) ^ 2
  let Gs := fun z => (g s z) ^ p
  have hG₁' : (∫ z in E, G₁ z ∂locationMeasure) ≤ K₁ * Real.exp (-(t i ^ (A + F + 1))) := by
    refine (setIntegral_congr_fun hE (g := fun z =>
      (intervalGowers 1 ⟨z, V z⟩ f) ^ (2 ^ (1 : ℕ) : ℕ)) ?_).le.trans (hG₁ E V hE hsub hv)
    intro z hz
    dsimp [G₁, g, I]
    rw [heq z (hsub hz)]
  have hGs' : (∫ z in E, Gs z ∂locationMeasure) ≤ Ks * Real.exp (-(t i ^ (A + F + 1))) := by
    refine (setIntegral_congr_fun hE (g := fun z =>
      (intervalGowers s ⟨z, V z⟩ f) ^ (2 ^ s : ℕ)) ?_).le.trans (hGs E V hE hsub hv)
    intro z hz
    dsimp [Gs, g, I, p]
    rw [heq z (hsub hz)]
  obtain ⟨J, _, hJ⟩ := WeightMom.integerWindowBound V' E (P i ^ U)
    (Real.rpow_nonneg (zero_le_one.trans hhp.2.le) _)
    (fun z hz => ⟨by linarith [hVL z hz], by rw [heq z (hsub hz)]; exact (hv.1 z (hsub hz)).2⟩)
  have hInt1 : IntegrableOn G₁ E locationMeasure :=
    cubePower_integrableOn 1 Nat.one_pos weight V' hV' E hE hfin _ _ hsub J hJ
  have hInts : IntegrableOn Gs E locationMeasure :=
    cubePower_integrableOn s hs' weight V' hV' E hE hfin _ _ hsub J hJ
  have hτpos : 0 < τ i := Real.exp_pos _
  have hτinv : 1 ≤ (τ i)⁻¹ := by
    dsimp [τ]
    rw [Real.exp_neg, inv_inv]
    exact Real.one_le_exp (Real.rpow_nonneg ht0.le _)
  have hpoint (z : ℝ) (hz : z ∈ E) :
      0 ≤ testSup T (I z) f ∧ testSup T (I z) f ≤
        (4 * ζ i + q i * τ i) + amp i * (G₁ z + Gs z) := by
    have hg₁ : g 1 z ≤ τ i + ((τ i)⁻¹) ^ p * G₁ z := by
      have h₁ := le_add_inv_pow_mul_pow (g 1 z) (τ i) (hnn 1 Nat.one_pos z) hτpos 1
      exact h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hτinv (one_le_two.trans hp)) (sq_nonneg _)) _)
    have hgs : g s z ≤ τ i + ((τ i)⁻¹) ^ p * Gs z := by
      have h₁ := le_add_inv_pow_mul_pow (g s z) (τ i) (hnn s hs' z) hτpos (p - 1)
      rw [Nat.sub_add_cancel (one_le_two.trans hp)] at h₁
      exact h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hτinv (Nat.sub_le _ _)) (pow_nonneg (hnn s hs' z) _)) _)
    have hq0 : 0 ≤ q i := by dsimp [q]; positivity
    have ha0 : 0 ≤ amp i := by dsimp [amp]; positivity
    have hF1 : 0 ≤ G₁ z := sq_nonneg _
    have hFs : 0 ≤ Gs z := pow_nonneg (hnn s hs' z) _
    apply testSup_le T f (I z) htestBounded (by linarith [hVL z hz])
    · positivity
    · intro G hG
      refine (htestDual G hG (I z) f (hVL z hz)).trans ?_
      have haBound : (∑ n ∈ (I z).integers, ‖f n‖) / (I z).length ≤ 4 + 2 * g 1 z :=
        centered_absAverage_le (I z) (hVL z hz) weight (fun n _ => hweight n)
      change ζ i * ((∑ n ∈ (I z).integers, ‖f n‖) / (I z).length) + Q i * g s z ≤ _
      calc
        _ ≤ ζ i * (4 + 2 * g 1 z) + Q i * g s z :=
          add_le_add_left (mul_le_mul_of_nonneg_left haBound hζ.le) _
        _ ≤ 4 * ζ i + 2 * g 1 z + Q i * g s z := by
          have h := mul_le_of_le_one_left (hnn 1 Nat.one_pos z) hζ1.le
          linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) by norm_num)]
        _ ≤ 4 * ζ i + 2 * (τ i + ((τ i)⁻¹) ^ p * G₁ z) +
              Q i * (τ i + ((τ i)⁻¹) ^ p * Gs z) :=
          add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hg₁ (by norm_num)) _)
            (mul_le_mul_of_nonneg_left hgs hQnon)
        _ ≤ _ := by
          dsimp only [amp, q]
          have h₁ := mul_nonneg hQnon hF1
          have h₂ := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hFs
          have h := mul_nonneg (pow_nonneg (inv_nonneg.mpr hτpos.le) p) (add_nonneg h₁ h₂)
          change 0 ≤ ((τ i)⁻¹) ^ p * (Q i * G₁ z + 2 * Gs z) at h
          linarith only [h]
  let H := fun z => (4 * ζ i + q i * τ i) + amp i * (G₁ z + Gs z)
  have hIntH : IntegrableOn H E locationMeasure :=
    (integrableOn_const hfin.ne).add ((hInt1.add hInts).const_mul _)
  have hmeas := aemeasurable_testSup T f htestBounded V' hV' E hE (fun z hz =>
    zero_lt_two.trans_le (hVL z hz))
  have hIntT : IntegrableOn (fun z => testSup T (I z) f) E locationMeasure :=
    hIntH.mono' hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem hE fun z hz =>
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (hpoint z hz).1] using (hpoint z hz).2))
  have hmono := setIntegral_mono_on hIntT hIntH hE (fun z hz => (hpoint z hz).2)
  change (∫ z in E, testSup T ⟨z, V z⟩ f ∂locationMeasure) ≤ _
  rw [setIntegral_congr_fun hE (g := fun z => testSup T (I z) f)
    (fun z hz => by dsimp [I]; rw [heq z (hsub hz)])]
  refine hmono.trans ?_
  dsimp only [H]
  have heInt : (∫ z in E, H z ∂locationMeasure) =
      locationMeasure.real E * (4 * ζ i + q i * τ i) +
        amp i * ((∫ z in E, G₁ z ∂locationMeasure) + ∫ z in E, Gs z ∂locationMeasure) := by
    exact (integral_add
      (f := fun _ : ℝ => 4 * ζ i + q i * τ i)
      (g := fun z => amp i * (G₁ z + Gs z))
      (integrableOn_const hfin.ne) ((hInt1.add hInts).const_mul _)).trans
        (by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, integral_const_mul, integral_add hInt1 hInts])
  change (∫ z in E, H z ∂locationMeasure) ≤ _
  rw [heInt]
  have hζdec : ζ i ≤ Real.exp (-(t i ^ A)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  have hqdec : q i * τ i ≤ Real.exp (-(t i ^ A)) :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hqbound) hτpos.le).trans
      (exp_mul_neg_exp_le hti hA.le hC.le)
  have hampdec : amp i * Real.exp (-(t i ^ (A + F + 1))) ≤ Real.exp (-(t i ^ A)) :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hAmp) (Real.exp_nonneg _)).trans
      (exp_mul_neg_exp_le hti hA.le hF.le)
  have hqpos : 0 ≤ q i := by dsimp [q]; positivity
  have hamppos : 0 ≤ amp i := by dsimp [amp]; positivity
  have hmass := mul_le_mul hvolR
    (show 4 * ζ i + q i * τ i ≤ 5 * Real.exp (-(t i ^ A)) by linarith only [hζdec, hqdec])
    (by positivity) hMloc.le
  have hinter :=
    mul_le_mul_of_nonneg_left (add_le_add hG₁' hGs') hamppos
  calc
    _ ≤ Mloc * (5 * Real.exp (-(t i ^ A))) +
        amp i * (K₁ * Real.exp (-(t i ^ (A + F + 1))) + Ks * Real.exp (-(t i ^ (A + F + 1)))) :=
      add_le_add hmass hinter
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hampdec (add_nonneg hK₁.le hKs.le)]

theorem controlledTests.{u,v,w} : LocalWeightsSpec.controlledTestsStatement.{u,v,w} := by
  apply controlledTests_of_dual ControlledSpec.IsTestAt.{u,v} (fun h => controlled_isOneBounded h)
  intro ι l t ht d D _ A hA
  let K := ⌈max D (A + 1)⌉₊
  have hD' : D ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hA' : A + 1 ≤ (K : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  obtain ⟨C, hC, hdual⟩ := Dual.parameter.{u,v} d K
  let Q := fun i => Real.exp (t i ^ C)
  have hQ : QBound l t Q := by
    refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
    exact Eventually.of_forall fun i => by simp [Q, Real.rpow_natCast]
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 2] with i hi
  refine ⟨Real.exp_nonneg _, fun G hG => ?_⟩
  let ζ := Real.exp (-(t i ^ (A + 1)))
  have hζ : 0 < ζ := Real.exp_pos _
  have hζ1 : ζ < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos (by linarith) _))
  have hζQ : ζ⁻¹ ≤ Real.exp (t i ^ K) := by
    dsimp [ζ]
    rw [Real.exp_neg, inv_inv, Real.exp_le_exp, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hA'
  refine (hdual (t i) ζ G hi hζ hζ1 hζQ ?_).1
  have hmono := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t i by linarith) hD'
  rw [Real.rpow_natCast] at hmono
  obtain ⟨N, j, hj, X, k, basis, F, hdim, hM, hLip, hdata⟩ := hG
  exact ⟨N, j, hj, X, k, basis, F, hdim.trans hmono, (fun x y z => by
      obtain ⟨r, hval, hh⟩ := hM x y z
      exact ⟨r, hval, hh.trans (Real.exp_le_exp.mpr hmono)⟩),
    hLip.trans (Real.exp_le_exp.mpr hmono), hdata⟩

open private reflectVertex estimate_of_tensors lipschitz_of_norm_le coefficient_growth
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient

private def TensorApprox (s T : ℕ) (B : IntegerSequence) (η : ℝ) : Prop :=
  ∃ f : Fin T → CubeVertex s → ℤ → ℂ,
    (∀ t w, w ≠ ∅ → ∀ n, ‖f t w n‖ ≤ 1) ∧
    ∀ (n : ℤ) (h : Fin s → ℤ),
      ‖B n - ∑ t, ∏ w ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
        f t w (position n h w)‖ ≤ η

private theorem tensors_of_test {N : NilpotentLieGroup.{u,v}} {j s T : ℕ}
    {X : FilteredNilmanifold N j} (F : X.Quotient → ℂ) (p : X.AdaptedPolynomial)
    (η : ℝ) (c : Fin T → ℂ)
    (φ : Fin T → CornerSpec.KnownVertex s → X.Quotient → ℂ)
    (hs : 0 < s) (hc : ∀ i, ‖c i‖ ≤ 1) (hφ : ∀ i w x, ‖φ i w x‖ ≤ 1)
    (ha : ∀ g, CornerSpec.IsGroupCube X g →
      ‖F (QuotientGroup.mk (g Finset.univ)) -
        ∑ i, c i * ∏ w, φ i w (CornerSpec.knownCorners g w)‖ ≤ η) :
    TensorApprox s T (ControlledSpec.orbit F p) η := by
  classical
  let q (n : ℤ) : X.Quotient := QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval X p n)
  let f (i : Fin T) (w : CubeVertex s) (n : ℤ) : ℂ :=
    if hw : w = ∅ then 1 else (if w = Finset.univ then c i else 1) *
      φ i (reflectVertex s ⟨w, hw⟩) (q n)
  refine ⟨f, fun i w hw n => ?_, fun n h => ?_⟩
  · simp only [f, dite_eq_right hw, norm_mul]
    have hcoef : ‖(if w = Finset.univ then c i else 1)‖ ≤ 1 := by split_ifs <;> simp [hc]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans (hφ _ _ _)
  · let G (w : CubeVertex s) :=
      FilteredNilmanifold.AdaptedPolynomial.eval X p
        ((n : ℝ) + ∑ i ∈ (Finset.univ \ w), (h i : ℝ))
    obtain ⟨C, hC, _, hpoly, hreflect⟩ := Corner.algebra N j s X
    have hG : CornerSpec.IsGroupCube X G :=
      (hC G).mp (hreflect _ (hpoly p (n : ℝ) (fun i => (h i : ℝ))))
    have htop : QuotientGroup.mk (G Finset.univ) = q n := by simp [G, q]
    have hterms (i : Fin T) :
        (∏ w ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅, f i w (position n h w)) =
          c i * ∏ w, φ i w (CornerSpec.knownCorners G w) := by
      have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
      let S := (Finset.univ : Finset (CubeVertex s)).erase ∅
      have hprod :
          (∏ w ∈ S, f i w (position n h w)) =
            (∏ w : {w : CubeVertex s // w ≠ ∅}, f i w (position n h w)) := by
        apply Finset.prod_subtype S (fun w => by simp [S])
      rw [hprod]
      have hterm (w : {w : CubeVertex s // w ≠ ∅}) :
          f i w (position n h w) =
            (if w.val = Finset.univ then c i else 1) *
              φ i (reflectVertex s w) (q (position n h w)) := by
        dsimp only [f]
        rw [dite_eq_right w.property]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib]
      have hc' : (∏ w : {w : CubeVertex s // w ≠ ∅},
          if w.val = Finset.univ then c i else 1) = c i := by
        let top : {w : CubeVertex s // w ≠ ∅} := ⟨Finset.univ, Finset.univ_nonempty.ne_empty⟩
        rw [Finset.prod_eq_single top]
        · simp [top]
        · intro w _ hw
          exact ite_eq_right fun he => hw (Subtype.ext he)
        · simp
      rw [hc']
      congr 1
      apply Fintype.prod_equiv (reflectVertex s) _ _
      intro w
      congr 1
      simp [G, q, CornerSpec.knownCorners, reflectVertex, position, Int.cast_sum,
        ← Finset.compl_eq_univ_sdiff]
    simpa only [hterms, htop, show ControlledSpec.orbit F p n = F (q n) by rfl] using ha G hG

private theorem uniform_test_tensors.{u,v} (d K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (t η : ℝ) (B : IntegerSequence),
      2 ≤ t → 0 < η → η < 1 → η⁻¹ ≤ Real.exp (t ^ K) →
      ControlledSpec.HasTestBounds.{u,v} d (t ^ K) (Real.exp (t ^ K)) (Real.exp (t ^ K)) B →
      ∃ T : ℕ, (T : ℝ) ≤ Real.exp (t ^ C) ∧ TensorApprox (max 2 (d + 1)) T B η := by
  classical
  let s := max 2 (d + 1)
  have hs : 2 ≤ s := le_max_left _ _
  have hcorn (j : Fin (d + 1)) := Corner.tensor.{u,v} j s (j.isLt.trans_le (le_max_right _ _))
  choose c hc using hcorn
  let C₁ := ∑ j, c j
  obtain ⟨C₂, _, hcount⟩ := coefficient_growth s C₁
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((5 : ℝ) ^ C₂) (show (1 : ℝ) < 2 by norm_num)
  let C := L + K * C₂ + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro t η B ht hη hη1 hηinv hB
  let D := t ^ K
  let M := Real.exp D
  let m := ⌈M / η⌉₊
  have ht1 : 1 ≤ t := by linarith
  have hD : 1 ≤ D := one_le_pow₀ ht1
  have hM : 1 ≤ M := Real.one_le_exp (zero_le_one.trans hD)
  have hm : M / η ≤ (m : ℝ) := Nat.le_ceil _
  have hmL : M ≤ m := ((le_div_iff₀ hη).2 (mul_le_of_le_one_right (by positivity) hη1.le)).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hM.trans hmL
  have hmU : (m : ℝ) ≤ 2 * (M / η) := by
    have hetaM : 1 ≤ M / η := (le_div_iff₀ hη).mpr (by linarith)
    have := Nat.ceil_lt_add_one (show 0 ≤ M / η by positivity)
    dsimp [m]
    linarith
  obtain ⟨N, j, hj, X, k, basis, F, hdim, hrat, hLip, hcont, hunit, p, rfl⟩ := hB
  let j' : Fin (d + 1) := ⟨j, by omega⟩
  have hratm : ChartSpec.RationalBasis basis.basis m := fun a b c => by
    obtain ⟨q, hq, hheight⟩ := hrat a b c
    exact ⟨q, hq, hheight.trans hmL⟩
  have hprec : η⁻¹ ≤ (m : ℝ) := 
    (show η⁻¹ ≤ M / η by simpa only [one_div] using
      div_le_div_of_nonneg_right hM hη.le).trans hm
  obtain ⟨T, a, φ, hT, ha, hφ, hx⟩ := hc j' N X k m basis F η hm1 hratm hunit
    (lipschitz_of_norm_le basis F hcont hunit (hLip.trans hmL)) hη hη1 hprec
  refine ⟨T, ?_, tensors_of_test F p η a φ (zero_lt_two.trans_le hs) ha hφ hx⟩
  have hC₁ : c j' ≤ C₁ := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
  have hbu := hT.trans (budget_mono (d := k) (M := m) le_rfl le_rfl hC₁ hm1)
  have hb1 : 1 ≤ CompletionAverageSpec.bound s := by
    unfold CompletionAverageSpec.bound
    exact one_le_pow₀ (by linarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s] : 1 ≤ 4 * (s : ℝ) + 4)
  have hb := hcount k m D M η hdim hm1 hM hη hη1 hmU
  have hlogs := Real.log_le_log (inv_pos.mpr hη) hηinv
  rw [Real.log_exp] at hlogs
  have hlogTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  let x := 1 + D + Real.log (2 * M / η)
  have hxN : 0 ≤ x := by
    have hratio : 1 ≤ 2 * M / η := (le_div_iff₀ hη).mpr (by linarith)
    exact add_nonneg (by linarith) (Real.log_nonneg hratio)
  have hxU : x ≤ 5 * D := by
    dsimp [x, M]
    rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hη.ne'),
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    linarith
  have hxP : x ^ C₂ ≤ t ^ C := by
    calc
      _ ≤ (5 * D) ^ C₂ := pow_le_pow_left₀ hxN hxU _
      _ = (5 : ℝ) ^ C₂ * t ^ (K * C₂) := by rw [mul_pow, ← pow_mul]
      _ ≤ t ^ L * t ^ (K * C₂) := mul_le_mul_of_nonneg_right
        (hL.le.trans (pow_le_pow_left₀ (by norm_num) ht _)) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ ht1 (by dsimp [C]; omega)
  have hbuR : (T : ℝ) ≤ (RationalOpsSpec.iteratedBudget k m C₁ : ℝ) := by exact_mod_cast hbu
  refine hbuR.trans ((?_ : _ ≤ 2 * (RationalOpsSpec.iteratedBudget k m C₁ : ℝ) *
    CompletionAverageSpec.bound s).trans (hb.trans (Real.exp_le_exp.mpr hxP)))
  nlinarith only [mul_le_mul_of_nonneg_left hb1
    (show 0 ≤ (2 : ℝ) * RationalOpsSpec.iteratedBudget k m C₁ by positivity)]

private theorem norm_prod_approx {m : ℕ} (a b : Fin m → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 2) (hd : ∀ i, ‖a i - b i‖ ≤ η) :
    ‖(∏ i, a i) - ∏ i, b i‖ ≤ m * (2 : ℝ)^m * η := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    let A := ∏ i : Fin m, a i.succ
    let B := ∏ i : Fin m, b i.succ
    have htail := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hd i.succ)
    have hB : ‖B‖ ≤ (2 : ℝ)^m := by
      dsimp [B]
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i.succ)).trans_eq
        (by simp)
    change ‖a 0 * A - b 0 * B‖ ≤ _
    rw [show a 0 * A - b 0 * B = a 0 * (A - B) + (a 0 - b 0) * B by ring]
    calc
      _ ≤ ‖a 0 * (A - B)‖ + ‖(a 0 - b 0) * B‖ := norm_add_le _ _
      _ ≤ m * (2 : ℝ)^m * η + η * (2 : ℝ)^m := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (ha 0)).trans htail)
          (mul_le_mul (hd 0) hB (norm_nonneg _) hη)
      _ ≤ _ := by
        push_cast
        rw [pow_succ]
        nlinarith only [show 0 ≤ ((m : ℝ) + 1) * (2 : ℝ)^m * η by positivity]

private theorem tensorApprox_product {s m : ℕ} (hs : 0 < s) (a : Fin m → IntegerSequence)
    (T : Fin m → ℕ) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 1)
    (ha : ∀ i, OneBoundedOnIntegers (a i))
    (happ : ∀ i, TensorApprox s (T i) (a i) η) :
    TensorApprox s (Fintype.card (∀ i, Fin (T i))) (fun n => c * ∏ i, a i n)
      (m * (2 : ℝ)^m * η) := by
  classical
  choose f hf happrox using happ
  let E := (Finset.univ : Finset (CubeVertex s)).erase ∅
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have htop : (Finset.univ : CubeVertex s) ∈ E := by
    simp [E, Finset.univ_nonempty.ne_empty]
  let e := Fintype.equivFin (∀ i, Fin (T i))
  let g (t : ∀ i, Fin (T i)) (w : CubeVertex s) (n : ℤ) :=
    (if w = Finset.univ then c else 1) * ∏ i, f i (t i) w n
  refine ⟨fun t => g (e.symm t), ?_, ?_⟩
  · intro t w hw n
    dsimp only [g]
    rw [norm_mul, norm_prod]
    have hcoef : ‖(if w = Finset.univ then c else 1)‖ ≤ 1 := by split_ifs <;> simp [hc]
    refine (mul_le_of_le_one_left (by positivity) hcoef).trans ?_
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _ w hw n)).trans_eq
      (by simp)
  · intro n h
    let B (i : Fin m) := ∑ t, ∏ w ∈ E, f i t w (position n h w)
    have hB (i : Fin m) : ‖B i‖ ≤ 2 := by
      calc
        _ = ‖a i n + (B i - a i n)‖ := by congr 1; ring
        _ ≤ ‖a i n‖ + ‖B i - a i n‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_sub_rev]
          linarith only [ha i n, happrox i n h, hη1]
    have he :
        (∑ t, ∏ w ∈ E, g (e.symm t) w (position n h w)) = c * ∏ i, B i := by
      have hterm (t : ∀ i, Fin (T i)) :
          (∏ w ∈ E, g t w (position n h w)) =
            c * ∏ i, ∏ w ∈ E, f i (t i) w (position n h w) := by
        simp only [g, Finset.prod_mul_distrib, Finset.prod_comm (s := E) (t := Finset.univ)]
        rw [Finset.prod_eq_single Finset.univ]
        · simp
        · exact fun _ _ hw => ite_eq_right hw
        · exact fun h => (h htop).elim
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      unfold B
      rw [Finset.prod_univ_sum]
      apply Finset.sum_equiv e.symm
      · simp
      · simp
    change ‖c * (∏ i, a i n) - ∑ t, ∏ w ∈ E, g (e.symm t) w (position n h w)‖ ≤ _
    rw [he, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      (norm_prod_approx (fun i => a i n) B η hη (fun i => ha i n) hB
        (fun i => happrox i n h))

theorem controlledProducts.{u,v,w} : LocalWeightsSpec.controlledProductsStatement.{u,v,w} := by
  intro m
  apply controlledTests_of_dual (IsProductTestAt.{u,v} m)
  · intro d t D B h n
    obtain ⟨c, f, hc, hf, happ⟩ := h
    rw [happ, norm_mul, Complex.norm_prod]
    have h := Finset.prod_le_prod₀ (f := fun i => ‖f i n‖) (g := fun _ => (1 : ℝ))
      (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun i _ => controlled_isOneBounded (hf i) n)
    rw [Finset.prod_const_one] at h
    exact (mul_le_of_le_one_left (by positivity) hc).trans h
  · intro ι l t ht d D _ A hA
    let s := max 2 (d + 1)
    have hs : 2 ≤ s := le_max_left _ _
    let ζ := fun i => Real.exp (-(t i ^ (A + 1)))
    let J := ((m : ℝ) + 1) * (2 : ℝ)^m
    let η := fun i => ζ i / J
    have hJ : 1 ≤ J := by
      dsimp [J]
      exact one_le_mul_of_one_le_of_one_le (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
        (one_le_pow₀ (by norm_num))
    have hJpos : 0 < J := zero_lt_one.trans_le hJ
    have hprec : QBound l t (fun i => (η i)⁻¹) := by
      have hQ : QBound l t (fun i => Real.exp (t i ^ (A + 1))) :=
        ⟨A + 1, by positivity, Eventually.of_forall fun _ => abs_of_nonneg (Real.exp_nonneg _) |>.le⟩
      have he (i : ι) : (η i)⁻¹ = J * Real.exp (t i ^ (A + 1)) := by
        dsimp [η, ζ]
        rw [inv_div, Real.exp_neg, div_eq_mul_inv, inv_inv]
      simpa only [he] using qBound_mul ht (qBound_const ht J) hQ
    obtain ⟨H, hH, hprec⟩ := hprec
    let K := ⌈max D H⌉₊
    have hD' : D ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have hH' : H ≤ (K : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    obtain ⟨C, hC, hT⟩ := uniform_test_tensors.{u,v} d K
    let Q := fun i => (2 * CompletionAverageSpec.bound s) * (Real.exp (t i ^ C)) ^ m
    have hCQ : QBound l t (fun i => Real.exp (t i ^ C)) :=
      ⟨(C : ℝ), by exact_mod_cast hC, Eventually.of_forall fun _ => by simp [Real.rpow_natCast]⟩
    have hQ : QBound l t Q := qBound_mul ht (qBound_const ht _) (qBound_pow ht hCQ m)
    refine ⟨Q, hQ, ?_⟩
    filter_upwards [ht.eventually_ge_atTop 2, hprec] with i hi hprec
    have ht1 : 1 ≤ t i := by linarith
    have ht0 : 0 < t i := by linarith
    have hζ0 : 0 < ζ i := Real.exp_pos _
    have hζ1 : ζ i < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos ht0 _))
    have hη0 : 0 < η i := div_pos hζ0 hJpos
    have hηζ : η i ≤ ζ i := div_le_self hζ0.le hJ
    have hη1 : η i < 1 := hηζ.trans_lt hζ1
    have hηprec : (η i)⁻¹ ≤ Real.exp (t i ^ K) := by
      have hHR := Real.rpow_le_rpow_of_exponent_le ht1 hH'
      rw [Real.rpow_natCast] at hHR
      exact ((le_abs_self _).trans hprec).trans (Real.exp_le_exp.mpr hHR)
    have hκ := Real.rpow_le_rpow_of_exponent_le ht1 hD'
    rw [Real.rpow_natCast] at hκ
    refine ⟨by dsimp [Q, CompletionAverageSpec.bound]; positivity, ?_⟩
    intro B hB
    obtain ⟨c, f, hc, hf, happ⟩ := hB
    have hnorm : ∀ j, OneBoundedOnIntegers (f j) := fun j => controlled_isOneBounded (hf j)
    have htest (j : Fin m) : ControlledSpec.HasTestBounds.{u,v} d (t i ^ K)
        (Real.exp (t i ^ K)) (Real.exp (t i ^ K)) (f j) := by
      obtain ⟨N, k, hk, X, n, basis, F, hdim, hM, hLip, hdata⟩ := hf j
      exact ⟨N, k, hk, X, n, basis, F, hdim.trans hκ, (fun a b z => by
          obtain ⟨r, hval, hh⟩ := hM a b z
          exact ⟨r, hval, hh.trans (Real.exp_le_exp.mpr hκ)⟩),
        hLip.trans (Real.exp_le_exp.mpr hκ), hdata⟩
    choose Ns hNs hApprox using (fun j => hT (t i) (η i) (f j) hi hη0 hη1 hηprec (htest j))
    have happrox := tensorApprox_product (zero_lt_two.trans_le hs) f Ns (η i) hη0.le hη1.le
      c hc hnorm hApprox
    rw [← show B = (fun n => c * ∏ j, f j n) from funext happ] at happrox
    obtain ⟨F, hF, hApx⟩ := happrox
    have hηm : (m : ℝ) * (2 : ℝ)^m * η i ≤ ζ i := by
      calc
        _ ≤ J * η i := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hη0.le
        _ = ζ i := by dsimp [η]; field_simp
    have hcard :
        (Fintype.card (∀ j, Fin (Ns j)) : ℝ) ≤ (Real.exp (t i ^ C)) ^ m := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin, Nat.cast_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hNs j)).trans_eq (by simp)
    apply (estimate_of_tensors s _ B (ζ i) F hs hζ0.le hF
      (fun n h => (hApx n h).trans hηm) (Q := Q i) ?_).1
    calc
      _ = (2 * CompletionAverageSpec.bound s) * (Fintype.card (∀ j, Fin (Ns j)) : ℝ) := by ring
      _ ≤ Q i := mul_le_mul_of_nonneg_left hcard (by unfold CompletionAverageSpec.bound; positivity)

/-- Length assumptions in the coordinate obtained by dividing the endpoints
by a positive product of labels. -/
theorem windowLength_divide (Z a b δ L U : ℝ) (V : ℝ → ℝ) (hδ : 0 < δ)
    (hV : WindowLength Z a b (δ * L) (δ * U) V) :
    WindowLength (Z / δ) a b L U (fun z => V (δ * z) / δ) := by
  obtain ⟨hendpoint, _, hshape⟩ := WeightMom.rescaledLocationWindow Z a b δ V hδ
  refine ⟨fun z hz => ?_, hshape hV.2⟩
  obtain ⟨hlo, hhi⟩ := hV.1 _ ((hendpoint z).1 hz)
  exact ⟨(le_div_iff₀ hδ).2 (by simpa only [mul_comm] using hlo),
    (div_le_iff₀ hδ).2 (by simpa only [mul_comm] using hhi)⟩

end

end LocalUniformity.LocalWeights
