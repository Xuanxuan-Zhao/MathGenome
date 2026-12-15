import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRadialLoss
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

open scoped BigOperators Topology
open Filter Finset

namespace OrdinaryV89.AffineRadialLoss

noncomputable section

abbrev primeLoss := radialPrimeLoss
abbrev majorant := radialMajorant
abbrev mean := radialMean
abbrev prefixAverage := radialPrefixAverage

private def localFactor (b : ArithmeticSequence) (p n : ℕ) : ℝ :=
  1 - (1 - ‖b p‖) * (if p ∣ n ∧ ¬ p ^ 2 ∣ n then 1 else 0)

private theorem localFactor_bounds (b : ArithmeticSequence) (hb : OneBounded b)
    {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0 ≤ localFactor b p n ∧ localFactor b p n ≤ 1 := by
  unfold localFactor
  split <;> simp_all [norm_nonneg, hb p hp.pos]

private theorem localFactor_modEq (b : ArithmeticSequence) {p m n : ℕ}
    (h : m ≡ n [MOD p ^ 2]) : localFactor b p m = localFactor b p n := by
  have hd : p ∣ p ^ 2 := by rw [pow_two]; exact dvd_mul_right _ _
  simp only [localFactor, h.dvd_iff hd, h.dvd_iff (dvd_refl _)]

private theorem majorant_bounds (b : ArithmeticSequence) (hb : OneBounded b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    0 ≤ majorant b S n ∧ majorant b S n ≤ 1 := by
  change 0 ≤ ∏ p ∈ S, localFactor b p n ∧ (∏ p ∈ S, localFactor b p n) ≤ 1
  exact ⟨prod_nonneg (fun p hp => (localFactor_bounds b hb (hS p hp) n).1),
    prod_le_one₀ (fun p hp => (localFactor_bounds b hb (hS p hp) n).1)
      (fun p hp => (localFactor_bounds b hb (hS p hp) n).2)⟩

private theorem majorant_periodic (b : ArithmeticSequence) (S : Finset ℕ) :
    Function.Periodic (majorant b S) (∏ p ∈ S, p ^ 2) := by
  intro n
  apply prod_congr rfl
  intro p hp
  change localFactor b p _ = localFactor b p _
  apply localFactor_modEq
  have hd := dvd_prod_of_mem (fun p : ℕ => p ^ 2) hp
  simpa only [add_zero] using (Nat.ModEq.refl n).add hd.modEq_zero_nat

theorem majorant_bound_periodic : AffineRadialLossSpec.majorantStatement := by
  classical
  intro b hb hm S hS
  refine ⟨?_, majorant_periodic b S⟩
  induction S using Finset.induction_on with
  | empty =>
    intro n hn
    simpa [radialMajorant] using hb n hn
  | @insert p S hpS ih =>
    have hp := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    intro n hn
    change ‖b n‖ ≤ ∏ q ∈ insert p S, localFactor b q n
    rw [prod_insert hpS]
    by_cases hd : p ∣ n ∧ ¬ p ^ 2 ∣ n
    · obtain ⟨k, rfl⟩ := hd.1
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hpk : p.Coprime k := hp.coprime_iff_not_dvd.mpr fun h =>
        hd.2 (by simpa [pow_two] using Nat.mul_dvd_mul_left p h)
      have hprod : (∏ q ∈ S, localFactor b q (p * k)) = ∏ q ∈ S, localFactor b q k := by
        apply prod_congr rfl
        intro q hq
        have hqp : q.Coprime p :=
          (hS' q hq).coprime_iff_not_dvd.mpr fun h =>
            hpS (((Nat.prime_dvd_prime_iff_eq (hS' q hq) hp).mp h) ▸ hq)
        have hq₁ : q ∣ p * k ↔ q ∣ k :=
          ⟨hqp.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
        have hq₂ : q ^ 2 ∣ p * k ↔ q ^ 2 ∣ k :=
          ⟨(hqp.pow_left 2).dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
        simp only [localFactor, hq₁, hq₂]
      rw [hm.2 p k hp.pos hk hpk, norm_mul, hprod]
      have hfac : localFactor b p (p * k) = ‖b p‖ := by
        rw [localFactor, ite_eq_left hd, mul_one, sub_sub_cancel]
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (ih hS' k hk) (norm_nonneg (b p))
    · have hfac : localFactor b p n = 1 := by rw [localFactor, ite_eq_right hd, mul_zero, sub_zero]
      rw [hfac, one_mul]
      exact ih hS' n hn

private def localLoss (b : ArithmeticSequence) (p : ℕ) : ℝ :=
  (1 - ‖b p‖) * (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2)

private theorem localLoss_bounds (b : ArithmeticSequence) (hb : OneBounded b)
    {p : ℕ} (hp : p.Prime) :
    (1 - ‖b p‖) / (p : ℝ) / 2 ≤ localLoss b p ∧ localLoss b p ≤ 1 := by
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < p := by linarith
  have hd : 0 ≤ 1 - ‖b p‖ := sub_nonneg.mpr (hb p hp.pos)
  have hmid : 1 / (p : ℝ) / 2 ≤ 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h₂ hpos.le
    field_simp
    nlinarith
  have hup : 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 ≤ 1 := by
    have h : 1 / (p : ℝ) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    linarith [show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity]
  constructor
  · simpa [localLoss, div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hmid hd
  · change (1 - ‖b p‖) * _ ≤ 1
    linarith [mul_le_mul_of_nonneg_left hup hd, norm_nonneg (b p)]

theorem meanVanishes : AffineRadialLossSpec.meanVanishesStatement := by
  intro b hb hd
  have hnonneg (n : ℕ) : 0 ≤ radialPrimeLoss b n := by
    unfold radialPrimeLoss
    split
    · exact div_nonneg (sub_nonneg.mpr (hb n (by assumption : n.Prime).pos)) (Nat.cast_nonneg _)
    · exact le_rfl
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hd
  let S (B : ℕ) := (range B).filter Nat.Prime
  have hbound (B : ℕ) : (∑ p ∈ range B, radialPrimeLoss b p) / 2 ≤
      ∑ p ∈ S B, localLoss b p := by
    simp only [div_eq_mul_inv, sum_mul]
    rw [← sum_filter_add_sum_filter_not (range B) Nat.Prime]
    have hz : (∑ p ∈ (range B).filter (fun p => ¬p.Prime), radialPrimeLoss b p * 2⁻¹) = 0 :=
      sum_eq_zero fun p hp => by simp [radialPrimeLoss, (mem_filter.mp hp).2]
    rw [hz, add_zero]
    exact sum_le_sum (fun p hp => by
      have hprime := (mem_filter.mp hp).2
      simpa [radialPrimeLoss, hprime, div_eq_mul_inv] using (localLoss_bounds b hb hprime).1)
  have hsum' : Tendsto (fun B => ∑ p ∈ S B, localLoss b p) atTop atTop :=
    tendsto_atTop_mono hbound (by
      simpa [div_eq_mul_inv, mul_comm] using hsum.const_mul_atTop (by norm_num : 0 < (2 : ℝ)⁻¹))
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp ?_ ?_
  · intro B
    exact prod_nonneg (fun p hp => sub_nonneg.mpr (localLoss_bounds b hb (mem_filter.mp hp).2).2)
  · intro B
    change (∏ p ∈ S B, (1 - localLoss b p)) ≤ Real.exp (-(∑ p ∈ S B, localLoss b p))
    rw [← sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun p hp => sub_nonneg.mpr (localLoss_bounds b hb (mem_filter.mp hp).2).2)
      (fun p _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-localLoss b p))

private theorem sum_prefix_eq_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ LocalUniformity.initialSegment N, f n) = ∑ n ∈ range N, f (n + 1) := by
  have h : LocalUniformity.initialSegment N = Ico 1 (N + 1) := by
    ext n
    simp [LocalUniformity.initialSegment]
  rw [h, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [Nat.add_comm 1]

private theorem sum_prefix_zmod (M : ℕ) [NeZero M] (G : ZMod M → ℝ) :
    (∑ n ∈ LocalUniformity.initialSegment M, G (n : ZMod M)) = ∑ z, G z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [sum_prefix_eq_range]
  calc
    (∑ n ∈ range M, G ((n + 1 : ℕ) : ZMod M)) = ∑ n ∈ range M, G (n : ZMod M) := by
      have h₁ := sum_range_succ' (fun n : ℕ => G (n : ZMod M)) M
      have h₂ := sum_range_succ (fun n : ℕ => G (n : ZMod M)) M
      rw [ZMod.natCast_self] at h₂
      apply add_right_cancel (b := G 0)
      simpa only [Nat.cast_zero] using h₁.symm.trans h₂
    _ = ∑ z, G z := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem localFactor_at_residue (b : ArithmeticSequence) (p : ℕ) [NeZero (p ^ 2)] (n : ℕ) :
    localFactor b p (n : ZMod (p ^ 2)).val = localFactor b p n :=
  localFactor_modEq b ((ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _))

private theorem local_sum (b : ArithmeticSequence) {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime) :
    ∑ z : ZMod (p ^ 2), localFactor b p z.val =
      (p : ℝ) ^ 2 - (1 - ‖b p‖) * ((p : ℝ) - 1) := by
  classical
  rw [← sum_prefix_zmod]
  simp_rw [localFactor_at_residue, localFactor]
  have hcount (n : ℕ) :
      (if p ∣ n ∧ ¬ p ^ 2 ∣ n then (1 : ℝ) else 0) =
        (if p ∣ n then 1 else 0) - (if p ^ 2 ∣ n then 1 else 0) := by
    have hd : p ∣ p ^ 2 := by rw [pow_two]; exact dvd_mul_right _ _
    by_cases h : p ^ 2 ∣ n <;> simp [h, fun h' => (hd.trans h' : p ∣ n)]
  simp_rw [hcount, mul_sub]
  simp only [LocalUniformity.initialSegment, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  have hc (q : ℕ) :
      (∑ n ∈ Icc 1 (p ^ 2), if q ∣ n then (1 : ℝ) else 0) = ((p ^ 2 / q : ℕ) : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have he : Icc 1 (p ^ 2) = Ioc 0 (p ^ 2) := by
      ext n
      simp [Nat.succ_le_iff]
    rw [he, Nat.Ioc_filter_dvd_card_eq_div]
  rw [hc, hc, pow_two, Nat.mul_div_cancel _ hp.pos, Nat.div_self (Nat.mul_pos hp.pos hp.pos)]
  push_cast
  ring

private theorem majorant_period_sum (b : ArithmeticSequence) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    radialPrefixAverage (majorant b S) (∏ p ∈ S, p ^ 2) = mean b S := by
  classical
  let m (p : S) := (p.val : ℕ) ^ 2
  let M := ∏ p : S, m p
  have hM : M = ∏ p ∈ S, p ^ 2 := by
    dsimp only [M]
    rw [Finset.univ_eq_attach]
    exact Finset.prod_attach S (fun p => p ^ 2)
  have hm (p : S) : 0 < m p := pow_pos (hS p p.property).pos _
  have hc : Pairwise (fun p q => (m p).Coprime (m q)) := by
    intro p q hpq
    apply Nat.Coprime.pow _ _
    exact (hS p p.property).coprime_iff_not_dvd.mpr fun h =>
      hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hS p p.property) (hS q q.property)).mp h))
  let : NeZero M := ⟨prod_ne_zero_iff.mpr fun p _ => (hm p).ne'⟩
  let (p : S) : NeZero (m p) := ⟨(hm p).ne'⟩
  obtain ⟨e, he, _⟩ := OrdinaryV89.ApCrt.coprimeCoordinates m hm hc
  let G (z : ZMod M) := ∏ p : S, localFactor b p (e z p).val
  have hG (n : ℕ) : G (n : ZMod M) = majorant b S n := by
    have hen (p : S) : e (n : ZMod M) p = (n : ZMod (m p)) := by
      simpa only [Int.cast_natCast] using he (n : ℤ) p
    simp only [G, hen, m, localFactor_at_residue]
    change (∏ p : S, localFactor b p n) = ∏ p ∈ S, localFactor b p n
    rw [Finset.univ_eq_attach]
    exact Finset.prod_attach S (fun p => localFactor b p n)
  change (∑ n ∈ LocalUniformity.initialSegment _, majorant b S n) / _ = _
  rw [← hM]
  simp_rw [← hG]
  rw [sum_prefix_zmod M G]
  have heq : ∑ z, G z = ∏ p : S, ∑ y : ZMod (m p), localFactor b p y.val := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
  rw [heq]
  change (∏ p : S, ∑ y : ZMod (m p), localFactor b p y.val) / (M : ℝ) = _
  simp only [M, Nat.cast_prod, ← Finset.prod_div_distrib]
  change (∏ p : S, (∑ y : ZMod (m p), localFactor b p y.val) / (m p : ℝ)) =
    ∏ p ∈ S, (1 - localLoss b p)
  rw [← Finset.prod_attach S (fun p => 1 - localLoss b p), ← Finset.univ_eq_attach]
  apply prod_congr rfl
  intro p _
  change (∑ y : ZMod (p.val ^ 2), localFactor b p y.val) / ((p.val ^ 2 : ℕ) : ℝ) = _
  rw [local_sum b (hS p p.property)]
  simp only [Nat.cast_pow, localLoss]
  have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast (hS p p.property).ne_zero
  field_simp

private theorem periodic_prefix_limit {f : ℕ → ℝ} {M : ℕ} (hM : 0 < M)
    (hper : Function.Periodic f M) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    Tendsto (radialPrefixAverage f) atTop (𝓝 (radialPrefixAverage f M)) := by
  let g (n : ℕ) := f (n + 1)
  let A := ∑ i ∈ range M, g i
  let R (N : ℕ) := ∑ i ∈ range (N % M), g i
  have hg : Function.Periodic g M := fun n => by
    simpa only [g, Nat.add_right_comm] using hper (n + 1)
  have hblock (k : ℕ) : (∑ i ∈ range (k * M), g i) = (k : ℝ) * A := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      exact sum_congr rfl fun i _ => by
        rw [Nat.add_comm]
        exact hg.nat_mul k i
  have hR : Tendsto (fun N : ℕ => R N / (N : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)) ?_ ?_
    · intro N
      exact div_nonneg (sum_nonneg fun i _ => (hf (i + 1)).1) (Nat.cast_nonneg _)
    · intro N
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      calc
        R N ≤ ∑ _i ∈ range (N % M), (1 : ℝ) := sum_le_sum fun i _ => (hf (i + 1)).2
        _ ≤ (M : ℝ) := by simpa using (show ((N % M : ℕ) : ℝ) ≤ M by exact_mod_cast (Nat.mod_lt N hM).le)
  have hmain : Tendsto (fun N : ℕ => (1 - (N % M : ℕ) / (N : ℝ)) * (A / (M : ℝ)))
      atTop (𝓝 (A / (M : ℝ))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hM)).mul_const
      (A / (M : ℝ))
  rw [radialPrefixAverage, sum_prefix_eq_range]
  change Tendsto (radialPrefixAverage f) atTop (𝓝 (A / (M : ℝ)))
  refine (by simpa using hmain.add hR : Tendsto _ atTop (𝓝 (A / (M : ℝ)))).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hdecomp : N / M * M + N % M = N := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N M
  have hsum : (∑ i ∈ range N, g i) = (N / M : ℕ) * A + R N := by
    conv_lhs => rw [← hdecomp, sum_range_add, hblock]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [Nat.add_comm]
      exact hg.nat_mul (N / M) i
  rw [radialPrefixAverage, sum_prefix_eq_range]
  change _ = (∑ i ∈ range N, g i) / (N : ℝ)
  rw [hsum]
  have hcast : ((N / M : ℕ) : ℝ) * (M : ℝ) + (N % M : ℕ) = (N : ℝ) := by exact_mod_cast hdecomp
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show 0 < N by omega).ne'
  field_simp
  linear_combination -A * hcast

theorem periodicMean : AffineRadialLossSpec.periodicMeanStatement := by
  intro b hb S hS
  let M := ∏ p ∈ S, p ^ 2
  change radialPrefixAverage (majorant b S) M = mean b S ∧ _
  have he := majorant_period_sum b S hS
  refine ⟨he, ?_⟩
  change Tendsto (radialPrefixAverage (majorant b S)) atTop (𝓝 (mean b S))
  rw [← he]
  have hM : 0 < M := prod_pos fun p hp => pow_pos (hS p hp).pos _
  exact periodic_prefix_limit hM (majorant_periodic b S) (majorant_bounds b hb S hS)

theorem absoluteMean : AffineRadialLossSpec.absoluteMeanStatement := by
  intro b hb hm hd
  have hm' := meanVanishes b hb hd
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    exact Eventually.of_forall fun N => hx.trans_le
      (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg N))
  · intro x hx
    obtain ⟨B, hB⟩ := ((tendsto_order.mp hm').2 x hx).exists
    let S := (range B).filter Nat.Prime
    have hS : ∀ p ∈ S, p.Prime := fun _ hp => (mem_filter.mp hp).2
    have havg := (periodicMean b hb S hS).2
    filter_upwards [(tendsto_order.mp havg).2 x hB] with N hN
    apply lt_of_le_of_lt _ hN
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact sum_le_sum fun n hn =>
      (majorant_bound_periodic b hb hm S hS).1 n
        (by have := (mem_Icc.mp hn).1; omega)

private theorem affine_sum_le (b : ArithmeticSequence) (L : AffineForm) (N : ℕ) :
    ∑ n ∈ LocalUniformity.initialSegment N, ‖zeroExtend b (L.eval n)‖ ≤
      ∑ m ∈ LocalUniformity.initialSegment (L.a * N + L.c.natAbs), ‖b m‖ := by
  let T := (LocalUniformity.initialSegment N).filter fun n : ℕ => 0 < L.eval n
  let j (n : ℕ) := (L.eval n).toNat
  have hcast {n : ℕ} (hn : n ∈ T) : (j n : ℤ) = L.eval n :=
    Int.toNat_of_nonneg (mem_filter.mp hn).2.le
  have hj : Set.InjOn j T := by
    intro x hx y hy hxy
    have h := congrArg (fun n : ℕ => (n : ℤ)) hxy
    rw [hcast hx, hcast hy, AffineForm.eval, AffineForm.eval, add_left_inj] at h
    have ha : (L.a : ℤ) ≠ 0 := by exact_mod_cast L.a_pos.ne'
    exact_mod_cast mul_left_cancel₀ ha h
  have hsub : T.image j ⊆ LocalUniformity.initialSegment (L.a * N + L.c.natAbs) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have hn' : n ≤ N := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hpos : 0 < L.eval n := (mem_filter.mp hn).2
    have hle : L.eval n ≤ ((L.a * N + L.c.natAbs : ℕ) : ℤ) := by
      push_cast
      exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hn') (by positivity))
        (le_abs_self L.c)
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · have : 0 < (j n : ℤ) := (hcast hn).symm ▸ hpos
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    · exact_mod_cast (hcast hn).trans_le hle
  calc
    _ = ∑ n ∈ T, ‖b (j n)‖ := by
      rw [← sum_filter_add_sum_filter_not _ (fun n : ℕ => 0 < L.eval n)]
      have hz : (∑ n ∈ (LocalUniformity.initialSegment N).filter (fun n : ℕ => ¬ 0 < L.eval n),
          ‖zeroExtend b (L.eval n)‖) = 0 :=
        sum_eq_zero fun n hn => by simp [zeroExtend_nonpositive b _ (le_of_not_gt (mem_filter.mp hn).2)]
      rw [hz, add_zero]
      exact sum_congr rfl fun n hn => by rw [zeroExtend_positive b _ (mem_filter.mp hn).2]
    _ = ∑ m ∈ T.image j, ‖b m‖ := (sum_image (f := fun m => ‖b m‖) hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => norm_nonneg _)

theorem affineAbsoluteMean : AffineRadialLossSpec.affineAbsoluteMeanStatement := by
  intro b hb hm hd L
  let cutoff (N : ℕ) := L.a * N + L.c.natAbs
  have hcut : Tendsto cutoff atTop atTop :=
    tendsto_atTop_mono (fun N => by
      have h := Nat.mul_le_mul_right N L.a_pos
      simpa [cutoff] using h.trans (Nat.le_add_right _ _)) tendsto_id
  have h0 := (absoluteMean b hb hm hd).comp hcut
  have hlim := h0.const_mul ((L.a : ℝ) + L.c.natAbs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hlim) (Eventually.of_forall fun N =>
      div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg N)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcutN : 0 < cutoff N := by
    exact Nat.lt_of_lt_of_le (Nat.mul_pos L.a_pos (by omega)) (Nat.le_add_right _ _)
  have hs : (0 : ℝ) ≤ ∑ m ∈ LocalUniformity.initialSegment (cutoff N), ‖b m‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  calc
    _ ≤ (∑ m ∈ LocalUniformity.initialSegment (cutoff N), ‖b m‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (affine_sum_le b L N) hN'.le
    _ = ((cutoff N : ℝ) / N) * radialPrefixAverage (fun n => ‖b n‖) (cutoff N) := by
      have hc' : (cutoff N : ℝ) ≠ 0 := by exact_mod_cast hcutN.ne'
      unfold radialPrefixAverage
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hs (Nat.cast_nonneg _))
      rw [div_le_iff₀ hN']
      have hN'' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hh := mul_le_mul_of_nonneg_left hN'' (Nat.cast_nonneg (α := ℝ) L.c.natAbs)
      simp only [cutoff, Nat.cast_add, Nat.cast_mul]
      nlinarith

end
end OrdinaryV89.AffineRadialLoss
