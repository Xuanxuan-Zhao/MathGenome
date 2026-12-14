import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeightMom
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Congruences
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open scoped BigOperators

namespace LocalUniformity.WeightMom

open WeightMomSpec QuantSpec Filter MeasureTheory Function
open scoped Topology Pointwise
open private shifted_interval_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Congruences

private theorem residue_count_error (J : ShortInterval) (hJ : 0 ≤ J.length)
    (M : ℕ) (hM : 0 < M) (r : ℤ) :
    |((J.integers.filter fun n => Int.ModEq (M : ℤ) n r).card : ℝ) -
        J.length / (M : ℝ)| ≤ 1 := by
  classical
  have hMZ : 0 < (M : ℤ) := by exact_mod_cast hM
  have hc := congrArg (fun x : ℤ => (x : ℝ))
    (shifted_interval_count LocalUniformity.mem_integers J M r hMZ hJ)
  push_cast at hc
  let lo := (J.v - (r : ℝ)) / (M : ℝ)
  let hi := (J.v + J.length - (r : ℝ)) / (M : ℝ)
  change _ = (⌊hi⌋ : ℝ) - (⌊lo⌋ : ℝ) at hc
  have he : hi - lo = J.length / (M : ℝ) := by
    dsimp [hi, lo]
    rw [← sub_div]
    congr 1
    ring
  rw [hc, ← he, abs_le]
  constructor <;> linarith only [Int.floor_le lo, Int.floor_le hi,
    Int.lt_floor_add_one lo, Int.lt_floor_add_one hi]

theorem crtEstimate : crtEstimateStatement := by
  classical
  intro I _ d _ hcop J F B hJ hF
  let M := ∏ i, d i
  have hd : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (NeZero.ne (d i))
  have hM : 0 < M := Finset.prod_pos fun i _ => hd i
  have hcast : (M : ℝ) = ∏ i, (d i : ℝ) := by simp [M]
  obtain ⟨e, _, he, _⟩ := Congruences.chineseRemainder d hd hcop
  have hc (r : ∀ i, ZMod (d i)) :
      |((J.integers.filter fun n => residueAt d n = r).card : ℝ) -
          J.length / (M : ℝ)| ≤ 1 := by
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e.symm r)
    have hr (n : ℤ) : residueAt d n = r ↔ Int.ModEq (M : ℤ) n a := by
      have hn : residueAt d n = e (n : ZMod (∏ i, d i)) := funext fun i => (he n i).symm
      rw [hn, ← e.apply_symm_apply r, ← ha, e.injective.eq_iff]
      exact ZMod.intCast_eq_intCast_iff n a M
    have heq := Finset.filter_congr (s := J.integers) (fun n _ => hr n)
    rw [heq]
    exact residue_count_error J hJ.le M hM a
  let count (r : ∀ i, ZMod (d i)) : ℝ := (J.integers.filter fun n => residueAt d n = r).card
  have hsum : (∑ n ∈ J.integers, F (residueAt d n)) = ∑ r, count r * F r := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := J.integers) (t := Finset.univ) (g := residueAt d)
      (fun _ _ => Finset.mem_univ _) (fun n => F (residueAt d n))]
    apply Finset.sum_congr rfl
    intro r _
    trans ∑ n ∈ J.integers.filter (fun n => residueAt d n = r), F r
    · apply Finset.sum_congr rfl
      intro n hn
      rw [(Finset.mem_filter.mp hn).2]
    · simp [count, nsmul_eq_mul]
  have heq : (∑ r, count r * F r) - J.length * residueMean d F =
      ∑ r, (count r - J.length / (M : ℝ)) * F r := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, residueMean, hcast]
    ring
  rw [hsum, heq]
  calc
    _ ≤ ∑ r, |(count r - J.length / (M : ℝ)) * F r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : (∀ i, ZMod (d i)), B := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul]
      simpa using mul_le_mul (hc r) (hF r) (abs_nonneg _) zero_le_one
    _ = _ := by simp [Fintype.card_pi, ZMod.card, nsmul_eq_mul, mul_comm]

theorem jointDensity : jointDensityStatement := by
  classical
  intro I _ labels ν b J hν hpos hJ
  dsimp only
  let S := Fintype.piFinset labels
  let prob (d : I → ℕ) : ℝ := ∏ i, ν i (d i)
  let D (d : I → ℕ) : ℝ := ∏ i, (d i : ℝ)
  let main (d : I → ℕ) : ℝ :=
    if CongruenceSpec.Compatible Finset.univ d b then
      D d / ((Finset.univ.lcm d : ℕ) : ℝ) else 0
  let avg (d : I → ℕ) : ℝ :=
    (∑ n ∈ J.integers, CongruenceSpec.divisorWeight Finset.univ d b n) / J.length
  have hprod (n : ℤ) :
      (∏ i, ∑ d ∈ labels i, ν i d * (if (d : ℤ) ∣ n + b i then (d : ℝ) else 0)) =
        ∑ d ∈ S, prob d * CongruenceSpec.divisorWeight Finset.univ d b n := by
    rw [Finset.prod_univ_sum]
    simp only [S, prob, CongruenceSpec.divisorWeight, Finset.prod_mul_distrib]
  have hsum :
      (∑ n ∈ J.integers, ∏ i, ∑ d ∈ labels i, ν i d *
          (if (d : ℤ) ∣ n + b i then (d : ℝ) else 0)) / J.length =
        ∑ d ∈ S, prob d * avg d := by
    simp_rw [hprod]
    rw [Finset.sum_comm, Finset.sum_div]
    simp_rw [avg, ← Finset.mul_sum, mul_div_assoc]
  change |_ - ∑ d ∈ S, prob d * main d| ≤ (∑ d ∈ S, prob d * D d) / J.length
  rw [hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ S, |prob d * avg d - prob d * main d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, (prob d * D d) / J.length := by
      apply Finset.sum_le_sum
      intro d hd
      have hmem := Fintype.mem_piFinset.mp hd
      have hp : 0 ≤ prob d := Finset.prod_nonneg fun i _ => (hν i).1 _ (hmem i)
      have hmean : |avg d - main d| ≤ D d / J.length :=
        Congruences.divisorMean Finset.univ d b J (fun i _ => hpos i (d i) (hmem i)) hJ
      rw [← mul_sub, abs_mul, abs_of_nonneg hp, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hmean hp
    _ = _ := (Finset.sum_div _ _ _).symm


private theorem int_interval_error {I : Type*} [Fintype I] (d : I → ℕ)
    [∀ i, NeZero (d i)] (hcop : Pairwise (fun i j => Nat.Coprime (d i) (d j)))
    (a b : ℤ) (F : (∀ i, ZMod (d i)) → ℝ) (B : ℝ)
    (hF : ∀ r, |F r| ≤ B) (hab : a ≤ b) :
    |∑ k ∈ Finset.Icc a b, (F (residueAt d k) - residueMean d F)| ≤
      B * ∏ i, (d i : ℝ) := by
  let J : ShortInterval := ⟨((a - 1 : ℤ) : ℝ), ((b + 1 - a : ℤ) : ℝ)⟩
  have hJ : 0 < J.length := by
    dsimp [J]
    exact_mod_cast (show 0 < b + 1 - a by omega)
  have hI : J.integers = Finset.Icc a b := by
    ext n
    simp only [ShortInterval.integers, J, Int.floor_intCast, Finset.mem_Ioc, Finset.mem_Icc]
    have he : (((a - 1 : ℤ) : ℝ) + ((b + 1 - a : ℤ) : ℝ)) = (b : ℝ) := by
      rw [← Int.cast_add]
      congr 1
      omega
    rw [he, Int.floor_intCast]
    omega
  have hcard : ((Finset.Icc a b).card : ℝ) = J.length := by
    dsimp [J]
    exact_mod_cast Int.card_Icc_of_le a b (show a ≤ b + 1 by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← hI]
  exact crtEstimate d hcop J F B hJ hF

theorem fractionalCRT : fractionalCRTStatement := by
  classical
  intro I _ d _ hcop a b K V u B F _ _ hV hN hF
  let S := Finset.Icc a b
  let N := windowSize V u
  let g (k : ℤ) := F (N k) (residueAt d k) - residueMean d (F (N k))
  have hmono : Monotone N := by
    intro k₁ k₂ hk
    have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
    exact Int.toNat_le_toNat (Int.floor_mono (add_le_add_right
      (hV (add_le_add_left hk' u)) u))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF 0 (Nat.zero_le K) (fun _ => 0))
  have hbound : ∀ n ∈ Finset.range (K + 1),
      |∑ k ∈ S.filter (fun k => N k = n), g k| ≤ B * ∏ i, (d i : ℝ) := by
    intro n hn
    have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    let T := S.filter (fun k => N k = n)
    by_cases hT : T.Nonempty
    · let c := T.min' hT
      let e := T.max' hT
      have hc : c ∈ T := T.min'_mem _
      have he : e ∈ T := T.max'_mem _
      have hce : c ≤ e := T.min'_le _ he
      have hT' : T = Finset.Icc c e := by
        ext k
        constructor
        · intro hk
          exact Finset.mem_Icc.mpr ⟨T.min'_le _ hk, T.le_max' _ hk⟩
        · intro hk
          obtain ⟨hck, hke⟩ := Finset.mem_Icc.mp hk
          have hc' := Finset.mem_filter.mp hc
          have he' := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hc'.1).1.trans hck, hke.trans (Finset.mem_Icc.mp he'.1).2⟩,
            le_antisymm ((hmono hke).trans_eq he'.2) (hc'.2.symm.trans_le (hmono hck))⟩
      change |∑ k ∈ T, g k| ≤ _
      calc
        _ = |∑ k ∈ Finset.Icc c e, (F n (residueAt d k) - residueMean d (F n))| := by
          congr 1
          apply Finset.sum_congr hT'
          intro k hk
          have hkT : k ∈ T := hT'.symm ▸ hk
          simp only [g, (Finset.mem_filter.mp hkT).2]
        _ ≤ _ := int_interval_error d hcop c e (F n) B (hF n hnK) hce
    · change |∑ k ∈ T, g k| ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, abs_zero]
      exact mul_nonneg hB (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  change |∑ k ∈ S, g k| ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (K + 1))
    (g := N) (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (hN k hk).2)) g]
  calc
    _ ≤ ∑ n ∈ Finset.range (K + 1), |∑ k ∈ S.filter (fun k => N k = n), g k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (K + 1), B * ∏ i, (d i : ℝ) := Finset.sum_le_sum hbound
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]


private theorem residueMean_mono {I : Type*} [Fintype I] (d : I → ℕ)
    [∀ i, NeZero (d i)] {F G : (∀ i, ZMod (d i)) → ℝ} (h : ∀ x, F x ≤ G x) :
    residueMean d F ≤ residueMean d G := by
  unfold residueMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x)
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

private theorem residueMean_event {I : Type*} [Fintype I] (d : I → ℕ)
    [∀ i, NeZero (d i)] (A : ∀ i, Finset (ZMod (d i))) (s : Finset I) :
    residueMean d (fun x => if ∀ i ∈ s, x i ∈ A i then 1 else 0) =
      ∏ i ∈ s, ((A i).card : ℝ) / d i := by
  classical
  let B (i : I) : Finset (ZMod (d i)) := if i ∈ s then A i else Finset.univ
  have hB (x : ∀ i, ZMod (d i)) : (∀ i ∈ s, x i ∈ A i) ↔ x ∈ Fintype.piFinset B := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [B, hi, h]
    · intro h i hi
      simpa [B, hi] using h i
  simp_rw [residueMean, hB, ← Finset.sum_filter, Finset.filter_univ_mem,
    Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  symm
  calc
    _ = ∏ i ∈ s, ((B i).card : ℝ) / d i :=
      Finset.prod_congr rfl (fun i hi => by simp [B, hi])
    _ = _ := Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      simp [B, hi, ZMod.card, NeZero.ne]

private theorem elementary_symmetric_bound {I : Type*} (s : Finset I) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    (m.factorial : ℝ) * (∑ T ∈ s.powersetCard m, ∏ i ∈ T, a i) ≤
      (∑ i ∈ s, a i) ^ m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ m => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x s hx ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hdis : Disjoint (s.powersetCard m.succ) ((s.powersetCard m).image (insert x)) := by
        refine Finset.disjoint_left.mpr ?_
        intro T hT hT'
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT'
        exact hx ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self _ _))
      have hinj : Set.InjOn (insert x) (↑(s.powersetCard m) : Set (Finset I)) := by
        intro U hU V hV he
        have hUx : x ∉ U := fun h => hx ((Finset.mem_powersetCard.mp hU).1 h)
        have hVx : x ∉ V := fun h => hx ((Finset.mem_powersetCard.mp hV).1 h)
        simpa [Finset.erase_insert hUx, Finset.erase_insert hVx] using
          congrArg (fun S : Finset I => S.erase x) he
      have he :
          (∑ T ∈ (insert x s).powersetCard m.succ, ∏ i ∈ T, a i) =
            (∑ T ∈ s.powersetCard m.succ, ∏ i ∈ T, a i) +
              a x * (∑ T ∈ s.powersetCard m, ∏ i ∈ T, a i) := by
        rw [Finset.powersetCard_succ_insert hx, Finset.sum_union hdis,
          Finset.sum_image hinj, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro T hT
        exact Finset.prod_insert (fun h => hx ((Finset.mem_powersetCard.mp hT).1 h))
      let y := ∑ i ∈ s, a i
      have hy : 0 ≤ y := Finset.sum_nonneg fun i _ => ha i
      rw [he, Finset.sum_insert hx, mul_add]
      have hsecond :
          (m.succ.factorial : ℝ) * (a x * ∑ T ∈ s.powersetCard m, ∏ i ∈ T, a i) ≤
            ((m.succ : ℕ) : ℝ) * a x * y ^ m := by
        have hh := mul_le_mul_of_nonneg_left (ih m) (mul_nonneg (Nat.cast_nonneg m.succ) (ha x))
        rw [Nat.factorial_succ, Nat.cast_mul]
        convert hh using 1; ring
      refine (add_le_add (ih m.succ) hsecond).trans ?_
      · change y ^ m.succ + ((m.succ : ℕ) : ℝ) * a x * y ^ m ≤ (a x + y) ^ m.succ
        rw [add_pow]
        calc
          _ = ∑ j ∈ ({0, 1} : Finset ℕ),
              a x ^ j * y ^ (m.succ - j) * (m.succ.choose j : ℝ) := by
            simp
            ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (by simp [Finset.subset_iff])
            (fun j _ _ => mul_nonneg (mul_nonneg (pow_nonneg (ha x) j) (pow_nonneg hy _)) (Nat.cast_nonneg _))

theorem factorialMoment : factorialMomentStatement := by
  classical
  intro I _ d _ A m
  let s : Finset I := Finset.univ
  let q (i : I) : ℝ := (A i).card / (d i : ℝ)
  have he (x : ∀ i, ZMod (d i)) :
      ((successCount d A x).choose m : ℝ) =
        ∑ T ∈ s.powersetCard m, if ∀ i ∈ T, x i ∈ A i then 1 else 0 := by
    have hfilter : ((s.filter fun i => x i ∈ A i).powersetCard m) =
        (s.powersetCard m).filter (fun T => ∀ i ∈ T, x i ∈ A i) := by
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      grind
    simp only [successCount, ← Finset.card_powersetCard, ← Finset.sum_filter]
    rw [← hfilter]
    simp [s, nsmul_eq_mul]
  have hmean : residueMean d (fun x => ((successCount d A x).choose m : ℝ)) =
      ∑ T ∈ s.powersetCard m, ∏ i ∈ T, q i := by
    simp_rw [he]
    unfold residueMean
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro T _
    rw [← residueMean_event d A T]
    unfold residueMean
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    split_ifs <;> rfl
  rw [hmean, le_div_iff₀ (by exact_mod_cast Nat.factorial_pos m), mul_comm]
  exact elementary_symmetric_bound s q (fun _ => by positivity) m


open private log_P_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem log_X_tendsto {I : Type*} {l : Filter I} {t h P X : I → ℝ}
    {primes : I → Finset ℕ} {ν : I → ℕ → ℝ} (hs : LocalScale l t h P X primes ν) :
    Tendsto (fun i => Real.log (X i)) l atTop := by
  obtain ⟨C, _, hdata⟩ := hs.2
  apply tendsto_atTop_mono' l _ (log_P_tendsto hs.1)
  filter_upwards [hdata, hs.1.2.1] with i hdata hP
  have hL := Real.log_pos hdata.1
  have hpow : P i ^ (5 : ℝ) ≤ Real.log (X i) := by
    have hh := Real.rpow_le_rpow (zero_lt_one.trans hP.2).le hdata.2.1
      (show (0 : ℝ) ≤ 5 by norm_num)
    rwa [← Real.rpow_mul hL.le, show (1 / 5 : ℝ) * 5 = 1 by norm_num, Real.rpow_one] at hh
  exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans hP.2)).trans
    ((sub_le_self _ zero_le_one).trans ((Real.self_le_rpow_of_one_le hP.2.le (by norm_num)).trans hpow))

private theorem old_scale_le_new {I : Type*} {l : Filter I} {t h P R : I → ℝ}
    {old : I → Finset ℕ} {μ : I → ℕ → ℝ} (hs : GrowthRegime l t h P)
    (ho : PreviousPrimeBand l t h R old μ) : ∀ᶠ i in l, R i ≤ P i := by
  have h₁ := (tendsto_order.mp ho.2.1).2 2 (by norm_num)
  have h₂ := (tendsto_order.mp (Quant.short_length_subpower l t h P hs).2).2 (1 / 2) (by norm_num)
  filter_upwards [hs.2.1, ho.1, h₁, h₂] with i hp hOldData h₁ h₂
  have h₁' := (div_lt_iff₀ (Real.log_pos hp.1)).mp h₁
  have h₂' := (div_lt_iff₀ (Real.log_pos hp.2)).mp h₂
  exact (Real.log_le_log_iff hOldData.2.1 (zero_lt_one.trans hp.2)).1 (by linarith)

theorem periodEstimate : periodEstimateStatement := by
  intro I l t h P X R primes old ν μ hs ho C B ε hε
  obtain ⟨C₀, _, hdata⟩ := hs.2
  have hOld : ∀ᶠ i in l, ∀ p ∈ old i, p.Prime ∧ (p : ℝ) ≤ 2 * P i := by
    rcases ho with he | ho
    · filter_upwards [he] with i hi p hp
      simp [hi] at hp
    · filter_upwards [ho.1, old_scale_le_new hs.1 ho] with i hi hRP p hp
      have hp' := hi.2.2.2 p hp
      exact ⟨hp'.1, hp'.2.2.1.trans (by linarith)⟩
  have hlogX := log_X_tendsto hs
  have hLarge := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hlogX).eventually_ge_atTop ((12 + |C| + |B|) / ε)
  have hLogSmall := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hdata, hOld, hs.1.2.1, hlogX.eventually_ge_atTop 1, hLarge,
    hlogX.eventually hLogSmall] with i hi ho hp hL₁ hLarge hLogSmall
  let U := primes i ∪ old i
  let L := Real.log (X i)
  have hLp : 0 < L := Real.log_pos hi.1
  have hU (p : ℕ) (h : p ∈ U) : p.Prime ∧ (p : ℝ) ≤ 2 * P i := by
    rcases Finset.mem_union.mp h with h | h
    · have hh := hi.2.2.1.2 p h
      exact ⟨hh.1, hh.2.2.1⟩
    · exact ho p h
  have hcard : (U.card : ℝ) ≤ 3 * P i := by
    have hsub : U ⊆ Finset.range (⌊2 * P i⌋₊ + 1) := by
      intro p hp
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ((hU p hp).2)))
    have hc : (U.card : ℝ) ≤ (⌊2 * P i⌋₊ : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range _))
    linarith [Nat.floor_le (show 0 ≤ 2 * P i by linarith)]
  have hcast : (squarePeriod (primes i) (old i) : ℝ) = ∏ p ∈ U, (p : ℝ) ^ 2 := by
    simp [squarePeriod, U]
  have hM : (0 : ℝ) < (squarePeriod (primes i) (old i) : ℝ) := by
    rw [hcast]
    exact Finset.prod_pos fun p h => pow_pos (by exact_mod_cast (hU p h).1.pos) _
  have hmLog : Real.log (squarePeriod (primes i) (old i) : ℝ) ≤ 12 * P i ^ (2 : ℕ) := by
    rw [hcast, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hU p hp).1.ne_zero))]
    calc
      _ ≤ ∑ _p ∈ U, 4 * P i := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Real.log_pow]
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < p by exact_mod_cast (hU p hp).1.pos)
        norm_num at *
        linarith [(hU p hp).2]
      _ = (U.card : ℝ) * (4 * P i) := by simp [nsmul_eq_mul]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * P i by linarith)]
  have hPpos : 0 < P i := zero_lt_one.trans hp.2
  have hPhalf : P i ≤ L ^ (1 / 2 : ℝ) :=
    hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
  have hP2half : P i ^ (2 : ℕ) ≤ L ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (L ^ (1 / 5 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hPpos.le hi.2.1 _
      _ = L ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hlogP : C * Real.log (P i) ≤ |C| * L ^ (1 / 2 : ℝ) :=
    mul_le_mul (le_abs_self _) ((Real.log_le_sub_one_of_pos hPpos).trans (by linarith))
      (Real.log_nonneg hp.2.le) (abs_nonneg _)
  have hlogL : B * Real.log L ≤ |B| * L ^ (1 / 2 : ℝ) := by
    change ‖Real.log L‖ ≤ 1 * ‖L ^ (1 / 2 : ℝ)‖ at hLogSmall
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL₁),
      abs_of_nonneg (Real.rpow_nonneg hLp.le _), one_mul] at hLogSmall
    exact mul_le_mul (le_abs_self _) hLogSmall (Real.log_nonneg hL₁) (abs_nonneg _)
  change (12 + |C| + |B|) / ε ≤ L ^ (1 / 2 : ℝ) at hLarge
  have hlarge : (12 + |C| + |B|) * L ^ (1 / 2 : ℝ) ≤ ε * L := by
    have he := (div_le_iff₀ hε).1 hLarge
    have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hLp.le (1 / 2 : ℝ))
    rw [mul_right_comm, ← Real.rpow_add hLp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one] at h
    linarith
  have hX : 0 < X i := zero_lt_one.trans hi.1
  have hPow := Real.rpow_pos_of_pos hPpos C
  have hLen := mul_pos hX (Real.rpow_pos_of_pos hLp (-B))
  change |P i ^ C * (squarePeriod (primes i) (old i) : ℝ) / (X i * L ^ (-B))| ≤ _
  rw [abs_of_pos (div_pos (mul_pos hPow hM) hLen)]
  apply Real.le_rpow_of_log_le (zero_lt_one.trans hi.1)
  rw [Real.log_div (mul_pos hPow hM).ne' hLen.ne', Real.log_mul hPow.ne' hM.ne',
    Real.log_mul hX.ne' (Real.rpow_pos_of_pos hLp (-B)).ne', Real.log_rpow hPpos, Real.log_rpow hLp]
  change _ ≤ (-1 + ε) * L
  nlinarith only [hmLog, hP2half, hlogP, hlogL, hlarge]


theorem logarithmicUpperBound : logarithmicUpperBoundStatement := by
  intro E g a Z δ ha hZ hδ hsub hE hg hgn hgi
  let c := a * Z
  have hc : 0 < c := mul_pos ha hZ
  have hpos (z : ℝ) (hz : z ∈ E) : 0 < z := hc.trans_le (hsub hz)
  let f : ℝ → ℝ := fun z => z⁻¹ * g z
  have hdens : ∀ s : Set ℝ, MeasurableSet s → (∀ z ∈ s, 0 < z) →
      ∀ G : ℝ → ℝ, (∫ z in s, G z ∂locationMeasure) =
        ∫ z in s, z⁻¹ * G z := by
    intro s hs hp G
    rw [locationMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (show Measurable (fun z : ℝ => ENNReal.ofReal z⁻¹) from measurable_id.inv.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) G hs]
    apply setIntegral_congr_fun hs
    intro z hz
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hp z hz).le), smul_eq_mul]
  constructor
  · rw [hdens E hE hpos, ← integral_const_mul]
    have hbound : ∀ z ∈ E, z⁻¹ ≤ c⁻¹ :=
      fun z hz => (inv_le_inv₀ (hpos z hz) hc).2 (hsub hz)
    have hf : IntegrableOn f E := hgi.bdd_mul measurable_id.inv.aestronglyMeasurable
      (ae_restrict_of_forall_mem hE fun z hz => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos z hz).le)] using hbound z hz)
    exact setIntegral_mono_on hf (hgi.const_mul _) hE
      (fun z hz => mul_le_mul_of_nonneg_right (hbound z hz) (hgn z hz))
  · let S := (fun z : ℝ => z / δ) '' E
    have hS : S = (fun z => δ * z) ⁻¹' E := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change δ * (w / δ) ∈ E
        rwa [show δ * (w / δ) = w by field_simp]
      · intro hz
        exact ⟨δ * z, hz, by field_simp⟩
    have hmS : MeasurableSet S := hS ▸ hE.preimage (measurable_const.mul measurable_id)
    have hPS : ∀ z ∈ S, 0 < z := by
      rintro z ⟨w, hw, rfl⟩
      exact div_pos (hpos w hw) hδ
    have he : δ • S = E := by
      ext z
      change z ∈ (fun w : ℝ => δ * w) '' S ↔ z ∈ E
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hS] at hw
        exact hw
      · intro hz
        have hw : δ * (z / δ) = z := by field_simp
        exact ⟨z / δ, ⟨z, hz, rfl⟩, hw⟩
    rw [hdens S hmS hPS, hdens E hE hpos]
    change (∫ z in S, z⁻¹ * g (δ * z)) = ∫ z in E, f z
    have hfun (z : ℝ) : z⁻¹ * g (δ * z) = δ * f (δ • z) := by
      dsimp [f]
      rw [mul_inv_rev]
      calc
        _ = (δ * δ⁻¹) * (z⁻¹ * g (δ * z)) := by rw [mul_inv_cancel₀ hδ.ne', one_mul]
        _ = _ := by ring
    simp_rw [hfun]
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume f S hδ, he,
      Module.finrank_self, pow_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]


private theorem windowSize_eq (V : ℝ → ℝ) (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) (k : ℤ) :
    (ShortInterval.mk ((k : ℝ) + u) (V ((k : ℝ) + u))).integers.card =
      windowSize V u k := by
  have hf : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using hu)
  rw [ShortInterval.integers, Int.card_Ioc]
  dsimp only
  rw [Int.floor_intCast_add, hf, add_zero, add_assoc, Int.floor_intCast_add, add_sub_cancel_left]
  rfl

private theorem fractional_integral (a b : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hgi : IntegrableOn g (Set.Ioc a b)) :
    (∫ z in Set.Ioc a b, g z) =
      ∫ u in Set.Ico (0 : ℝ) 1,
        ∑ k ∈ Finset.Icc ⌊a⌋ ⌊b⌋, (Set.Ioc a b).indicator g ((k : ℝ) + u) := by
  classical
  let E := Set.Ioc a b
  let U := Set.Ico (0 : ℝ) 1
  let S := Finset.Icc ⌊a⌋ ⌊b⌋
  let pieces (k : ℤ) := Set.Ico (k : ℝ) ((k : ℝ) + 1)
  let G := E.indicator g
  have hG : Integrable G := hgi.integrable_indicator measurableSet_Ioc
  have hcover : (⋃ k ∈ S, pieces k) ⊇ E := by
    intro z hz
    have hm : ⌊z⌋ ∈ S := Finset.mem_Icc.mpr
      ⟨Int.floor_mono hz.1.le, Int.floor_mono hz.2⟩
    exact Set.mem_iUnion.2 ⟨⌊z⌋, Set.mem_iUnion.2
      ⟨hm, Int.floor_le z, Int.lt_floor_add_one z⟩⟩
  have hdis : Set.Pairwise (↑S) (Disjoint on pieces) := by
    intro k _ l _ hkl
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    exact hkl ((Int.floor_eq_iff.2 hz).symm.trans (Int.floor_eq_iff.2 hz'))
  have htrans (k : ℤ) : (fun u : ℝ => u + (k : ℝ)) ⁻¹' pieces k = U := by
    ext u
    change ((k : ℝ) ≤ u + (k : ℝ) ∧ u + (k : ℝ) < (k : ℝ) + 1) ↔ (0 ≤ u ∧ u < 1)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hintegrable (k : ℤ) : Integrable (fun u : ℝ => G ((k : ℝ) + u)) :=
    ((measurePreserving_add_right volume (k : ℝ)).integrable_comp_of_integrable hG).congr
      (ae_of_all _ fun _ => by simp only [Function.comp_apply, add_comm])
  calc
    (∫ z in E, g z) = ∫ z in ⋃ k ∈ S, pieces k, G z := by
      rw [← integral_indicator (Finset.measurableSet_biUnion S (fun _ _ => measurableSet_Ico)),
        ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ ⋃ k ∈ S, pieces k
      · exact (Set.indicator_of_mem hz G).symm
      · have he : z ∉ E := fun hzE => hz (hcover hzE)
        rw [Set.indicator_of_notMem hz G, Set.indicator_of_notMem he g]
    _ = ∑ k ∈ S, ∫ z in pieces k, G z :=
      integral_biUnion_finset S (fun _ _ => measurableSet_Ico) hdis (fun _ _ => hG.integrableOn)
    _ = ∑ k ∈ S, ∫ u in U, G ((k : ℝ) + u) := by
      apply Finset.sum_congr rfl
      intro k _
      have he := (measurePreserving_add_right volume (k : ℝ)).setIntegral_preimage_emb
        (Homeomorph.addRight (k : ℝ)).measurableEmbedding G (pieces k)
      rw [htrans] at he
      simpa only [add_comm] using he.symm
    _ = _ := (integral_finsetSum S fun k _ => (hintegrable k).integrableOn).symm

theorem realLocationCRT : realLocationCRTStatement := by
  classical
  intro I _ d _ hcop a b K V B F hab hV hN hF hmeas
  let n (z : ℝ) := (ShortInterval.mk z (V z)).integers.card
  let g (z : ℝ) := F (Int.fract z) (n z) (residueAt d ⌊z⌋)
  let g' (z : ℝ) := residueMean d (F (Int.fract z) (n z))
  let E := Set.Ioc a b
  let U := Set.Ico (0 : ℝ) 1
  have hn : Measurable n := by
    change Measurable (fun z : ℝ => (Finset.Ioc ⌊z⌋ ⌊z + V z⌋).card)
    simp_rw [Int.card_Ioc]
    exact (show Measurable (Int.toNat : ℤ → ℕ) from Measurable.of_discrete).comp
      ((measurable_id.add hV.measurable).floor.sub measurable_id.floor)
  have meas (G : ℝ → ℕ → ℤ → ℝ) (hG : ∀ N k, Measurable (fun u => G u N k)) :
      Measurable (fun z => G (Int.fract z) (n z) ⌊z⌋) := by
    intro A hA
    have he : (fun z => G (Int.fract z) (n z) ⌊z⌋) ⁻¹' A =
        ⋃ N : ℕ, ⋃ k : ℤ,
          (n ⁻¹' {N}) ∩ ((Int.floor : ℝ → ℤ) ⁻¹' {k}) ∩
            ((fun z => G (Int.fract z) N k) ⁻¹' A) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun hz => ⟨n z, ⌊z⌋, ⟨rfl, rfl⟩, hz⟩,
        fun ⟨_, _, ⟨rfl, rfl⟩, hz⟩ => hz⟩
    rw [he]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun k =>
      ((hn (measurableSet_singleton N)).inter
        (Int.measurable_floor (measurableSet_singleton k))).inter
          (((hG N k).comp measurable_fract) hA)
  have hg : Measurable g := meas _ fun N k => hmeas N (residueAt d k)
  have hg' : Measurable g' := meas (fun u N _ => residueMean d (F u N)) fun N _ => by
    unfold residueMean
    exact (Finset.measurable_sum _ fun r _ => hmeas N r).div_const _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF 0 (by simp) 0 (Nat.zero_le K) (fun _ => 0))
  have hgBd (z : ℝ) (hz : z ∈ E) : |g z| ≤ B :=
    hF _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _ (hN z hz).2 _
  have hgBd' (z : ℝ) (hz : z ∈ E) : |g' z| ≤ B := by
    have hp : 0 < ∏ i, (d i : ℝ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d i))
    unfold g' residueMean
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    calc
      _ ≤ ∑ r, |F (Int.fract z) (n z) r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : (∀ i, ZMod (d i)), B := Finset.sum_le_sum fun r _ =>
        hF _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _ (hN z hz).2 r
      _ = _ := by simp [Fintype.card_pi, ZMod.card, nsmul_eq_mul, mul_comm]
  have hint (f : ℝ → ℝ) (hm : Measurable f) (hf : ∀ z ∈ E, |f z| ≤ B) :
      IntegrableOn f E := by
    let : IsFiniteMeasure (volume.restrict E) := ⟨by simp [E, Real.volume_Ioc]⟩
    exact (integrable_const B).mono hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg hB] using hf z hz)
  have he : (∫ z in E, g z) - (∫ z in E, g' z) = ∫ z in E, (g z - g' z) :=
    (integral_sub (hint g hg hgBd) (hint g' hg' hgBd')).symm
  change |(∫ z in E, g z) - (∫ z in E, g' z)| ≤ _
  rw [he]
  have hgi : IntegrableOn (fun z => g z - g' z) E := (hint g hg hgBd).sub (hint g' hg' hgBd')
  rw [fractional_integral a b (fun z => g z - g' z) (hg.sub hg') hgi]
  let H (u : ℝ) := ∑ k ∈ Finset.Icc ⌊a⌋ ⌊b⌋,
    E.indicator (fun z => g z - g' z) ((k : ℝ) + u)
  have hBd (u : ℝ) (hu : u ∈ U) : |H u| ≤ (K + 1 : ℝ) * B * ∏ i, (d i : ℝ) := by
    let A := (Finset.Icc ⌊a⌋ ⌊b⌋).filter fun k : ℤ => ((k : ℝ) + u) ∈ E
    rw [show H u = ∑ k ∈ A, (g ((k : ℝ) + u) - g' ((k : ℝ) + u)) by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : (k : ℝ) + u ∈ E <;> simp [Set.indicator, hk]]
    by_cases hA : A.Nonempty
    · let c := A.min' hA
      let e := A.max' hA
      have hc : c ∈ A := A.min'_mem _
      have he : e ∈ A := A.max'_mem _
      have hA' : A = Finset.Icc c e := by
        ext k
        constructor
        · intro hk
          exact Finset.mem_Icc.mpr ⟨A.min'_le _ hk, A.le_max' _ hk⟩
        · intro hk
          obtain ⟨hck, hke⟩ := Finset.mem_Icc.mp hk
          have hc' := Finset.mem_filter.mp hc
          have he' := Finset.mem_filter.mp he
          have hck' : (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast hck
          have hke' : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast hke
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hc'.1).1.trans hck, hke.trans (Finset.mem_Icc.mp he'.1).2⟩,
            ⟨hc'.2.1.trans_le (add_le_add_left hck' u),
              (add_le_add_left hke' u).trans he'.2.2⟩⟩
      rw [hA']
      have hu0 : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr (by simpa [U] using hu)
      have hfract : Int.fract u = u := by simp [Int.fract, hu0]
      have hfloor (k : ℤ) : ⌊(k : ℝ) + u⌋ = k := by rw [Int.floor_intCast_add, hu0, add_zero]
      simp only [g, g', n, Int.fract_intCast_add, hfract, hfloor, windowSize_eq V u hu]
      refine fractionalCRT d hcop c e K V u B (F u) hu.1 hu.2 hV ?_ (hF u hu)
      intro k hk
      have hz := (Finset.mem_filter.mp (hA'.symm ▸ hk : k ∈ A)).2
      exact ⟨(hN _ hz).1, windowSize_eq V u hu k ▸ (hN _ hz).2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hB)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  let C := (K + 1 : ℝ) * B * ∏ i, (d i : ℝ)
  change |∫ u in U, H u| ≤ C
  have hvol : volume U = 1 := by simp [U, Real.volume_Ico]
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hvol]⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C) (μ := volume.restrict U) ?_).trans_eq ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ico fun u hu => by
      simpa only [Real.norm_eq_abs] using hBd u hu
  · simp [Measure.real, hvol]


private theorem qBound_of_le {I : Type*} {l : Filter I} {t f g : I → ℝ}
    (hg : QBound l t g) (hfg : ∀ᶠ i in l, |f i| ≤ |g i|) : QBound l t f := by
  obtain ⟨C, hC, h⟩ := hg
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfg, h] with i hfg h
  exact hfg.trans h

private theorem qBound_const {I : Type*} {l : Filter I} {t : I → ℝ}
    (ht : Tendsto t l atTop) (c : ℝ) : QBound l t (fun _ => c) := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop |c|] with i h
  simpa [Real.rpow_one] using h

private theorem qBound_mul {I : Type*} {l : Filter I} {t f g : I → ℝ}
    (ht : Tendsto t l atTop) (hf : QBound l t f) (hg : QBound l t g) :
    QBound l t (fun i => f i * g i) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  let A := max C D
  refine ⟨A + 1, by positivity, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 2, hf, hg] with i hi hf hg
  have hti : 0 < t i := zero_lt_two.trans_le hi
  have h₁ := Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hi) (le_max_left C D)
  have h₂ := Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hi) (le_max_right C D)
  rw [abs_mul]
  calc
    _ ≤ Real.exp (t i ^ C) * Real.exp (t i ^ D) :=
      mul_le_mul hf hg (abs_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (t i ^ C + t i ^ D) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Real.rpow_add hti, Real.rpow_one]
      nlinarith [mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hti.le A)]

private theorem qBound_pow {I : Type*} {l : Filter I} {t f : I → ℝ}
    (ht : Tendsto t l atTop) (hf : QBound l t f) (m : ℕ) :
    QBound l t (fun i => f i ^ m) := by
  induction m with
  | zero => simpa using qBound_const ht 1
  | succ m ih => simpa only [pow_succ] using qBound_mul ht ih hf

private theorem qBound_add {I : Type*} {l : Filter I} {t f g : I → ℝ}
    (ht : Tendsto t l atTop) (hf : QBound l t f) (hg : QBound l t g) :
    QBound l t (fun i => f i + g i) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  let A := max C D
  have hA : 0 < A := hC.trans_le (le_max_left _ _)
  refine ⟨A + 1, by linarith, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 2, hf, hg] with i hi hf hg
  have hti : 0 < t i := zero_lt_two.trans_le hi
  have ht₁ := one_le_two.trans hi
  have h₁ := Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_left C D)
  have h₂ := Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_right C D)
  have hpow := Real.one_le_rpow ht₁ hA.le
  calc
    _ ≤ |f i| + |g i| := abs_add_le _ _
    _ ≤ Real.exp (t i ^ A) + Real.exp (t i ^ A) :=
      add_le_add (hf.trans (Real.exp_le_exp.mpr h₁)) (hg.trans (Real.exp_le_exp.mpr h₂))
    _ ≤ Real.exp 1 * Real.exp (t i ^ A) := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_nonneg (t i ^ A))
      linarith
    _ = Real.exp (1 + t i ^ A) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Real.rpow_add hti, Real.rpow_one]
      nlinarith [mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hti.le A)]

private theorem residueMean_mul {I : Type*} [Fintype I] (d : I → ℕ)
    [∀ i, NeZero (d i)] (c : ℝ) (F : (∀ i, ZMod (d i)) → ℝ) :
    residueMean d (fun x => c * F x) = c * residueMean d F := by
  simp only [residueMean, ← Finset.mul_sum, mul_div_assoc]

private theorem singleton_exp_mean {I : Type*} [Fintype I] (d : I → ℕ)
    [∀ i, NeZero (d i)] (a : ∀ i, ZMod (d i)) (v : ℝ) (hv : 0 ≤ v) :
    residueMean d (fun x => Real.exp (v * (successCount d (fun i => {a i}) x : ℝ))) ≤
      Real.exp ((Real.exp v - 1) * ∑ i, (1 : ℝ) / d i) := by
  classical
  let B (i : I) (r : ZMod (d i)) := 1 + if r = a i then Real.exp v - 1 else 0
  have hB (x : ∀ i, ZMod (d i)) :
      Real.exp (v * (successCount d (fun i => {a i}) x : ℝ)) = ∏ i, B i (x i) := by
    have he : (successCount d (fun i => {a i}) x : ℝ) =
        ∑ i, if x i = a i then (1 : ℝ) else 0 := by
      simp only [successCount, Finset.mem_singleton, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [he, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : x i = a i <;> simp [B, hi]
  have hBsum (i : I) : (∑ r, B i r) = (d i : ℝ) + (Real.exp v - 1) := by
    simp [B, Finset.sum_add_distrib, ZMod.card, nsmul_eq_mul]
  simp_rw [hB, residueMean]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum, ← Finset.prod_div_distrib,
    Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · rw [hBsum]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hv))) (Nat.cast_nonneg _)
  · rw [hBsum]
    have hdi : (0 : ℝ) < d i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d i))
    have he : ((d i : ℝ) + (Real.exp v - 1)) / d i = (Real.exp v - 1) * (1 / d i) + 1 := by
      field_simp
      ring
    rw [he]
    exact Real.add_one_le_exp _

private theorem prime_band_card_bound (s : Finset ℕ) (P : ℝ) (hP : 1 ≤ P)
    (hs : ∀ p ∈ s, (p : ℝ) ≤ 2 * P) : (s.card : ℝ) ≤ 3 * P := by
  have hsub : s ⊆ Finset.range (⌊2 * P⌋₊ + 1) := fun p hp =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hs p hp)))
  have hc : (s.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range _))
  linarith [Nat.floor_le (show 0 ≤ 2 * P by linarith)]

private theorem gridWeight_le_count (s : Finset ℕ) (ν : ℕ → ℝ) (A : ℝ)
    (hA : ∀ p ∈ s, ν p * (p : ℝ) ≤ A)
    (r : ∀ p : s, ZMod (currentModulus s p)) (n : ℤ) :
    gridWeight s ν r n ≤ A * (successCount (currentModulus s)
      (fun p => {(n : ZMod (currentModulus s p))}) r : ℝ) := by
  classical
  unfold gridWeight
  have he : (successCount (currentModulus s) (fun p => {(n : ZMod (currentModulus s p))}) r : ℝ) =
      ∑ p : s, if (n : ZMod (currentModulus s p)) = r p then (1 : ℝ) else 0 := by
    simp [successCount, eq_comm]
  rw [he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with hp
  · simpa using hA p.val p.property
  · simp

theorem independentMaximum : independentMaximumStatement := by
  classical
  intro I l t h P X primes ν hs J
  obtain ⟨C₀, hC₀, hdata⟩ := hs.2
  let a (i : I) := 4 * Real.exp (t i ^ C₀)
  let u (i : I) := ((J + 3 : ℕ) : ℝ) * Real.log (P i) + Real.exp (t i)
  have ha : QBound l t a := qBound_mul hs.1.1 (qBound_const hs.1.1 4)
    ⟨C₀, hC₀, Eventually.of_forall fun _ => by simp [abs_of_pos (Real.exp_pos _)]⟩
  have hlogP : QBound l t (fun i => Real.log (P i)) := by
    simpa only [Real.rpow_one] using Quant.log_powers_qBound l t h P hs.1 1
  have hu : QBound l t u := qBound_add hs.1.1 (qBound_mul hs.1.1 (qBound_const hs.1.1 _) hlogP)
    ⟨1, one_pos, Eventually.of_forall fun _ => by simp [Real.rpow_one, abs_of_pos (Real.exp_pos _)]⟩
  refine ⟨fun i => a i * u i, qBound_mul hs.1.1 ha hu, ?_⟩
  intro A hA
  let C := Real.exp ((Real.exp 1 - 1) * 3)
  refine ⟨C, Real.exp_pos _, ?_⟩
  have hfast := ((tendsto_exp_div_rpow_atTop A).comp hs.1.1).eventually_ge_atTop 1
  filter_upwards [hs.1.2.1, hs.1.1.eventually_gt_atTop 0, hdata, hfast] with i hPi hti hi hfast
  intro x N hN
  let s := primes i
  let d := currentModulus s
  have ha' : 0 < a i := by dsimp [a]; positivity
  have hd (p : s) : d p = p.val := max_eq_right (hi.2.2.1.2 p.val p.property).1.one_le
  have hq : (∑ p : s, (1 : ℝ) / d p) ≤ 3 := by
    have hcard := prime_band_card_bound s (P i) hPi.2.le
      (fun p hp => (hi.2.2.1.2 p hp).2.2.1)
    calc
      _ ≤ ∑ _p : s, 1 / P i := by
        apply Finset.sum_le_sum
        intro p _
        rw [hd]
        exact one_div_le_one_div_of_le (zero_lt_one.trans hPi.2)
          (hi.2.2.1.2 p.val p.property).2.1
      _ = (s.card : ℝ) / P i := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := by rw [div_le_iff₀ (zero_lt_one.trans hPi.2)]; exact hcard
  have hb (p : ℕ) (hp : p ∈ s) : ν i p * (p : ℝ) ≤ a i := by
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
    apply (mul_le_mul (hi.2.2.1.2 p hp).2.2.2.2 (hi.2.2.1.2 p hp).2.2.1
      (Nat.cast_nonneg p) (div_nonneg (by norm_num) hcard.le)).trans
    have h := mul_le_mul_of_nonneg_right hi.2.2.2 (Real.exp_nonneg (t i ^ C₀))
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have hp' : P i / (s.card : ℝ) ≤ Real.exp (t i ^ C₀) :=
      (div_le_iff₀ hcard).2 (by simpa only [mul_comm] using h)
    dsimp [a]
    calc
      2 / (s.card : ℝ) * (2 * P i) = 4 * (P i / (s.card : ℝ)) := by ring
      _ ≤ _ := by linarith
  have hpFast : t i ^ A ≤ Real.exp (t i) := by
    have hp := (le_div_iff₀ (Real.rpow_pos_of_pos hti A)).mp hfast
    simpa using hp
  let S := Finset.Ioc x (x + (N : ℤ))
  let U (n : ℤ) (r : ∀ p : s, ZMod (d p)) :=
    Real.exp (-(u i)) *
      Real.exp (successCount d (fun p => {(n : ZMod (d p))}) r : ℝ)
  have hbound (n : ℤ) :
      residueMean d (U n) ≤ Real.exp (-(u i)) * C := by
    unfold U
    rw [residueMean_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    have hm := singleton_exp_mean d (fun p => (n : ZMod (d p))) 1 zero_le_one
    simp only [one_mul] at hm
    apply hm.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hq (by linarith [Real.add_one_le_exp 1])
  have hpoint (r : ∀ p : s, ZMod (d p)) :
      (if ∃ n ∈ S, a i * u i < gridWeight s (ν i) r n then (1 : ℝ) else 0) ≤
        ∑ n ∈ S, U n r := by
    split_ifs with hF
    · obtain ⟨n, hn, hw⟩ := hF
      have hCount : u i < (successCount d (fun p => {(n : ZMod (d p))}) r : ℝ) :=
        (mul_lt_mul_iff_right₀ ha').1 (hw.trans_le (gridWeight_le_count s (ν i) (a i) hb r n))
      calc
        _ ≤ U n r := by
          change 1 ≤ Real.exp (-(u i)) * Real.exp _
          rw [← Real.exp_add, ← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith only [hCount])
        _ ≤ _ := Finset.single_le_sum (f := fun n => U n r)
          (fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hn
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  refine (residueMean_mono d hpoint).trans ?_
  have hswap : residueMean d (fun r => ∑ n ∈ S, U n r) =
      ∑ n ∈ S, residueMean d (U n) := by simp only [residueMean, Finset.sum_div]; rw [Finset.sum_comm]
  rw [hswap]
  calc
    _ ≤ ∑ _n ∈ S, Real.exp (-(u i)) * C := Finset.sum_le_sum fun n _ => hbound n
    _ = (N : ℝ) * Real.exp (-(u i)) * C := by
      simp [S, Int.card_Ioc, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _))
        (Real.exp_nonneg _)).trans
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans hPi.2),
        ← Real.exp_add, mul_comm _ C]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.exp_nonneg _)
      dsimp [u]
      linarith only [hpFast]


private def divisorIndicator (d n : ℕ) : ℝ := if d ∣ n then d else 0

private theorem longMean_single_divisor (J : ShortInterval) (hJ : 0 < J.length)
    (hv : 0 ≤ J.v) (d : ℕ) (hd : 0 < d) :
    |longMean J (divisorIndicator d) - 1| ≤ d / J.length := by
  classical
  have h := Congruences.divisorMean ({()} : Finset Unit) (fun _ => d) (fun _ => 0) J
    (fun _ _ => hd) hJ
  dsimp only at h
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : CongruenceSpec.Compatible ({()} : Finset Unit) (fun _ => d) (fun _ => 0) := by
    intro _ _ _ _
    rfl
  simp only [hc, ite_true, Finset.prod_singleton, Finset.lcm_singleton, normalize_eq, div_self hdR,
    CongruenceSpec.divisorWeight, add_zero] at h
  have he (n : ℤ) (hn : n ∈ J.integers) : ((d : ℤ) ∣ n) ↔ d ∣ n.toNat := by
    have hn' : 0 ≤ n := by
      have hh := ((LocalUniformity.mem_integers J n).1 hn).1
      exact_mod_cast hv.trans hh.le
    conv_lhs => rw [← Int.toNat_of_nonneg hn']
    exact Int.natCast_dvd_natCast
  unfold longMean divisorIndicator
  convert h using 4
  apply Finset.sum_congr rfl
  intro n hn
  simp [he n hn]

private theorem probability_divisor_mean {I : Type*} (s : Finset I) (p : I → ℝ)
    (d : I → ℕ) (hprob : IsProbabilityWeight s p) (M : ℝ)
    (hd : ∀ a ∈ s, 0 < d a ∧ (d a : ℝ) ≤ M) (J : ShortInterval)
    (hJ : 0 < J.length) (hv : 0 ≤ J.v) :
    |longMean J (fun n => ∑ a ∈ s, p a * divisorIndicator (d a) n) - 1| ≤ M / J.length := by
  unfold longMean
  have he : (∑ n ∈ J.integers, ∑ a ∈ s, p a * divisorIndicator (d a) n.toNat) / J.length - 1 =
      ∑ a ∈ s, p a * (longMean J (divisorIndicator (d a)) - 1) := by
    rw [Finset.sum_comm]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hprob.2, longMean]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← mul_div_assoc, Finset.mul_sum]
  rw [he]
  calc
    _ ≤ ∑ a ∈ s, |p a * (longMean J (divisorIndicator (d a)) - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ s, p a * (M / J.length) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [abs_mul, abs_of_nonneg (hprob.1 a ha)]
      refine mul_le_mul_of_nonneg_left ?_ (hprob.1 a ha)
      exact (longMean_single_divisor J hJ hv (d a) (hd a ha).1).trans
        (div_le_div_of_nonneg_right (hd a ha).2 hJ.le)
    _ = _ := by rw [← Finset.sum_mul, hprob.2, one_mul]

/-- When a band is inactive, an independent draw from it is the unit divisor. -/
private def unitLaw (_ : ℕ) : ℝ := 1

private theorem unitLaw_probability : IsProbabilityWeight ({1} : Finset ℕ) unitLaw := by
  simp [IsProbabilityWeight, unitLaw]

private theorem finite_weight_mean (s : Finset ℕ) (ν : ℕ → ℝ)
    (o : Option (Finset ℕ × (ℕ → ℝ))) (P : ℝ) (hP : 1 ≤ P)
    (hs : IsProbabilityWeight s ν)
    (hsp : ∀ p ∈ s, 0 < p ∧ (p : ℝ) ≤ 2 * P)
    (ho : ∀ r μ, o = some (r, μ) →
      IsProbabilityWeight r μ ∧ (∀ q ∈ r, 0 < q ∧ (q : ℝ) ≤ 2 * P) ∧
        ∀ p ∈ s, ∀ q ∈ r, Nat.Coprime p q)
    (kind : WeightKind) (J : ShortInterval) (hJ : 0 < J.length) (hv : 0 ≤ J.v) :
    |longMean J (localWeight kind s ν o) - 1| ≤ (2 * P) ^ (3 : ℕ) / J.length := by
  classical
  let s' := match kind with | .previous => ({1} : Finset ℕ) | _ => s
  let ν' := match kind with | .previous => unitLaw | _ => ν
  let o' := match kind with | .current => none | _ => o
  let r := (o'.getD ({1}, unitLaw)).1
  let μ := (o'.getD ({1}, unitLaw)).2
  have hu : (1 : ℝ) ≤ 2 * P := by linarith
  have hs' : IsProbabilityWeight s' ν' := by cases kind; exact hs; exact unitLaw_probability; exact hs
  have hsp' (p : ℕ) (hp : p ∈ s') : 0 < p ∧ (p : ℝ) ≤ 2 * P := by
    cases kind with
    | previous =>
      have : p = 1 := Finset.mem_singleton.mp hp
      subst p
      exact ⟨by decide, by simpa using hu⟩
    | current | product => exact hsp p hp
  have hor : IsProbabilityWeight r μ ∧ (∀ q ∈ r, 0 < q ∧ (q : ℝ) ≤ 2 * P) ∧
      ∀ p ∈ s', ∀ q ∈ r, Nat.Coprime p q := by
    cases ho' : o' with
    | none =>
      have hr : r = {1} := by simp [r, ho']
      have hμ : μ = unitLaw := by simp [μ, ho']
      rw [hr, hμ]
      exact ⟨unitLaw_probability, fun q hq => by simpa [Finset.mem_singleton.mp hq] using hu,
        fun p _ q hq => by simp [Finset.mem_singleton.mp hq]⟩
    | some band =>
      obtain ⟨r₀, μ₀⟩ := band
      have hro : r = r₀ := by simp [r, ho']
      have hμo : μ = μ₀ := by simp [μ, ho']
      rw [hro, hμo]
      cases kind with
      | current => simp [o'] at ho'
      | previous =>
        have hf := ho r₀ μ₀ ho'
        exact ⟨hf.1, hf.2.1, fun p hp q _ => by simp [Finset.mem_singleton.mp hp]⟩
      | product => exact ho r₀ μ₀ ho'
  let T := s' ×ˢ (r ×ˢ r)
  let mass (x : ℕ × ℕ × ℕ) := ν' x.1 * (μ x.2.1 * μ x.2.2)
  let D (x : ℕ × ℕ × ℕ) := x.1 * (x.2.1 * x.2.2)
  have hmass : IsProbabilityWeight T mass := by
    constructor
    · intro x hx
      simp only [T, Finset.mem_product] at hx
      exact mul_nonneg (hs'.1 _ hx.1) (mul_nonneg (hor.1.1 _ hx.2.1) (hor.1.1 _ hx.2.2))
    · simp only [T, Finset.sum_product, mass, ← Finset.mul_sum, hor.1.2, hs'.2, mul_one]
  have hdiv x (hx : x ∈ T) : 0 < D x ∧ (D x : ℝ) ≤ (2 * P) ^ (3 : ℕ) := by
    simp only [T, Finset.mem_product] at hx
    have hp := hsp' x.1 hx.1
    have hq := hor.2.1 _ hx.2.1
    have hr := hor.2.1 _ hx.2.2
    refine ⟨Nat.mul_pos hp.1 (Nat.mul_pos hq.1 hr.1), ?_⟩
    push_cast [D]
    calc
      _ ≤ (2 * P) * (2 * P * (2 * P)) :=
        mul_le_mul hp.2 (mul_le_mul hq.2 hr.2 (Nat.cast_nonneg _) (by linarith))
          (by positivity) (by linarith)
      _ = _ := by ring
  have hcur n :
      (∑ p ∈ s', ν' p * divisorIndicator p n) =
        (match kind with | .previous => 1 | _ => currentWeight s ν n) := by
    cases kind with
    | previous => simp [s', ν', unitLaw, divisorIndicator]
    | current | product => exact (Quant.current_weight_formula s ν n).symm
  have hold n : (∑ q ∈ r, ∑ q' ∈ r, (μ q * μ q') * divisorIndicator (q * q') n) =
      previousWeight o' n := by
    cases ho' : o' with
    | none => simp [r, μ, ho', previousWeight, unitLaw, divisorIndicator]
    | some band =>
      obtain ⟨r₀, μ₀⟩ := band
      simpa [r, μ, ho', divisorIndicator] using (Quant.previous_weight_formula.2 r₀ μ₀ n).symm
  have hprod n :
      (∑ x ∈ T, mass x * divisorIndicator (D x) n) =
        (∑ p ∈ s', ν' p * divisorIndicator p n) *
          (∑ q ∈ r, ∑ q' ∈ r, (μ q * μ q') * divisorIndicator (q * q') n) := by
    simp only [T, Finset.sum_product]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro q' hq'
    have hc := (hor.2.2 p hp q hq).mul_right (hor.2.2 p hp q' hq')
    have he : p * (q * q') ∣ n ↔ p ∣ n ∧ q * q' ∣ n :=
      ⟨fun hn => ⟨(dvd_mul_right _ _).trans hn, (dvd_mul_left _ _).trans hn⟩,
        fun ⟨h₁, h₂⟩ => hc.mul_dvd_of_dvd_of_dvd h₁ h₂⟩
    simp only [mass, D, divisorIndicator, he]
    by_cases h₁ : p ∣ n <;> by_cases h₂ : q * q' ∣ n <;> simp [h₁, h₂] <;> ring
  have hf n : (∑ x ∈ T, mass x * divisorIndicator (D x) n) = localWeight kind s ν o n := by
    rw [hprod, hcur, hold]
    cases kind <;> simp [localWeight, o', previousWeight, mul_comm]
  simpa only [hf] using probability_divisor_mean T mass D hmass _ hdiv J hJ hv

private theorem eventually_prime_union {I : Type*} {l : Filter I}
    {t h P X R : I → ℝ} {s o : I → Finset ℕ} {ν μ : I → ℕ → ℝ}
    (hs : LocalScale l t h P X s ν)
    (ho : (∀ᶠ i in l, o i = ∅) ∨ PreviousPrimeBand l t h R o μ) :
    ∀ᶠ i in l, ∀ p ∈ s i ∪ o i, p.Prime := by
  have hc : ∀ᶠ i in l, ∀ p ∈ s i, p.Prime := by
    obtain ⟨_, _, H⟩ := hs.2
    filter_upwards [H] with i hi p hp using (hi.2.2.1.2 p hp).1
  have ho' : ∀ᶠ i in l, ∀ p ∈ o i, p.Prime := by
    rcases ho with ho | ho
    · filter_upwards [ho] with i hi p hp
      simp [hi] at hp
    · filter_upwards [ho.1] with i hi p hp using (hi.2.2.2 p hp).1
  filter_upwards [hc, ho'] with i hc ho p hp
  exact (Finset.mem_union.mp hp).elim (hc p) (ho p)

private theorem squaredPrimeModulus_eq {s : Finset ℕ} (p : s) (hp : p.val.Prime) :
    squaredPrimeModulus s p = p.val ^ 2 := by
  simp [squaredPrimeModulus, max_eq_right hp.one_le]

private theorem squaredPrime_coprime {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Pairwise (fun i j : s => Nat.Coprime (squaredPrimeModulus s i) (squaredPrimeModulus s j)) := by
  intro i j h
  have hi := hs i.val i.property
  have hj := hs j.val j.property
  rw [squaredPrimeModulus_eq i hi, squaredPrimeModulus_eq j hj]
  exact ((Nat.coprime_primes hi hj).mpr (fun he => h (Subtype.ext he))).pow _ _

private theorem squaredPrime_prod (s o : Finset ℕ) (hs : ∀ p ∈ s ∪ o, p.Prime) :
    (∏ p : (s ∪ o : Finset ℕ), (squaredPrimeModulus (s ∪ o) p : ℝ)) =
      (squarePeriod s o : ℝ) := by
  simp_rw [fun p : (s ∪ o : Finset ℕ) => squaredPrimeModulus_eq p (hs p.val p.property)]
  simp only [squarePeriod, Nat.cast_prod, Nat.cast_pow, Finset.univ_eq_attach]
  exact Finset.prod_attach (s ∪ o) (fun p : ℕ => (p : ℝ)^2)

theorem normalizedCRT : normalizedCRTStatement := by
  intro I l t h P X R s o ν μ hs ho B C ε hε
  obtain ⟨_, _, hx⟩ := hs.2
  filter_upwards [periodEstimate l t h P X R s o ν μ hs ho C B ε hε,
    eventually_prime_union hs ho, hx, hs.1.2.1] with i he hp hx hpos J hLen F hF
  let d := squaredPrimeModulus (s i ∪ o i)
  have hL : 0 < X i * Real.log (X i) ^ (-B) :=
    mul_pos (zero_lt_one.trans hx.1) (Real.rpow_pos_of_pos (Real.log_pos hx.1) _)
  have hJ := hL.trans_le hLen
  have hb := crtEstimate d (squaredPrime_coprime hp) J F (P i ^ C) hJ hF
  have hr : (∑ n ∈ J.integers, F (residueAt d n)) / J.length - residueMean d F =
      ((∑ n ∈ J.integers, F (residueAt d n)) - J.length * residueMean d F) / J.length := by
    field_simp
  rw [hr, abs_div, abs_of_pos hJ]
  apply (div_le_div_of_nonneg_right hb hJ.le).trans
  rw [squaredPrime_prod (s i) (o i) hp]
  apply (div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hpos.2).le _) (Nat.cast_nonneg _)) hL hLen).trans
  exact (le_abs_self _).trans he

theorem normalizedLocationCRT : normalizedLocationCRTStatement := by
  intro I l t h P X R Z s o ν μ hs ho a b B C ha hab hZ ε hε
  obtain ⟨_, _, hx⟩ := hs.2
  have hXt : Tendsto X l atTop := by
    apply tendsto_atTop_mono' l _ (log_X_tendsto hs)
    filter_upwards [hx] with i hi
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hi.1)]
  have hpw := ((tendsto_rpow_atTop (show 0 < ε / 2 by linarith)).comp hXt).eventually_ge_atTop (b - a)⁻¹
  filter_upwards [periodEstimate l t h P X R s o ν μ hs ho C B (ε / 2) (by linarith),
    eventually_prime_union hs ho, hx, hZ, hpw, hs.1.2.1] with i he hp hx hZ hpw hpos K V hN hV M hM hKM F hF hm
  let d := squaredPrimeModulus (s i ∪ o i)
  let E := Set.Ioc (a * Z i) (b * Z i)
  let N := fun z => (ShortInterval.mk z (V z)).integers.card
  have hL : 0 < X i * Real.log (X i) ^ (-B) :=
    mul_pos (zero_lt_one.trans hx.1) (Real.rpow_pos_of_pos (Real.log_pos hx.1) _)
  have hZi := hL.trans_le hZ
  have hE : a * Z i < b * Z i := mul_lt_mul_of_pos_right hab hZi
  obtain ⟨U, hU, hVU⟩ : ∃ U : ℝ → ℝ, Monotone U ∧ ∀ z ∈ E, V z = U z := by
    rcases hV with ⟨v, _, hv⟩ | ⟨θ, hθ, hv⟩
    · exact ⟨fun _ => v, monotone_const, fun z hz => hv z ⟨hz.1.le, hz.2⟩⟩
    · exact ⟨fun z => θ * z, fun _ _ hz => mul_le_mul_of_nonneg_left hz hθ,
        fun z hz => hv z ⟨hz.1.le, hz.2⟩⟩
  have hNC (z : ℝ) (hz : z ∈ E) : N z = (ShortInterval.mk z (U z)).integers.card := by
    dsimp [N]
    rw [hVU z hz]
  have hc := realLocationCRT d (squaredPrime_coprime hp) (a * Z i) (b * Z i) K U M F
    hE hU (fun z hz => by rw [← hVU z hz]; exact hN z ⟨hz.1.le, hz.2⟩) hF hm
  have h₁ := setIntegral_congr_fun (μ := volume) (s := E) measurableSet_Ioc
    (f := fun z => F (Int.fract z) (N z) (residueAt d ⌊z⌋))
    (g := fun z => F (Int.fract z) (ShortInterval.mk z (U z)).integers.card (residueAt d ⌊z⌋))
    (fun z hz => by dsimp only; rw [hNC z hz])
  have h₂ := setIntegral_congr_fun (μ := volume) (s := E) measurableSet_Ioc
    (f := fun z => residueMean d (F (Int.fract z) (N z)))
    (g := fun z => residueMean d (F (Int.fract z) (ShortInterval.mk z (U z)).integers.card))
    (fun z hz => by dsimp only; rw [hNC z hz])
  dsimp only
  change |(∫ z in E, _) - (∫ z in E, _)| / _ ≤ _
  rw [h₁, h₂]
  have hba := sub_pos.mpr hab
  have hProd : 0 ≤ ∏ p : (s i ∪ o i : Finset ℕ), (d p : ℝ) := by positivity
  calc
    _ ≤ ((K + 1 : ℝ) * M * ∏ p : (s i ∪ o i : Finset ℕ), (d p : ℝ)) /
          ((b - a) * Z i) := div_le_div_of_nonneg_right hc (mul_pos hba hZi).le
    _ ≤ (P i ^ C * (squarePeriod (s i) (o i) : ℝ)) /
          ((b - a) * (X i * Real.log (X i) ^ (-B))) := by
      rw [← squaredPrime_prod (s i) (o i) hp]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKM hProd)
        (mul_pos hba hZi).le).trans ?_
      exact div_le_div_of_nonneg_left (mul_nonneg
        (Real.rpow_nonneg (zero_lt_one.trans hpos.2).le _) hProd)
        (mul_pos hba hL) (mul_le_mul_of_nonneg_left hZ hba.le)
    _ ≤ _ := by
      rw [show P i ^ C * (squarePeriod (s i) (o i) : ℝ) /
          ((b - a) * (X i * Real.log (X i) ^ (-B))) =
          (b - a)⁻¹ * (P i ^ C * (squarePeriod (s i) (o i) : ℝ) /
            (X i * Real.log (X i) ^ (-B))) by
        rw [div_mul_eq_div_div, div_eq_mul_inv _ (b - a), mul_comm _ (b - a)⁻¹, mul_div_assoc]]
      have hX := zero_lt_one.trans hx.1
      calc
        _ ≤ X i ^ (ε / 2) * X i ^ (-1 + ε / 2) :=
          mul_le_mul hpw ((le_abs_self _).trans he) (div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hpos.2).le _) (Nat.cast_nonneg _)) hL.le) (by positivity)
        _ = _ := by rw [← Real.rpow_add hX, show ε / 2 + (-1 + ε / 2) = -1 + ε by ring]

private def primeCount (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ s, if p ∣ n then 1 else 0

private theorem primeCount_nonneg (s : Finset ℕ) (n : ℕ) : 0 ≤ primeCount s n :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private theorem primeCount_mono {s r : Finset ℕ} (hs : s ⊆ r) (n : ℕ) :
    primeCount s n ≤ primeCount r n :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by split_ifs <;> norm_num

private theorem band_inv_sum (s : Finset ℕ) (P : ℝ)
    (hs : ∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) :
    (∑ p ∈ s, (1 : ℝ) / p) ≤ 3 := by
  by_cases hP : 1 ≤ P
  · have hpos : 0 < P := zero_lt_one.trans_le hP
    calc
      _ ≤ ∑ _p ∈ s, 1 / P :=
        Finset.sum_le_sum fun p hp => one_div_le_one_div_of_le hpos (hs p hp).2.1
      _ = (s.card : ℝ) / P := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ hpos).mpr (prime_band_card_bound s P hP fun p hp => (hs p hp).2.2)
  · have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have hh : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
      linarith [(hs p hp).2.2]
    simp [he]

private theorem band_weight_bounds (s : Finset ℕ) (ν : ℕ → ℝ) (P A : ℝ)
    (hs : PrimeBandLaw P s ν) (_ha : 0 ≤ A) (hA : P / (s.card : ℝ) ≤ A) :
    ∀ n : ℕ, (0 ≤ currentWeight s ν n ∧ currentWeight s ν n ≤ 4 * A * primeCount s n) ∧
      (0 ≤ previousWeight (some (s, ν)) n ∧
        previousWeight (some (s, ν)) n ≤ (4 * A * primeCount s n) ^ 2) := by
  classical
  intro n
  have hb (p : ℕ) (hp : p ∈ s) : ν p * (p : ℝ) ≤ 4 * A := by
    apply (mul_le_mul (hs.2 p hp).2.2.2.2 (hs.2 p hp).2.2.1 (Nat.cast_nonneg p)
      (div_nonneg (by norm_num) (Nat.cast_nonneg _))).trans
    calc
      _ = 4 * (P / (s.card : ℝ)) := by ring
      _ ≤ _ := by linarith
  have hnn (p : ℕ) (hp : p ∈ s) :
      0 ≤ ν p * (if p ∣ n then (p : ℝ) else 0) :=
    mul_nonneg (hs.1.1 _ hp) (by split_ifs <;> positivity)
  rw [Quant.current_weight_formula, Quant.previous_weight_formula.2]
  refine ⟨⟨Finset.sum_nonneg hnn, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold primeCount
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hn : p ∣ n <;> simp [hn, hb p hp]
  · exact Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq =>
      mul_nonneg (mul_nonneg (hs.1.1 p hp) (hs.1.1 q hq)) (by split_ifs <;> positivity)
  · have hh : (∑ p ∈ s, ∑ q ∈ s, (ν p * ν q) *
          (if p * q ∣ n then ((p * q : ℕ) : ℝ) else 0)) ≤
        (∑ p ∈ s, ν p * (if p ∣ n then (p : ℝ) else 0)) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      by_cases hpq : p * q ∣ n
      · rw [ite_eq_left hpq, ite_eq_left ((dvd_mul_right p q).trans hpq),
          ite_eq_left ((dvd_mul_left q p).trans hpq), Nat.cast_mul]
        ring_nf
        rfl
      · rw [ite_eq_right hpq, mul_zero]
        exact mul_nonneg (hnn p hp) (hnn q hq)
    refine hh.trans (pow_le_pow_left₀ (Finset.sum_nonneg hnn) ?_ 2)
    unfold primeCount
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hn : p ∣ n <;> simp [hn, hb p hp]

private theorem qBound_le_prime {I : Type*} {l : Filter I} {t h P : I → ℝ}
    {f : I → ℝ} (hs : GrowthRegime l t h P) (hf : QBound l t f) :
    ∀ᶠ i in l, |f i| ≤ P i := by
  obtain ⟨C, _, hC⟩ := hf
  have hh := Quant.exponential_subpower l t h P hs C
  have hp := Quant.short_length_subpower l t h P hs
  filter_upwards [hC, hh.1, hp.1, (tendsto_order.mp hh.2).2 1 one_pos,
    (tendsto_order.mp hp.2).2 1 one_pos] with i hC hh hp hl₁ hl₂
  have h₁ := (div_lt_iff₀ (Real.log_pos hh.2)).mp hl₁
  have h₂ := (div_lt_iff₀ (Real.log_pos hp.2)).mp hl₂
  rw [one_mul] at h₁ h₂
  exact hC.trans ((Real.log_le_log_iff hh.1 hp.1).mp h₁.le |>.trans
    ((Real.log_le_log_iff hp.1 (zero_lt_one.trans hp.2)).mp h₂.le))

private theorem inverse_X_le_inverse_P {I : Type*} {l : Filter I}
    {t h P X : I → ℝ} {s : I → Finset ℕ} {ν : I → ℕ → ℝ}
    (hs : LocalScale l t h P X s ν) :
    ∀ᶠ i in l, X i ^ (-1 / 2 : ℝ) ≤ P i ^ (-1 : ℝ) := by
  obtain ⟨_, _, hx⟩ := hs.2
  filter_upwards [hx, hs.1.2.1] with i hx hp
  have hX := zero_lt_one.trans hx.1
  have hP := zero_lt_one.trans hp.2
  have h := hx.2.1.trans ((Real.rpow_le_rpow (Real.log_nonneg hx.1.le)
    (by linarith [Real.log_le_sub_one_of_pos hX] : Real.log (X i) ≤ X i) (by norm_num)).trans
    (Real.rpow_le_rpow_of_exponent_le hx.1.le (show (1 / 5 : ℝ) ≤ 1 / 2 by norm_num)))
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hX.le, Real.rpow_neg_one]
  exact inv_anti₀ hP h

private theorem count_moment_bound {I : Type*} {l : Filter I} {t h P X R : I → ℝ}
    {s o : I → Finset ℕ} {ν μ : I → ℕ → ℝ}
    (hs : LocalScale l t h P X s ν)
    (ho : (∀ᶠ i in l, o i = ∅) ∨ PreviousPrimeBand l t h R o μ)
    (k : ℕ) (B : ℝ) :
    ∀ᶠ i in l, ∀ (J : ShortInterval), 0 ≤ J.v →
    X i * Real.log (X i) ^ (-B) ≤ J.length →
    ∀ a u : ℝ, 0 ≤ a → a ≤ P i →
      longMean J (fun n => if u < primeCount (s i ∪ o i) n then
        a * (1 + primeCount (s i ∪ o i) n) ^ k else 0) ≤
      a * ((k.factorial : ℝ) * Real.exp (1 + (Real.exp 2 - 1) * 6)) * Real.exp (-u) +
        X i ^ (-1 / 2 : ℝ) := by
  classical
  obtain ⟨_, _, hdata⟩ := hs.2
  have hold : ∀ᶠ i in l, (∀ p ∈ o i, (p : ℝ) ≤ 2 * P i) ∧
      (∑ p ∈ o i, (1 : ℝ) / p) ≤ 3 := by
    rcases ho with ho | ho
    · filter_upwards [ho] with i hi using (by simp [hi])
    · filter_upwards [ho.1, old_scale_le_new hs.1 ho] with i ho hRP
      exact ⟨fun p hp => (ho.2.2.2 p hp).2.2.1.trans (by linarith),
        band_inv_sum (o i) (R i) fun p hp =>
          ⟨(ho.2.2.2 p hp).1, (ho.2.2.2 p hp).2.1, (ho.2.2.2 p hp).2.2.1⟩⟩
  have hP4 : ∀ᶠ i in l, 4 ≤ P i := by
    filter_upwards [(log_P_tendsto hs.1).eventually_ge_atTop 4, hs.1.2.1] with i hi hp
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hp.2)]
  filter_upwards [hdata, hold, eventually_prime_union hs ho, hP4,
    periodEstimate l t h P X R s o ν μ hs ho (↑(2 * k + 1 : ℕ)) B (1 / 2) (by norm_num)]
    with i hdata hold hp hP4 herr J hv hLen a u ha haP
  let T := s i ∪ o i
  let d := currentModulus T
  let cnt (r : ∀ p : T, ZMod (d p)) : ℝ := successCount d (fun _ => {0}) r
  let F (r : ∀ p : T, ZMod (d p)) := if u < cnt r then a * (1 + cnt r) ^ k else 0
  have hd (p : T) : d p = p.val := max_eq_right (hp p.val p.property).one_le
  have hcop : Pairwise (fun p q : T => Nat.Coprime (d p) (d q)) := by
    intro p q hn
    rw [hd, hd]
    exact (Nat.coprime_primes (hp p.val p.property) (hp q.val q.property)).mpr
      (fun he => hn (Subtype.ext he))
  have hcard : (T.card : ℝ) ≤ 3 * P i := by
    apply prime_band_card_bound T (P i) (by linarith)
    intro p hp
    exact (Finset.mem_union.mp hp).elim (fun h => (hdata.2.2.1.2 p h).2.2.1) (hold.1 p)
  have hsix : (∑ p : T, (1 : ℝ) / d p) ≤ 6 := by
    simp_rw [hd]
    rw [Finset.sum_coe_sort T (fun p : ℕ => (1 : ℝ) / p)]
    dsimp [T]
    have hc := band_inv_sum (s i) (P i) fun p hp =>
      ⟨(hdata.2.2.1.2 p hp).1, (hdata.2.2.1.2 p hp).2.1, (hdata.2.2.1.2 p hp).2.2.1⟩
    have hu := Finset.sum_union_inter (s₁ := s i) (s₂ := o i) (f := fun p : ℕ => (1 : ℝ) / p)
    have hn : 0 ≤ ∑ p ∈ s i ∩ o i, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
    linarith [hold.2]
  have hF (r) : |F r| ≤ P i ^ ((2 * k + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have hcnt : cnt r ≤ T.card := by
      change (↑((Finset.univ.filter fun p : T => r p ∈ ({0} : Finset (ZMod (d p)))).card) : ℝ) ≤ _
      exact_mod_cast (Finset.card_filter_le (s := (Finset.univ : Finset T)) _).trans_eq (by simp)
    have h1 : 1 + cnt r ≤ P i ^ (2 : ℕ) := by
      have h := mul_le_mul_of_nonneg_right hP4 (show 0 ≤ P i by linarith)
      nlinarith
    unfold F
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      calc
        _ ≤ P i * (P i ^ (2 : ℕ)) ^ k :=
          mul_le_mul haP (pow_le_pow_left₀ (by positivity) h1 _) (by positivity) (by linarith)
        _ = _ := by rw [← pow_mul, pow_succ, mul_comm]
    · simp only [abs_zero]
      positivity
  have hprod : (∏ p : T, (d p : ℝ)) ≤ (squarePeriod (s i) (o i) : ℝ) := by
    rw [← squaredPrime_prod (s i) (o i) hp]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro p _
    rw [hd, squaredPrimeModulus_eq p (hp p.val p.property), Nat.cast_pow]
    have h : (1 : ℝ) ≤ p.val := by exact_mod_cast (hp p.val p.property).one_le
    nlinarith
  have hL : 0 < X i * Real.log (X i) ^ (-B) :=
    mul_pos (zero_lt_one.trans hdata.1) (Real.rpow_pos_of_pos (Real.log_pos hdata.1) _)
  have hJ := hL.trans_le hLen
  have htest := crtEstimate d hcop J F _ hJ hF
  have hcount (n : ℤ) (hn : n ∈ J.integers) : cnt (residueAt d n) = primeCount T n.toNat := by
    have hn' : 0 ≤ n := by exact_mod_cast hv.trans ((LocalUniformity.mem_integers J n).1 hn).1.le
    have he (p : T) : residueAt d n p = 0 ↔ p.val ∣ n.toNat := by
      rw [residueAt, ZMod.intCast_zmod_eq_zero_iff_dvd, hd]
      conv_lhs => rw [← Int.toNat_of_nonneg hn']
      exact Int.natCast_dvd_natCast
    have hc : cnt (residueAt d n) =
        ∑ p : T, if residueAt d n p = 0 then (1 : ℝ) else 0 := by
      simp only [cnt, successCount, Finset.mem_singleton, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hc, he]
    exact Finset.sum_coe_sort T (fun p : ℕ => if p ∣ n.toNat then (1 : ℝ) else 0)
  have hreal : longMean J (fun n => if u < primeCount T n then
        a * (1 + primeCount T n) ^ k else 0) =
      (∑ n ∈ J.integers, F (residueAt d n)) / J.length := by
    unfold longMean
    congr 1
    exact Finset.sum_congr rfl fun n hn => by simp only [F, hcount n hn]
  have hErr : |(∑ n ∈ J.integers, F (residueAt d n)) / J.length - residueMean d F| ≤
      X i ^ (-1 / 2 : ℝ) := by
    have he : (∑ n ∈ J.integers, F (residueAt d n)) / J.length - residueMean d F =
        ((∑ n ∈ J.integers, F (residueAt d n)) - J.length * residueMean d F) / J.length := by
      field_simp
    rw [he, abs_div, abs_of_pos hJ]
    have hB : 0 ≤ P i ^ ((2 * k + 1 : ℕ) : ℝ) := Real.rpow_nonneg (by linarith) _
    refine (div_le_div_of_nonneg_right htest hJ.le).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hB) hJ.le).trans ?_)
    refine (div_le_div_of_nonneg_left (mul_nonneg hB (Nat.cast_nonneg _)) hL hLen).trans ?_
    rw [show (-1 / 2 : ℝ) = -1 + 1 / 2 by ring]
    exact (le_abs_self _).trans herr
  have hpoint (r) : F r ≤
      (a * ((k.factorial : ℝ) * Real.exp 1) * Real.exp (-u)) * Real.exp (2 * cnt r) := by
    unfold F
    split_ifs with hr
    · have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hk := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (x := 1 + cnt r)
        (by positivity) k)
      have hExp : Real.exp (1 + cnt r) ≤ Real.exp 1 * Real.exp (-u) * Real.exp (2 * cnt r) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        _ ≤ a * (Real.exp (1 + cnt r) * (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left hk ha
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hExp hfac.le) ha
          convert h using 1 <;> ring
    · positivity
  have hMean := singleton_exp_mean d (fun _ => 0) 2 (by norm_num)
  have hh : residueMean d F ≤ a * ((k.factorial : ℝ) *
      Real.exp (1 + (Real.exp 2 - 1) * 6)) * Real.exp (-u) := by
    refine (residueMean_mono d hpoint).trans ?_
    rw [residueMean_mul]
    apply (mul_le_mul_of_nonneg_left hMean (by positivity)).trans
    rw [Real.exp_add]
    calc
      _ ≤ (a * ((k.factorial : ℝ) * Real.exp 1) * Real.exp (-u)) *
          Real.exp ((Real.exp 2 - 1) * 6) := by
        gcongr
        exact sub_nonneg.mpr (by simp)
      _ = _ := by ring
  rw [hreal]
  linarith [(le_abs_self _).trans hErr]

private theorem longMean_mono (J : ShortInterval) (hJ : 0 < J.length)
    {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) : longMean J f ≤ longMean J g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => h n.toNat) hJ.le

private theorem qBound_rpow_temperature {I : Type*} {l : Filter I} {t : I → ℝ}
    (ht : Tendsto t l atTop) (C : ℝ) (hC : 0 < C) : QBound l t (fun i => t i ^ C) := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 1] with i hi
  have hp := Real.rpow_nonneg (zero_le_one.trans hi) C
  rw [abs_of_nonneg hp]
  linarith [Real.add_one_le_exp (t i ^ C)]

theorem longWeightMoments : longWeightMomentsStatement := by
  classical
  intro I l t h P X R s old ν μ active hs ho kind
  dsimp only
  let D (i : I) := localWeight kind (s i) (ν i) (oldLaw active old μ i)
  let o (i : I) := if active then old i else ∅
  let b (i : I) := if active then R i / ((old i).card : ℝ) else 0
  have ht := hs.1.1
  obtain ⟨C, hC, hd⟩ := hs.2
  let e (i : I) := Real.exp (t i ^ C)
  let a (i : I) := (1 + 4 * e i) * (1 + 4 * b i) ^ (2 : ℕ)
  have hE : QBound l t e :=
    ⟨C, hC, Eventually.of_forall fun _ => by simp [e]⟩
  have hOld : (∀ᶠ i in l, o i = ∅) ∨ PreviousPrimeBand l t h R o μ := by
    cases active
    · exact Or.inl (Eventually.of_forall fun _ => rfl)
    · exact Or.inr (ho rfl)
  have hB : QBound l t b := by
    cases active
    · exact qBound_const ht 0
    · exact (ho rfl).2.2
  have haQ : QBound l t a := qBound_mul ht
    (qBound_add ht (qBound_const ht 1) (qBound_mul ht (qBound_const ht 4) hE))
    (qBound_pow ht (qBound_add ht (qBound_const ht 1) (qBound_mul ht (qBound_const ht 4) hB)) 2)
  have oldData : ∀ᶠ i in l, 0 ≤ b i ∧
      ∀ r ρ, oldLaw active old μ i = some (r, ρ) →
        PrimeBandLaw (R i) r ρ ∧ R i ≤ P i ∧ Disjoint (s i) r ∧
        R i / (r.card : ℝ) ≤ b i := by
    cases active
    · exact Eventually.of_forall fun i => ⟨le_rfl, by simp [oldLaw]⟩
    · have hprev := ho rfl
      have hdis := Quant.previous_band_disjoint l t h P R s old ν μ hs.1 hprev
        (hd.mono fun _ hd => hd.2.2.1)
      filter_upwards [hprev.1, old_scale_le_new hs.1 hprev, hdis] with i hi hRP hdis
      refine ⟨div_nonneg hi.2.1.le (Nat.cast_nonneg _), ?_⟩
      intro r ρ he
      have hh : (old i, μ i) = (r, ρ) := Option.some.inj he
      cases hh
      exact ⟨hi.2.2, hRP, hdis, le_rfl⟩
  have hWeights : ∀ᶠ i in l, 1 ≤ a i ∧ ∀ n : ℕ,
      0 ≤ D i n ∧ D i n ≤ a i * (1 + primeCount (s i ∪ o i) n) ^ (3 : ℕ) := by
    filter_upwards [hd, oldData] with i hd hold
    have he₀ : 0 ≤ e i := Real.exp_nonneg _
    have hA₁ : 1 ≤ 1 + 4 * e i := by linarith
    have hB₁ : 1 ≤ 1 + 4 * b i := by linarith [hold.1]
    have hB₀ : 0 ≤ 1 + 4 * b i := zero_le_one.trans hB₁
    have hA₂ : 1 ≤ (1 + 4 * b i) ^ (2 : ℕ) :=
      one_le_pow₀ hB₁
    have ha₁ : 1 ≤ a i := by
      exact one_le_mul_of_one_le_of_one_le hA₁ hA₂
    refine ⟨ha₁, fun n => ?_⟩
    have hcur : P i / ((s i).card : ℝ) ≤ e i := by
      have hcard : (0 : ℝ) < (s i).card := by
        by_contra! he
        have he' : (s i).card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast he)
        have hh := (hd.2.2.1.1).2
        simp [Finset.card_eq_zero.mp he'] at hh
      have hh := mul_le_mul_of_nonneg_right hd.2.2.2 (Real.exp_nonneg (t i ^ C))
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hh
      exact (div_le_iff₀ hcard).mpr (by simpa [e, mul_comm] using hh)
    let x := 1 + primeCount (s i ∪ o i) n
    have hx : 1 ≤ x := by
      dsimp [x]
      linarith [primeCount_nonneg (s i ∪ o i) n]
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have h₁ : 0 ≤ currentWeight (s i) (ν i) n ∧
        currentWeight (s i) (ν i) n ≤ (1 + 4 * e i) * x := by
      obtain ⟨hn, hb⟩ := (band_weight_bounds _ _ _ _ hd.2.2.1 he₀ hcur n).1
      refine ⟨hn, hb.trans ?_⟩
      apply mul_le_mul (by linarith) _ (primeCount_nonneg _ _) (by linarith)
      dsimp [x]
      linarith [primeCount_mono (Finset.subset_union_left : s i ⊆ s i ∪ o i) n]
    have h₂ : 0 ≤ previousWeight (oldLaw active old μ i) n ∧
        previousWeight (oldLaw active old μ i) n ≤ ((1 + 4 * b i) * x) ^ (2 : ℕ) := by
      cases he : oldLaw active old μ i with
      | none =>
        simp only [previousWeight]
        exact ⟨zero_le_one, one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB₁ hx)⟩
      | some p =>
        obtain ⟨r, ρ⟩ := p
        have ho' : r = o i := by
          cases active
          · simp [oldLaw] at he
          · exact congrArg Prod.fst (Option.some.inj he).symm
        obtain ⟨hl, _, _, hb⟩ := hold.2 r ρ he
        obtain ⟨hn, hle⟩ := (band_weight_bounds _ _ _ _ hl hold.1 hb n).2
        refine ⟨hn, hle.trans (pow_le_pow_left₀ (mul_nonneg (by linarith [hold.1]) (primeCount_nonneg _ _)) ?_ _)⟩
        apply mul_le_mul (by linarith) _ (primeCount_nonneg _ _) (by linarith [hold.1])
        rw [ho']
        dsimp [x]
        linarith [primeCount_mono (Finset.subset_union_right : o i ⊆ s i ∪ o i) n]
    have hprod : ((1 + 4 * b i) * x) ^ (2 : ℕ) * ((1 + 4 * e i) * x) =
        a i * x ^ (3 : ℕ) := by dsimp [a]; ring
    change 0 ≤ localWeight kind _ _ _ _ ∧ localWeight kind _ _ _ _ ≤ a i * x ^ (3 : ℕ)
    rw [← hprod]
    cases kind with
    | current =>
      exact ⟨h₁.1, h₁.2.trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB₁ hx)))⟩
    | previous =>
      exact ⟨h₂.1, h₂.2.trans (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hA₁ hx))⟩
    | product =>
      exact ⟨mul_nonneg h₂.1 h₁.1, mul_le_mul h₂.2 h₁.2 h₁.1 (by positivity)⟩
  have hMom (m : ℕ) (B : ℝ) :
      ∀ᶠ i in l, ∀ (J : ShortInterval), 0 ≤ J.v →
      X i * Real.log (X i) ^ (-B) ≤ J.length →
      ∀ u : ℝ, |longMean J (fun n => if a i * (1 + u) ^ (3 : ℕ) < D i n
          then D i n ^ m else 0)| ≤
        a i ^ m * ((((3 * m).factorial : ℕ) : ℝ) * Real.exp (1 + (Real.exp 2 - 1) * 6)) *
          Real.exp (-u) + X i ^ (-1 / 2 : ℝ) := by
    filter_upwards [hWeights, qBound_le_prime hs.1 (qBound_pow ht haQ m),
      count_moment_bound hs hOld (3 * m) B, hd] with i hw haP hm hd J hv hL u
    have hJ := (mul_pos (zero_lt_one.trans hd.1) (Real.rpow_pos_of_pos (Real.log_pos hd.1) _)).trans_le hL
    have ha := zero_le_one.trans hw.1
    have hnn : 0 ≤ longMean J (fun n => if a i * (1 + u) ^ (3 : ℕ) < D i n then D i n ^ m else 0) :=
      div_nonneg (Finset.sum_nonneg fun n _ => by
        dsimp only
        split_ifs
        · exact pow_nonneg (hw.2 n.toNat).1 _
        · exact le_rfl) hJ.le
    rw [abs_of_nonneg hnn]
    refine (longMean_mono J hJ (g := fun n => if u < primeCount (s i ∪ o i) n then
        a i ^ m * (1 + primeCount (s i ∪ o i) n) ^ (3 * m) else 0) ?_).trans ?_
    · intro n
      split_ifs with hn hu hu
      · rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (hw.2 n).1 (hw.2 n).2 _
      · exfalso
        have hx : 0 ≤ 1 + primeCount (s i ∪ o i) n := by linarith [primeCount_nonneg (s i ∪ o i) n]
        exact (not_lt_of_ge ((hw.2 n).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx (by linarith [not_lt.mp hu]) _) ha))) hn
      · exact mul_nonneg (pow_nonneg ha _) (pow_nonneg (by linarith [primeCount_nonneg (s i ∪ o i) n]) _)
      · rfl
    · exact hm J hv hL (a i ^ m) u (pow_nonneg ha _) ((le_abs_self _).trans haP)
  have hPlain (m : ℕ) (B : ℝ) :
      ∀ᶠ i in l, ∀ (J : ShortInterval), 0 ≤ J.v →
      X i * Real.log (X i) ^ (-B) ≤ J.length →
      |longMean J (fun n => D i n ^ m)| ≤
        a i ^ m * ((((3 * m).factorial : ℕ) : ℝ) * Real.exp (1 + (Real.exp 2 - 1) * 6)) *
          Real.exp 1 + 1 := by
    filter_upwards [hWeights, qBound_le_prime hs.1 (qBound_pow ht haQ m),
      count_moment_bound hs hOld (3 * m) B, hd] with i hw haP hm hd J hv hL
    have hJ := (mul_pos (zero_lt_one.trans hd.1) (Real.rpow_pos_of_pos (Real.log_pos hd.1) _)).trans_le hL
    have hn : 0 ≤ longMean J (fun n => D i n ^ m) :=
      div_nonneg (Finset.sum_nonneg fun n _ => pow_nonneg (hw.2 n.toNat).1 _) hJ.le
    rw [abs_of_nonneg hn]
    refine (longMean_mono J hJ (g := fun n => if (-1 : ℝ) < primeCount (s i ∪ o i) n then
        a i ^ m * (1 + primeCount (s i ∪ o i) n) ^ (3 * m) else 0) ?_).trans ?_
    · intro n
      rw [ite_eq_left (show (-1 : ℝ) < primeCount (s i ∪ o i) n by linarith [primeCount_nonneg (s i ∪ o i) n]), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (hw.2 n).1 (hw.2 n).2 _
    · refine (hm J hv hL (a i ^ m) (-1) (pow_nonneg (zero_le_one.trans hw.1) _)
        ((le_abs_self _).trans haP)).trans ?_
      simp only [neg_neg]
      gcongr
      exact Real.rpow_le_one_of_one_le_of_nonpos hd.1.le (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro m
    let c := ((((3 * m).factorial : ℕ) : ℝ) * Real.exp (1 + (Real.exp 2 - 1) * 6)) * Real.exp 1
    obtain ⟨E, hE, he⟩ := qBound_add ht (qBound_mul ht (qBound_pow ht haQ m)
      (qBound_const ht c)) (qBound_const ht 1)
    refine ⟨E, hE, fun B _ => ?_⟩
    filter_upwards [hPlain m B, he] with i hi he J hv hL
    refine (hi J hv hL).trans ?_
    simpa only [c, mul_assoc] using (le_abs_self _).trans he
  · intro J hJ ε hε
    obtain ⟨B, _, hJ⟩ := hJ
    have hP8 : ∀ᶠ i in l, 8 ≤ P i := by
      filter_upwards [(log_P_tendsto hs.1).eventually_ge_atTop 8, hs.1.2.1] with i hi hp
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hp.2)]
    filter_upwards [hd, hJ, hP8, oldData, eventually_prime_union hs hOld,
      periodEstimate l t h P X R s o ν μ hs hOld 4 B ε hε] with i hd hJ hP8 hOld' hp herr
    have hL : 0 < X i * Real.log (X i) ^ (-B) :=
      mul_pos (zero_lt_one.trans hd.1) (Real.rpow_pos_of_pos (Real.log_pos hd.1) _)
    have hJ' := hL.trans_le hJ.2.1
    have hf := finite_weight_mean (s i) (ν i) (oldLaw active old μ i) (P i) (by linarith)
      hd.2.2.1.1 (fun p hp => ⟨(hd.2.2.1.2 p hp).1.pos, (hd.2.2.1.2 p hp).2.2.1⟩)
      (fun r ρ he => by
        obtain ⟨hr, hRP, hdis, _⟩ := hOld'.2 r ρ he
        refine ⟨hr.1, fun q hq => ⟨(hr.2 q hq).1.pos, (hr.2 q hq).2.2.1.trans (by linarith)⟩,
          fun p hp q hq => ?_⟩
        exact (Nat.coprime_primes (hd.2.2.1.2 p hp).1 (hr.2 q hq).1).mpr
          (fun he => Finset.disjoint_left.mp hdis hp (he ▸ hq))) kind (J i) hJ' hJ.1
    apply hf.trans
    have hper : (1 : ℝ) ≤ squarePeriod (s i) (o i) := by
      unfold squarePeriod
      push_cast
      exact Finset.one_le_prod₀ fun p hp' => one_le_pow₀
        (by exact_mod_cast (hp p hp').one_le)
    have hP : 0 ≤ P i := by linarith
    have hpow : (2 * P i) ^ (3 : ℕ) ≤ P i ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ]
      calc
        _ = P i ^ (3 : ℕ) * 8 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP8 (by positivity)
    exact (div_le_div_of_nonneg_right
      (hpow.trans (le_mul_of_one_le_right (Real.rpow_nonneg hP _) hper)) hJ'.le).trans
      ((div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hP _) (Nat.cast_nonneg _))
        hL hJ.2.1).trans ((le_abs_self _).trans herr))
  · intro A hA
    have ha := haQ
    obtain ⟨E, hE, he⟩ := ha
    -- The extra power of t absorbs every fixed moment order eventually.
    let u (i : I) := t i ^ A + t i ^ (E + 1)
    have huQ : QBound l t u :=
      qBound_add ht (qBound_rpow_temperature ht A hA)
        (qBound_rpow_temperature ht (E + 1) (by linarith))
    refine ⟨fun i => a i * (1 + u i) ^ (3 : ℕ),
      qBound_mul ht haQ (qBound_pow ht (qBound_add ht (qBound_const ht 1) huQ) 3), ?_⟩
    intro m B _
    obtain ⟨K, hK, hfast⟩ := (Quant.inverse_powers_negligible l t h P hs.1 1 one_pos).2 A hA
    let c := (((3 * m).factorial : ℕ) : ℝ) * Real.exp (1 + (Real.exp 2 - 1) * 6)
    refine ⟨c + K, by have : 0 ≤ c := by dsimp [c]; positivity
                      linarith, ?_⟩
    filter_upwards [hMom m B, he, hfast, inverse_X_le_inverse_P hs,
      ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (m : ℝ)] with i hm he hf hx ht₁ hmt J hv hL
    refine (hm J hv hL (u i)).trans ?_
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hpower : a i ^ m ≤ Real.exp (t i ^ (E + 1)) := calc
      _ ≤ |a i| ^ m := by
        rw [← abs_pow]
        exact le_abs_self _
      _ ≤ (Real.exp (t i ^ E)) ^ m := pow_le_pow_left₀ (abs_nonneg _) he _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, Real.rpow_add_one (by linarith : t i ≠ 0), mul_comm (m : ℝ)]
        exact mul_le_mul_of_nonneg_left hmt (Real.rpow_nonneg (by linarith) _)
    have hmul : a i ^ m * c * Real.exp (-(u i)) ≤ c * Real.exp (-(t i ^ A)) := by
      calc
        _ ≤ Real.exp (t i ^ (E + 1)) * c * Real.exp (-(u i)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpower hc)
            (Real.exp_nonneg _)
        _ = _ := by rw [mul_comm (Real.exp (t i ^ (E + 1))) c, mul_assoc, ← Real.exp_add]
                    congr 2
                    dsimp [u]
                    ring
    have hex : X i ^ (-1 / 2 : ℝ) ≤ K * Real.exp (-(t i ^ A)) :=
      hx.trans ((le_abs_self _).trans hf)
    change a i ^ m * c * Real.exp (-(u i)) + X i ^ (-1 / 2 : ℝ) ≤ _
    rw [add_mul]
    exact add_le_add hmul hex

theorem integerWindowBound : integerWindowBoundStatement := by
  intro V E M hM hV
  refine ⟨⌊M + 1⌋₊, (Nat.floor_le (by linarith)).trans (by linarith), ?_⟩
  intro z hz
  obtain ⟨hn, hu⟩ := hV z hz
  refine ⟨hn, Nat.le_floor ?_⟩
  change (↑(Finset.Ioc ⌊z⌋ ⌊z + V z⌋).card : ℝ) ≤ M + 1
  rw [Int.card_Ioc]
  have hi : 0 ≤ ⌊z + V z⌋ - ⌊z⌋ :=
    sub_nonneg.mpr (Int.floor_mono (by linarith))
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hi, Int.cast_sub]
  linarith [Int.floor_le (z + V z), Int.lt_floor_add_one z]

theorem intervalRegimeLocationInputs : intervalRegimeLocationInputsStatement := by
  intro I l t h P X Z a b J V hs hV
  obtain ⟨_, _, _, c, d, B, hc, hcd, _, hv⟩ := hV
  have hd := hc.trans_le hcd
  have hh := Quant.short_length_subpower l t h P hs
  have hPh : ∀ᶠ i in l, h i ≤ P i := by
    filter_upwards [hh.1, (tendsto_order.mp hh.2).2 1 one_pos] with i hp hi
    have hh := (div_lt_iff₀ (Real.log_pos hp.2)).mp hi
    exact (Real.log_le_log_iff hp.1 (zero_lt_one.trans hp.2)).1 (by simpa using hh.le)
  have hlarge : ∀ᶠ i in l, max 4 d ≤ P i := by
    filter_upwards [(log_P_tendsto hs).eventually_ge_atTop (max 4 d), hs.2.1] with i hi hp
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hp.2)]
  refine ⟨B, ((J + 3 : ℕ) : ℝ), hv.mono (fun _ hi => hi.2.2.1), ?_⟩
  filter_upwards [hv, hPh, hlarge, hs.2.1] with i hv hPh hlarge hi j hj hj'
  obtain ⟨hbounds, v, hpos, hV⟩ := hv.2.2.2.2 j hj hj'
  have hp0 := (zero_lt_one.trans hi.2).le
  have hh0 := (zero_lt_one.trans hi.1).le
  have hhP : 0 ≤ h i * P i ^ j := mul_nonneg hh0 (pow_nonneg hp0 _)
  obtain ⟨K, hK, hK'⟩ := integerWindowBound (V i j) (locationRange (Z i) a b)
    (d * (h i * P i ^ j)) (mul_nonneg hd.le hhP) fun z hz =>
      ⟨(mul_nonneg hc.le hhP).trans (hbounds z hz).1, (hbounds z hz).2⟩
  have hM : d * (h i * P i ^ j) ≤ P i ^ (J + 2) := by
    have hP : 0 ≤ P i := by linarith [le_max_left (4 : ℝ) d]
    have hP1 : 1 ≤ P i := by linarith [le_max_left (4 : ℝ) d]
    have h := mul_le_mul (le_max_right (4 : ℝ) d |>.trans hlarge)
      (mul_le_mul hPh (pow_le_pow_right₀ hP1 hj') (pow_nonneg hp0 _) hP)
      hhP hP
    convert h using 1
    rw [pow_succ, pow_succ]
    ring
  have hP4 : 4 ≤ P i := (le_max_left (4 : ℝ) d).trans hlarge
  have hpw : 1 ≤ P i ^ (J + 2) := one_le_pow₀ (by linarith)
  refine ⟨K, ?_, hK', hV.imp (fun hv => ⟨v, hpos.le, hv⟩) (fun hv => ⟨v, hpos.le, hv⟩)⟩
  rw [Real.rpow_natCast, show J + 3 = (J + 2) + 1 by omega, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hP4 (zero_le_one.trans hpw)]

theorem rescaledLocationWindow : rescaledLocationWindowStatement := by
  intro Z a b δ V hδ
  have he (z : ℝ) : z ∈ locationRange (Z / δ) a b ↔ δ * z ∈ locationRange Z a b := by
    change a * (Z / δ) ≤ z ∧ z ≤ b * (Z / δ) ↔ a * Z ≤ δ * z ∧ δ * z ≤ b * Z
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hδ, le_div_iff₀ hδ, mul_comm z δ]
  refine ⟨he, fun z => ?_, ?_⟩
  · simp [ShortInterval.divide, hδ.ne']
  · intro h
    rcases h with ⟨v, hv, hV⟩ | ⟨θ, hθ, hV⟩
    · exact Or.inl ⟨v / δ, div_nonneg hv hδ.le, fun z hz => by rw [hV _ ((he z).1 hz)]⟩
    · exact Or.inr ⟨θ, hθ, fun z hz => by rw [hV _ ((he z).1 hz)]; field_simp⟩

theorem rescaledLocationScale : rescaledLocationScaleStatement := by
  intro I l t h P X Z s ν B C hB hC hs hv
  obtain ⟨_, _, hdata⟩ := hs.2
  filter_upwards [hv, hdata, hs.1.2.1, (log_X_tendsto hs).eventually_ge_atTop 1]
    with i hv hx hp hL δ hδ hδP
  let L := Real.log (X i)
  have hLp : 0 < L := Real.log_pos hx.1
  have hX : 0 < X i := zero_lt_one.trans hx.1
  have hZ : 0 < Z i := (mul_pos hX (Real.rpow_pos_of_pos hLp _)).trans_le hv.1
  have hδ' : 0 < δ := zero_lt_one.trans_le hδ
  have hPL : P i ≤ L := calc
    _ ≤ L ^ (1 / 5 : ℝ) := hx.2.1
    _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = L := Real.rpow_one L
  have hδL := hδP.trans (Real.rpow_le_rpow (zero_lt_one.trans hp.2).le hPL hC)
  constructor
  · apply (le_div_iff₀ hδ').2
    calc
      _ ≤ (X i * L ^ (-(B + C))) * L ^ C :=
        mul_le_mul_of_nonneg_left hδL (mul_nonneg hX.le (Real.rpow_nonneg hLp.le _))
      _ = X i * L ^ (-B) := by
        rw [mul_assoc, ← Real.rpow_add hLp, show -(B + C) + C = -B by ring]
      _ ≤ _ := hv.1
  · calc
      _ ≤ Z i := div_le_self hZ.le hδ
      _ ≤ X i * L ^ B := hv.2
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hX.le

end LocalUniformity.WeightMom
