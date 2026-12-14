import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sched
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Start
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Congruences
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.GCD.BigOperators

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.Sched

noncomputable section

open SchedSpec

/-- Expand independent draws before applying the zero-offset congruence estimate. -/
private theorem independentMean {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (T : ι → Finset κ) (d : ι → κ → ℕ) (c : ι → κ → ℝ)
    (hd : ∀ i x, x ∈ T i → 0 < d i x)
    (hc : ∀ i x, x ∈ T i → 0 ≤ c i x)
    (hcop : ∀ i j, i ≠ j → ∀ x ∈ T i, ∀ y ∈ T j, (d i x).Coprime (d j y))
    (J : ShortInterval) (hv : 0 ≤ J.v) (hJ : 0 < J.length) :
    |longMean J (fun n => ∏ i, ∑ x ∈ T i, if d i x ∣ n.toNat then c i x else 0) -
      (∏ i, ∑ x ∈ T i, c i x / (d i x : ℝ))| ≤
        (∏ i, ∑ x ∈ T i, c i x) / J.length := by
  classical
  let S := Fintype.piFinset T
  have hpoint (q : ι → κ) (hq : q ∈ S) (n : ℤ) (hn : n ∈ J.integers) :
      (∏ i, if d i (q i) ∣ n.toNat then c i (q i) else 0) =
        (∏ i, c i (q i) / (d i (q i) : ℝ)) *
          CongruenceSpec.divisorWeight Finset.univ (fun i => d i (q i)) (fun _ => 0) n := by
    have hn₀ : 0 ≤ n := by
      exact_mod_cast hv.trans (mem_integers J n |>.mp hn).1.le
    unfold CongruenceSpec.divisorWeight
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hdi : (d i (q i) : ℝ) ≠ 0 := by
      exact_mod_cast (hd i (q i) (Fintype.mem_piFinset.mp hq i)).ne'
    have he : (d i (q i) : ℤ) ∣ n + 0 ↔ d i (q i) ∣ n.toNat := by
      simpa only [add_zero, Int.toNat_of_nonneg hn₀] using
        (Int.natCast_dvd_natCast (m := d i (q i)) (n := n.toNat))
    by_cases h : d i (q i) ∣ n.toNat
    · simp only [ite_eq_left h, ite_eq_left (he.mpr h), div_mul_cancel₀ _ hdi]
    · simp only [ite_eq_right h, ite_eq_right (fun h' => h (he.mp h')), mul_zero]
  have hsingle (q : ι → κ) (hq : q ∈ S) :
      |longMean J (fun n => ∏ i, if d i (q i) ∣ n.toNat then c i (q i) else 0) -
        (∏ i, c i (q i) / (d i (q i) : ℝ))| ≤
          (∏ i, c i (q i)) / J.length := by
    have hh := Congruences.divisorMean Finset.univ (fun i => d i (q i)) (fun _ => 0) J
      (fun i _ => hd i (q i) (Fintype.mem_piFinset.mp hq i)) hJ
    have hco : ((Finset.univ : Finset ι) : Set ι).Pairwise (Nat.Coprime.onFun fun i => d i (q i)) :=
      fun i _ j _ hij => hcop i j hij _ (Fintype.mem_piFinset.mp hq i) _ (Fintype.mem_piFinset.mp hq j)
    have hpos (i : ι) : 0 < (d i (q i) : ℝ) := by
      exact_mod_cast hd i (q i) (Fintype.mem_piFinset.mp hq i)
    have hnz : (∏ i, (d i (q i) : ℝ)) ≠ 0 := (Finset.prod_pos (fun i _ => hpos i)).ne'
    dsimp only at hh
    rw [ite_eq_left (by intro i _ j _; exact Int.ModEq.refl 0),
      Finset.lcm_eq_prod hco, Nat.cast_prod, div_self hnz] at hh
    have hα : 0 ≤ ∏ i, c i (q i) / (d i (q i) : ℝ) :=
      Finset.prod_nonneg fun i _ => div_nonneg (hc i _ (Fintype.mem_piFinset.mp hq i)) (hpos i).le
    unfold longMean
    rw [Finset.sum_congr rfl (hpoint q hq), ← Finset.mul_sum, mul_div_assoc, ← mul_sub_one,
      abs_mul, abs_of_nonneg hα]
    convert mul_le_mul_of_nonneg_left hh hα using 1
    rw [← mul_div_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (div_mul_cancel₀ _ (hpos i).ne').symm
  simp_rw [Finset.prod_univ_sum T]
  unfold longMean
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hsingle)

/-- In one band, a repeated draw is the only way the gcd differs from one. -/
private theorem pairMain (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime)
    (hQ : Q.Nonempty) :
    (∑ z ∈ Q ×ˢ Q, ((harmonicLaw Q z.1 * harmonicLaw Q z.2) *
      ((z.1 * z.2 : ℕ) : ℝ)) / (z.1.lcm z.2 : ℝ)) =
      1 + (harmonicMass Q)⁻¹ - (∑ p ∈ Q, ((p : ℝ)⁻¹) ^ 2) / harmonicMass Q ^ 2 := by
  classical
  let M := harmonicMass Q
  have hM : 0 < M := harmonicMass_pos Q hQ hp
  have hsum : ∑ p ∈ Q, harmonicLaw Q p = 1 := (harmonicLaw_isProbabilityWeight Q hQ hp).2
  rw [Finset.sum_product]
  have he (p : ℕ) (hpm : p ∈ Q) (q : ℕ) (hqm : q ∈ Q) :
      (harmonicLaw Q p * harmonicLaw Q q * ((p * q : ℕ) : ℝ)) / (p.lcm q : ℝ) =
        harmonicLaw Q p * harmonicLaw Q q +
          if p = q then (p - 1 : ℝ) * harmonicLaw Q p ^ 2 else 0 := by
    by_cases heq : p = q
    · subst q
      have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p hpm).ne_zero
      simp only [Nat.lcm_self, eq_self, ite_true, Nat.cast_mul]
      field_simp
      ring
    · have hlcm := ((hp p hpm).coprime_iff_not_dvd.2
          (fun h => heq (((Nat.dvd_prime (hp q hqm)).1 h).resolve_left (hp p hpm).ne_one))).lcm_eq_mul
      have hn : ((p * q : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (hp p hpm).ne_zero (hp q hqm).ne_zero
      rw [hlcm, mul_div_cancel_right₀ _ hn]
      simp [heq]
  calc
    _ = ∑ p ∈ Q, (harmonicLaw Q p + (p - 1 : ℝ) * harmonicLaw Q p ^ 2) := by
      apply Finset.sum_congr rfl
      intro p hpm
      rw [Finset.sum_congr rfl (fun q hqm => he p hpm q hqm), Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, mul_one]
      simp [Finset.sum_ite_eq, hpm]
    _ = _ := by
      rw [Finset.sum_add_distrib, hsum]
      have hsplit (p : ℕ) (hpm : p ∈ Q) :
          (p - 1 : ℝ) * harmonicLaw Q p ^ 2 =
            ((1 : ℝ) / p - ((p : ℝ)⁻¹) ^ 2) / M ^ 2 := by
        have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p hpm).ne_zero
        unfold harmonicLaw
        change _ * (1 / ((p : ℝ) * M)) ^ 2 = _
        field_simp
      rw [Finset.sum_congr rfl hsplit, ← Finset.sum_div, Finset.sum_sub_distrib, sub_div]
      change 1 + (M / M ^ 2 - (∑ p ∈ Q, ((p : ℝ)⁻¹)^2) / M^2) =
        1 + M⁻¹ - (∑ p ∈ Q, ((p : ℝ)⁻¹)^2) / M^2
      field_simp
      ring

theorem moments : momentsStatement := by
  classical
  intro P s U hdis hP J hv hJ
  dsimp only
  let Q : s → Finset ℕ := fun i => P i
  let ν : s → ℕ → ℝ := fun i => harmonicLaw (Q i)
  have hp (i : s) : (Q i).Nonempty ∧ ∀ p ∈ Q i, p.Prime ∧ (p : ℝ) ≤ U i := hP i i.2
  have hν (i : s) : IsProbabilityWeight (Q i) (ν i) :=
    harmonicLaw_isProbabilityWeight _ (hp i).1 (fun p h => ((hp i).2 p h).1)
  have hcop (i j : s) (hij : i ≠ j) (p : ℕ) (hpm : p ∈ Q i) (q : ℕ) (hqm : q ∈ Q j) :
      p.Coprime q := by
    have hne : p ≠ q := Finset.disjoint_left.mp (hdis i.2 j.2 (Subtype.val_injective.ne hij)) hpm ∘
      (fun e => e ▸ hqm)
    exact ((hp i).2 p hpm).1.coprime_iff_not_dvd.2
      (fun h => hne (((Nat.dvd_prime ((hp j).2 q hqm).1).1 h).resolve_left ((hp i).2 p hpm).1.ne_one))
  have hweight (i : s) (n : ℕ) :
      bandWeight (Q i) n = ∑ p ∈ Q i, if p ∣ n then ν i p * p else 0 := by
    rw [bandWeight_eq_primeDrawWeight _ _ (hp i).1 (fun p h => ((hp i).2 p h).1),
      primeDrawWeight_one]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp [ν]
  have hcoeff (i : s) : (∑ p ∈ Q i, ν i p * p) ≤ U i := by
    calc
      _ ≤ ∑ p ∈ Q i, ν i p * U i := Finset.sum_le_sum
        fun p h => mul_le_mul_of_nonneg_left ((hp i).2 p h).2 ((hν i).1 p h)
      _ = _ := by rw [← Finset.sum_mul, (hν i).2, one_mul]
  have hc₁ (i : s) (p : ℕ) (hpm : p ∈ Q i) : 0 ≤ ν i p * (p : ℝ) :=
    mul_nonneg ((hν i).1 p hpm) (Nat.cast_nonneg _)
  have hsum₁ (i : s) :
      ∑ p ∈ Q i, ν i p * (p : ℝ) / (p : ℝ) = 1 := by
    rw [← (hν i).2]
    apply Finset.sum_congr rfl
    intro p hpm
    exact mul_div_cancel_right₀ _ (by exact_mod_cast ((hp i).2 p hpm).1.ne_zero)
  have hprod (n : ℤ) : productWeight P s n.toNat = ∏ i : s, bandWeight (Q i) n.toNat := by
    exact (Finset.prod_coe_sort s _).symm
  constructor
  · have he := independentMean Q (fun _ p => p) (fun i p => ν i p * p)
      (fun i p h => ((hp i).2 p h).1.pos) hc₁ hcop J hv hJ
    simp_rw [hsum₁, Finset.prod_const_one, ← hweight, ← hprod] at he
    refine he.trans (div_le_div_of_nonneg_right ?_ hJ.le)
    rw [← Finset.prod_coe_sort s U]
    exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (hc₁ i)) (fun i _ => hcoeff i)
  · let T := fun i => Q i ×ˢ Q i
    let c (i : s) (z : ℕ × ℕ) := ν i z.1 * ν i z.2 * ((z.1 * z.2 : ℕ) : ℝ)
    let d (_ : s) (z : ℕ × ℕ) := z.1.lcm z.2
    have hd (i : s) (z : ℕ × ℕ) (hz : z ∈ T i) : 0 < d i z := by
      rcases Finset.mem_product.mp hz with ⟨h₁, h₂⟩
      exact Nat.lcm_pos ((hp i).2 _ h₁).1.pos ((hp i).2 _ h₂).1.pos
    have hc (i : s) (z : ℕ × ℕ) (hz : z ∈ T i) : 0 ≤ c i z := by
      rcases Finset.mem_product.mp hz with ⟨h₁, h₂⟩
      exact mul_nonneg (mul_nonneg ((hν i).1 _ h₁) ((hν i).1 _ h₂)) (Nat.cast_nonneg _)
    have hdc (i j : s) (hij : i ≠ j) (x : ℕ × ℕ) (hx : x ∈ T i) (y : ℕ × ℕ) (hy : y ∈ T j) :
        (d i x).Coprime (d j y) := by
      rcases Finset.mem_product.mp hx with ⟨hx₁, hx₂⟩
      rcases Finset.mem_product.mp hy with ⟨hy₁, hy₂⟩
      exact (((hcop i j hij _ hx₁ _ hy₁).mul_right (hcop i j hij _ hx₁ _ hy₂)).mul_left
        ((hcop i j hij _ hx₂ _ hy₁).mul_right (hcop i j hij _ hx₂ _ hy₂))).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) |>.coprime_dvd_right
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hw₂ (i : s) (n : ℕ) :
        (bandWeight (Q i) n) ^ 2 = ∑ z ∈ T i, if d i z ∣ n then c i z else 0 := by
      rw [hweight, pow_two, Finset.sum_mul_sum, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      have hiff : d i (p,q) ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩,
          fun h => Nat.lcm_dvd h.1 h.2⟩
      by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n <;> simp [hiff,h₁,h₂,c]
      ring
    have hD₂ (i : s) : ∑ z ∈ T i, c i z = (∑ p ∈ Q i, ν i p * p) ^ 2 := by
      rw [Finset.sum_product, pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      simp [c]
      ring
    have hmain : (∏ i : s, ∑ z ∈ T i, c i z / (d i z : ℝ)) = secondMain P s := by
      unfold secondMain
      rw [← Finset.prod_coe_sort s (fun i => 1 + (harmonicMass (P i))⁻¹ -
        (∑ p ∈ P i, ((p : ℝ)⁻¹)^2) / harmonicMass (P i)^2)]
      apply Finset.prod_congr rfl
      intro i _
      exact pairMain (Q i) (fun p h => ((hp i).2 p h).1) (hp i).1
    have he := independentMean T d c hd hc hdc J hv hJ
    rw [hmain] at he
    simp_rw [← hw₂, Finset.prod_pow, ← hprod, hD₂, Finset.prod_pow] at he
    refine he.trans (div_le_div_of_nonneg_right ?_ hJ.le)
    apply pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Finset.sum_nonneg (hc₁ i))
    rw [← Finset.prod_coe_sort s U]
    exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (hc₁ i)) (fun i _ => hcoeff i)

private theorem largeStep : ∀ᶠ x : ℝ in atTop, 4 * x ≤ Real.exp (Real.sqrt x) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2 (b := 1) one_pos).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  simp only [one_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.sq_sqrt hx₀, abs_of_nonneg hx₀] at hx
  linarith

private theorem scheduleGrowth {X H : ℕ → ℝ} {m : ℕ → ℕ} {t : ℕ → ℕ → ℝ}
    (h : scheduledAlong X H m t) (R : ℝ) :
    ∀ᶠ j in atTop, (∀ i ≤ m j, max 1 R ≤ t j i) ∧
      ∀ i < m j, 4 * t j i ≤ t j (i + 1) := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp largeStep
  filter_upwards [h.2.2, h.2.1.eventually (eventually_ge_atTop (max (max 1 R) S))] with j hj h0
  have lower (i : ℕ) (hi : i ≤ m j) : max (max 1 R) S ≤ t j i := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hh := ih (by omega)
      have ht : 1 ≤ t j i := (le_max_left _ _).trans ((le_max_left _ _).trans hh)
      rw [(hj.2.2.2.1 i (by omega)).2]
      exact hh.trans ((by linarith : t j i ≤ 4 * t j i).trans (hS _ ((le_max_right _ _).trans hh)))
  exact ⟨fun i hi => (le_max_left _ _).trans (lower i hi), fun i hi => by
    rw [(hj.2.2.2.1 i hi).2]
    exact hS _ ((le_max_right _ _).trans (lower i hi.le))⟩

private theorem monoStages {m : ℕ} {t : ℕ → ℝ} (hl : ∀ i ≤ m, 1 ≤ t i)
    (hg : ∀ i < m, 4 * t i ≤ t (i + 1)) :
    ∀ ⦃i j⦄, i ≤ j → j ≤ m → t i ≤ t j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans ((by linarith [hl j (by omega)] : t j ≤ 4 * t j).trans (hg j (by omega)))

private theorem sqrt_le_self {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h := Real.sq_sqrt (by linarith : 0 ≤ x)
  have h₁ := Real.sqrt_nonneg x
  nlinarith

/-- Bound the whole sum without a fixed upper bound on the number of stages. -/
private theorem earlierLog {m : ℕ} {t : ℕ → ℝ} (hl : ∀ i ≤ m, 4 ≤ t i)
    (hg : ∀ i < m, 4 * t i ≤ t (i + 1)) :
    (∑ i ∈ Finset.Ico 2 (m + 1), Real.exp (t (i - 1) + Real.sqrt (t (i - 1)))) ≤
      Real.exp (t m / 2) := by
  have hsum (k : ℕ) (hk : k ≤ m) :
      (∑ i ∈ Finset.Ico 2 (k + 1), Real.exp (t (i - 1) + Real.sqrt (t (i - 1)))) ≤
        Real.exp (t k / 2) := by
    induction k with
    | zero => simp [Real.exp_nonneg]
    | succ k ih =>
      by_cases hk₁ : k = 0
      · simp [hk₁, Real.exp_nonneg]
      have hk' : k ≤ m := by omega
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]
      have hExp : Real.exp (t k / 2) + Real.exp (t k + Real.sqrt (t k)) ≤
          Real.exp (t (k + 1) / 2) := by
        have ht₁ := hl k hk'
        have ht₂ := hg k (by omega)
        have hs : Real.sqrt (t k) ≤ t k / 2 := by
          nlinarith [Real.sq_sqrt (show 0 ≤ t k by linarith), Real.sqrt_nonneg (t k)]
        have he : 2 ≤ Real.exp (t k / 2) := by linarith [Real.add_one_le_exp (t k / 2)]
        calc
          _ ≤ 2 * Real.exp (3 * t k / 2) := by
            have h₁ := Real.exp_le_exp.mpr (show t k / 2 ≤ 3 * t k / 2 by linarith)
            have h₂ := Real.exp_le_exp.mpr (show t k + Real.sqrt (t k) ≤ 3 * t k / 2 by linarith)
            linarith
          _ ≤ Real.exp (t k / 2) * Real.exp (3 * t k / 2) :=
            mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
          _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      exact (add_le_add_left (ih hk') _).trans hExp
  exact hsum m le_rfl

private theorem massDifference {c C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primesUpTo x, (p : ℝ)⁻¹) - Real.log (Real.log x) - c| ≤ C / Real.log x)
    {lo hi : ℝ} (hl : 2 ≤ lo) (hh : lo ≤ hi) :
    |harmonicMass (completePrimeBand lo hi) - (Real.log (Real.log hi) - Real.log (Real.log lo))| ≤
      2 * C / Real.log lo := by
  have he : completePrimeBand lo hi = primesUpTo hi \ primesUpTo lo := by
    ext p
    rw [mem_completePrimeBand lo hi p, Finset.mem_sdiff, mem_primesUpTo hi p, mem_primesUpTo lo p]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      exact ⟨⟨hp,hhi⟩, fun h => (not_le_of_gt hlo) h.2⟩
    · rintro ⟨⟨hp,hhi⟩, hn⟩
      exact ⟨hp, lt_of_not_ge (fun h => hn ⟨hp,h⟩), hhi⟩
  have hsub : primesUpTo lo ⊆ primesUpTo hi := by
    intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1,hp.2.trans hh⟩
  have hlo : 0 < Real.log lo := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < lo) hh
  unfold harmonicMass
  rw [he]
  simp only [one_div]
  rw [show (∑ p ∈ primesUpTo hi \ primesUpTo lo, (p : ℝ)⁻¹) =
      (∑ p ∈ primesUpTo hi, (p : ℝ)⁻¹) - (∑ p ∈ primesUpTo lo, (p : ℝ)⁻¹) from
    eq_sub_of_add_eq (Finset.sum_sdiff hsub)]
  calc
    _ ≤ C / Real.log hi + C / Real.log lo := by
      rw [show (∑ p ∈ primesUpTo hi, (p : ℝ)⁻¹) - (∑ p ∈ primesUpTo lo, (p : ℝ)⁻¹) -
          (Real.log (Real.log hi) - Real.log (Real.log lo)) =
        ((∑ p ∈ primesUpTo hi, (p : ℝ)⁻¹) - Real.log (Real.log hi) - c) -
          ((∑ p ∈ primesUpTo lo, (p : ℝ)⁻¹) - Real.log (Real.log lo) - c) by ring]
      exact (abs_sub _ _).trans (add_le_add (h hi (hl.trans hh)) (h lo hl))
    _ ≤ _ := by
      rw [mul_div_assoc, two_mul]
      exact add_le_add_left (div_le_div_of_nonneg_left hC hlo hlog) _

private theorem powerBandMass {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) {b B : ℝ}
    (hb : 0 < b) (hB : b < B) :
    Tendsto (fun j => harmonicMass (completePrimeBand (Real.log (X j) ^ b) (Real.log (X j) ^ B)))
      atTop (𝓝 (Real.log (B / b))) := by
  obtain ⟨c,C,hC,h⟩ := Ordinary.reciprocalMertens
  have hL := Real.tendsto_log_atTop.comp hX
  have hLo : Tendsto (fun j => Real.log (X j) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp hL
  apply tendsto_iff_dist_tendsto_zero.2
  have hz : Tendsto (fun j => 2 * C * (Real.log (Real.log (X j) ^ b))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hLo)).const_mul (2 * C)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hz
  filter_upwards [hLo.eventually (eventually_ge_atTop 2), hL.eventually (eventually_gt_atTop 1)]
    with j hj hLj
  have hp : 0 < Real.log (X j) := zero_lt_one.trans hLj
  have hℓ : 0 < Real.log (Real.log (X j)) := Real.log_pos hLj
  have hB₀ := hb.trans hB
  have he : Real.log (Real.log (Real.log (X j) ^ B)) -
      Real.log (Real.log (Real.log (X j) ^ b)) = Real.log (B / b) := by
    rw [Real.log_rpow hp, Real.log_rpow hp, Real.log_mul hB₀.ne' hℓ.ne',
      Real.log_mul hb.ne' hℓ.ne', Real.log_div hB₀.ne' hb.ne']
    ring
  simpa only [Real.dist_eq, he, div_eq_mul_inv, Function.comp_apply] using
    massDifference hC h hj (Real.rpow_le_rpow_of_exponent_le hLj.le hB.le)

private theorem sumInverseBounds {m : ℕ} {t : ℕ → ℝ}
    (hl : ∀ i ≤ m, 1 ≤ t i) (hg : ∀ i < m, 4 * t i ≤ t (i + 1)) :
    (∑ i ∈ Finset.Ico 2 (m + 1), (Real.sqrt (t (i - 1)))⁻¹) ≤
      2 * (Real.sqrt (t 0))⁻¹ := by
  have hstep (i : ℕ) (hi : i < m) :
      (Real.sqrt (t (i+1)))⁻¹ ≤ (Real.sqrt (t i))⁻¹ / 2 := by
    have hs₁ : 0 < Real.sqrt (t i) := Real.sqrt_pos.2 (by linarith [hl i hi.le])
    have hs₂ : 0 < Real.sqrt (t (i+1)) := Real.sqrt_pos.2 (by linarith [hl (i+1) hi])
    have hs := Real.sqrt_le_sqrt (hg i hi)
    have hfour : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), hfour] at hs
    calc
      _ ≤ (2 * Real.sqrt (t i))⁻¹ := inv_anti₀ (by positivity) hs
      _ = _ := by rw [mul_inv, div_eq_mul_inv, mul_comm]
  have hpartial (k : ℕ) (hk : k ≤ m) :
      (∑ i ∈ Finset.Ico 2 (k + 1), (Real.sqrt (t (i - 1)))⁻¹) +
        2 * (Real.sqrt (t k))⁻¹ ≤ 2 * (Real.sqrt (t 0))⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hzero : k = 0
      · simp only [hzero, Finset.Ico_self, Finset.sum_empty, zero_add]
        linarith [hstep 0 (by omega), inv_nonneg.mpr (Real.sqrt_nonneg (t 0))]
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]
      linarith [ih (by omega), hstep k (by omega)]
  linarith [hpartial m le_rfl, inv_nonneg.mpr (Real.sqrt_nonneg (t m))]


private theorem interiorEndpoints {b₁ B₁ b₂ B a X : ℝ} {m i : ℕ} {t : ℕ → ℝ}
    (hi : 2 ≤ i) (hm : i < m + 1) :
    endpoints b₁ B₁ b₂ B a X m t i = (StartSpec.stageLength (t (i - 1)),
      StartSpec.stageLength (t (i - 1) + Real.sqrt (t (i - 1)))) := by
  simp only [endpoints, ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i ≠ 1 by omega),
    ite_eq_right (show i ≠ m+1 by omega)]

private theorem lastEndpoints {b₁ B₁ b₂ B a X : ℝ} {m : ℕ} {t : ℕ → ℝ} (hm : 0 < m) :
    endpoints b₁ B₁ b₂ B a X m t (m + 1) = (Real.log X ^ a, Real.log X ^ (1/10 : ℝ)) := by
  simp only [endpoints, ite_eq_right (show m+1 ≠ 0 by omega), ite_eq_right (show m+1 ≠ 1 by omega),
    eq_self, ite_true]

private theorem stage_loglog (x : ℝ) :
    Real.log (Real.log (StartSpec.stageLength x)) = x := by simp [StartSpec.stageLength]

private theorem stage_mass {c C u : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primesUpTo x, (p : ℝ)⁻¹) - Real.log (Real.log x) - c| ≤ C / Real.log x)
    (hu : 1 ≤ u) :
    |harmonicMass (completePrimeBand (StartSpec.stageLength u)
      (StartSpec.stageLength (u + Real.sqrt u))) - Real.sqrt u| ≤ 2 * C := by
  have hmono : Monotone StartSpec.stageLength :=
    Real.exp_monotone.comp Real.exp_monotone
  have hlow : 2 ≤ StartSpec.stageLength u := by
    have h₁ := Real.add_one_le_exp u
    have h₂ := Real.add_one_le_exp (Real.exp u)
    unfold StartSpec.stageLength
    linarith
  have he := massDifference hC h hlow (hmono (by linarith [Real.sqrt_nonneg u] :
    u ≤ u + Real.sqrt u))
  rw [stage_loglog, stage_loglog, add_sub_cancel_left, StartSpec.stageLength, Real.log_exp] at he
  exact he.trans (div_le_self (by positivity) (by linarith [Real.add_one_le_exp u]))

private theorem band_disjoint_of_endpoints {l₁ u₁ l₂ u₂ : ℝ} (h : u₁ ≤ l₂) :
    Disjoint (completePrimeBand l₁ u₁) (completePrimeBand l₂ u₂) := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  exact (not_le_of_gt ((mem_completePrimeBand _ _ _).mp h₂).2.1)
    (((mem_completePrimeBand _ _ _).mp h₁).2.2.trans h)

private theorem allBandsDisjoint {b₁ B₁ b₂ B a X : ℝ} {m : ℕ} {t : ℕ → ℝ}
    (hPar : fixedExponents b₁ B₁ b₂ B a)
    (hL : 1 < Real.log X) (hs : StartSpec.IsSchedule X H m t)
    (hl : ∀ i ≤ m, 1 ≤ t i) (hg : ∀ i < m, 4 * t i ≤ t (i + 1))
    (ha : Real.exp (-(t m / 2)) ≤ a) :
    ((Finset.range (m+2) : Set ℕ).PairwiseDisjoint (band b₁ B₁ b₂ B a X m t)) := by
  rcases (show _ from hPar) with ⟨hb₁,h₁,h₂,h₃,ha₀,ha₁⟩
  let E := endpoints b₁ B₁ b₂ B a X m t
  have hd {i k : ℕ} (hle : (E i).2 ≤ (E k).1) :
      Disjoint (band b₁ B₁ b₂ B a X m t i) (band b₁ B₁ b₂ B a X m t k) :=
    band_disjoint_of_endpoints hle
  have hlast : E (m + 1) = (Real.log X ^ a, Real.log X ^ (1/10 : ℝ)) := lastEndpoints hs.1
  have hbefore (i : ℕ) (hi : 2 ≤ i) (him : i < m+1) : (E i).2 ≤ Real.log X ^ a := by
    rw [show E i = _ from interiorEndpoints hi him]
    change Real.exp (Real.exp (t (i-1) + Real.sqrt (t (i-1)))) ≤ _
    have ht := monoStages hl hg (show i - 1 ≤ m - 1 by omega) (show m - 1 ≤ m by omega)
    have hsqrt := sqrt_le_self (hl (i-1) (by omega))
    have hg' := hg (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at hg'
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hL)]
    apply Real.exp_le_exp.mpr
    have htL : Real.exp (t m) = Real.log (Real.log X) := by
      rw [hs.2.1, Real.exp_log (Real.log_pos hL)]
    calc
      _ ≤ Real.exp (t m / 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(t m / 2)) * Real.exp (t m) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by rw [htL]; rw [mul_comm (Real.log (Real.log X)) a]; exact mul_le_mul_of_nonneg_right ha (Real.log_pos hL).le
  have outer (i : ℕ) (hi : 2 ≤ i) (him : i < m+2) :
      (E i).2 ≤ Real.log X ^ (1/10 : ℝ) := by
    by_cases htop : i = m+1
    · rw [htop, hlast]
    · exact (hbefore i hi (by omega)).trans (Real.rpow_le_rpow_of_exponent_le hL.le ha₁.le)
  have hpwr {a' b' : ℝ} (h : a' ≤ b') : Real.log X ^ a' ≤ Real.log X ^ b' :=
    Real.rpow_le_rpow_of_exponent_le hL.le h
  have forward (i k : ℕ) (hik : i < k) (hk : k < m+2) :
      Disjoint (band b₁ B₁ b₂ B a X m t i) (band b₁ B₁ b₂ B a X m t k) := by
    by_cases hi : i = 0
    · subst i
      by_cases hk₁ : k = 1
      · exact hd (by subst k; simpa [E, endpoints] using hpwr h₂.le)
      · apply Disjoint.symm
        exact hd ((outer k (by omega) hk).trans (hpwr hb₁.le))
    by_cases hi₁ : i = 1
    · subst i
      apply Disjoint.symm
      exact hd ((outer k (by omega) hk).trans (hpwr (by linarith)))
    by_cases hk₁ : k = m+1
    · subst k
      apply hd
      rw [hlast]
      exact hbefore i (by omega) hik
    apply hd
    rw [show E i = _ from interiorEndpoints (by omega) (by omega),
      show E k = _ from interiorEndpoints (by omega) (by omega)]
    apply (Real.exp_monotone.comp Real.exp_monotone)
    have hn := monoStages hl hg (show i - 1 + 1 ≤ k - 1 by omega) (show k - 1 ≤ m by omega)
    have hgrow := hg (i-1) (by omega)
    linarith [sqrt_le_self (hl (i-1) (by omega)), hl (i-1) (by omega)]
  intro i hi k hk hne
  simp only [Finset.mem_coe, Finset.mem_range] at hi hk
  rcases lt_or_gt_of_ne hne with h | h
  · exact forward i k h hk
  · exact (forward k i h hi).symm

theorem bandAsymptotics : bandAsymptoticsStatement := by
  intro b₁ B₁ b₂ B a hPar X H m t h
  dsimp only
  let P := fun j => band b₁ B₁ b₂ B a (X j) (m j) (t j)
  let M := fun j i => harmonicMass (P j i)
  let U := fun j i => (endpoints b₁ B₁ b₂ B a (X j) (m j) (t j) i).2
  rcases (show _ from hPar) with ⟨hb₁,h₁,h₂,h₃,ha₀,ha₁⟩
  have hb : 0 < b₁ := by linarith
  have hL := Real.tendsto_log_atTop.comp h.1.1
  have hE : ∀ᶠ j in atTop, 1 < Real.log (X j) := hL.eventually (eventually_gt_atTop 1)
  have hmass₀ : Tendsto (fun j => M j 0) atTop (𝓝 (Real.log (B₁ / b₁))) := by
    simpa [M, P, band, endpoints] using powerBandMass h.1.1 hb h₁
  have hmass₁ : Tendsto (fun j => M j 1) atTop (𝓝 (Real.log (B / b₂))) := by
    simpa [M, P, band, endpoints] using powerBandMass h.1.1 (show 0 < b₂ by linarith) h₃
  have hmassm : Tendsto (fun j => M j (m j + 1)) atTop (𝓝 (Real.log (1 / (10*a)))) := by
    rw [show 1 / (10*a) = (1/10 : ℝ) / a by ring]
    refine (powerBandMass h.1.1 ha₀ ha₁).congr' ?_
    filter_upwards [h.2.2] with j hj
    simp [M,P,band,lastEndpoints hj.1]
  obtain ⟨c,C,hC,hmert⟩ := Ordinary.reciprocalMertens
  have herror : ∀ᶠ j in atTop, ∀ i ∈ Finset.Ico 2 (m j + 1),
      |M j i - Real.sqrt (t j (i-1))| ≤ 2 * C := by
    filter_upwards [scheduleGrowth h 1] with j hj i hi
    have hi₀ := Finset.mem_Ico.mp hi
    simpa [M,P,band,interiorEndpoints hi₀.1 hi₀.2] using
      stage_mass hC hmert (hj.1 (i-1) (by omega) |>.trans' (le_max_left _ _))
  have hhalf : ∀ᶠ j in atTop, ∀ i ∈ Finset.Ico 2 (m j + 1),
      Real.sqrt (t j (i-1)) / 2 ≤ M j i ∧ 0 < Real.sqrt (t j (i-1)) := by
    filter_upwards [herror, scheduleGrowth h ((4*C+1)^2)] with j he hg i hi
    have hi' := Finset.mem_Ico.mp hi
    have ht := (le_max_right _ _).trans (hg.1 (i-1) (by omega))
    have hh := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_sq (by positivity : 0 ≤ 4*C+1)] at hh
    exact ⟨by linarith [(abs_le.mp (he i hi)).1], by linarith⟩
  have htop : Tendsto (fun j => t j (m j)) atTop atTop :=
    ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hL))).congr'
      (by filter_upwards [h.2.2] with j hj; exact hj.2.1.symm)
  have hexp : Tendsto (fun j => Real.exp (-(t j (m j) / 2))) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => t j (m j) / 2) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2)).comp htop |>.congr
        (by intro j; simp; ring)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hM₀ := hmass₀.eventually (eventually_gt_nhds (Real.log_pos ((one_lt_div hb).2 h₁)))
  have hM₁ := hmass₁.eventually (eventually_gt_nhds
    (Real.log_pos ((one_lt_div (show 0 < b₂ by linarith)).2 h₃)))
  have hMm := hmassm.eventually (eventually_gt_nhds
    (Real.log_pos ((one_lt_div (show 0 < 10*a by positivity)).2 (by linarith))))
  refine ⟨?_, ?_, hmass₀, hmass₁, hmassm, ?_, ?_⟩
  · filter_upwards [hE,h.2.2,scheduleGrowth h 1,hexp.eventually (eventually_lt_nhds ha₀),
        hM₀,hM₁,hMm,hhalf] with j hLj hj hg hja h₀ h₁ hm hh
    refine ⟨allBandsDisjoint hPar hLj hj
      (fun i hi => (le_max_left _ _).trans (hg.1 i hi)) hg.2 hja.le, ?_⟩
    intro i hi
    apply Finset.nonempty_of_ne_empty
    intro he
    have hpos : 0 < M j i := by
      rcases eq_or_ne i 0 with rfl | hi₀
      · exact h₀
      rcases eq_or_ne i 1 with rfl | hi₁
      · exact h₁
      rcases eq_or_ne i (m j + 1) with rfl | him
      · exact hm
      have hh' := hh i (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
      linarith [hh'.1, hh'.2]
    change P j i = ∅ at he
    simp [M,he,harmonicMass] at hpos
  · have hlog : ∀ᶠ j in atTop, 0 ≤ Real.log (∏ i ∈ Finset.Ico 2 (m j+1), U j i) ∧
        Real.log (∏ i ∈ Finset.Ico 2 (m j+1), U j i) ≤ Real.exp (t j (m j)/2) := by
      filter_upwards [scheduleGrowth h 4] with j hj
      have hu i (hi : i ∈ Finset.Ico 2 (m j+1)) :
          U j i = StartSpec.stageLength (t j (i-1) + Real.sqrt (t j (i-1))) := by
        dsimp [U]
        rw [interiorEndpoints (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]
      rw [Real.log_prod (fun i hi => by rw [hu i hi]; exact (Real.exp_pos _).ne'),
        Finset.sum_congr rfl (fun i hi => by rw [hu i hi,StartSpec.stageLength,Real.log_exp])]
      exact ⟨Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _),
        earlierLog (fun i hi => (le_max_right _ _).trans (hj.1 i hi)) hj.2⟩
    constructor
    · filter_upwards [hE] with j hj
      exact ⟨Finset.prod_pos (fun i hi => by
        rw [interiorEndpoints (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]
        exact Real.exp_pos _), hj⟩
    · apply squeeze_zero' _ _ hexp
      · filter_upwards [hE,hlog] with j hj hl
        exact div_nonneg hl.1 (Real.log_pos hj).le
      · filter_upwards [hE,hlog,h.2.2] with j hj hl hs
        have he : Real.exp (t j (m j)) = Real.log (Real.log (X j)) := by
          rw [hs.2.1, Real.exp_log (Real.log_pos hj)]
        rw [← he]
        exact (div_le_div_of_nonneg_right hl.2 (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_sub]; congr 1; ring)
  · intro ε hε
    filter_upwards [herror, scheduleGrowth h ((2*C/ε+1)^2)] with j he hg i hi him
    have hh := Real.sqrt_le_sqrt ((le_max_right _ _).trans (hg.1 i him.le))
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2*C/ε+1)] at hh
    have hpos : 0 < Real.sqrt (t j i) := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) hε.le]
    have herr := he (i+1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [Nat.add_sub_cancel] at herr
    rw [show M j (i+1) / Real.sqrt (t j i) - 1 =
      (M j (i+1) - Real.sqrt (t j i)) / Real.sqrt (t j i) by field_simp,
      abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).2
    have hc := (div_le_iff₀ hε).mp (show 2*C/ε ≤ Real.sqrt (t j i) by linarith)
    exact herr.trans (by linarith)
  · have hlimit : Tendsto (fun j => 4 * (Real.sqrt (t j 0))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h.2.1)).const_mul 4
    refine squeeze_zero' ?_ ?_ hlimit
    · filter_upwards [hhalf] with j hj
      exact Finset.sum_nonneg fun i hi => inv_nonneg.mpr (by linarith [(hj i hi).1,(hj i hi).2])
    · filter_upwards [hhalf,scheduleGrowth h 1] with j hh hg
      calc
        _ ≤ ∑ i ∈ Finset.Ico 2 (m j + 1), 2 * (Real.sqrt (t j (i-1)))⁻¹ := by
          apply Finset.sum_le_sum
          intro i hi
          exact (inv_anti₀ (by linarith [(hh i hi).2] : 0 < Real.sqrt (t j (i-1))/2)
            (hh i hi).1).trans_eq (by rw [inv_div,div_eq_mul_inv])
        _ ≤ 4 * (Real.sqrt (t j 0))⁻¹ := by
          rw [← Finset.mul_sum]
          linarith [sumInverseBounds (fun i hi => (le_max_left _ _).trans (hg.1 i hi)) hg.2]


private theorem fullProduct {α : Type*} [CommMonoid α] (f : ℕ → α) {m : ℕ}
    (hm : 0 < m) :
    (∏ i ∈ Finset.range (m + 2), f i) =
      f 0 * f 1 * (∏ i ∈ Finset.Ico 2 (m + 1), f i) * f (m + 1) := by
  rw [Finset.prod_range_succ, ← Finset.prod_range_mul_prod_Ico f (show 2 ≤ m+1 by omega)]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  simp

private theorem endpoint_ge_one {b₁ B₁ b₂ B a X : ℝ} {m i : ℕ} {t : ℕ → ℝ}
    (hpar : fixedExponents b₁ B₁ b₂ B a) (hL : 1 < Real.log X)
    (hm : 0 < m) (hi : i < m+2) : 1 ≤ (endpoints b₁ B₁ b₂ B a X m t i).2 := by
  rcases hpar with ⟨h₀,h₁,h₂,h₃,ha₀,ha₁⟩
  by_cases hi₀ : i = 0
  · subst i
    simpa [endpoints] using Real.one_le_rpow hL.le (by linarith : 0 ≤ B₁)
  by_cases hi₁ : i = 1
  · subst i
    simpa [endpoints] using Real.one_le_rpow hL.le (by linarith : 0 ≤ B)
  by_cases hiₘ : i = m + 1
  · simpa [hiₘ,lastEndpoints hm] using Real.one_le_rpow hL.le (by norm_num : (0:ℝ) ≤ 1/10)
  rw [interiorEndpoints (by omega) (by omega)]
  exact Real.one_le_exp (Real.exp_nonneg _)

theorem scheduledMoments : scheduledMomentsStatement := by
  intro b₁ B₁ b₂ B a hpar
  let e := B₁ + B + 1 + 1/10
  have he : 0 < e := by
    rcases hpar with ⟨h₀,h₁,h₂,h₃,ha₀,ha₁⟩
    dsimp [e]
    linarith
  refine ⟨2*e, by positivity, ?_⟩
  intro X H m t h A D hA hAD k _
  have hbands := bandAsymptotics b₁ B₁ b₂ B a hpar X H m t h
  let U := fun j i => (endpoints b₁ B₁ b₂ B a (X j) (m j) (t j) i).2
  have hlog : ∀ᶠ j in atTop, Real.log (∏ i ∈ Finset.Ico 2 (m j + 1), U j i) /
      Real.log (Real.log (X j)) < 1 :=
    hbands.2.1.2.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [hbands.1,hbands.2.1.1,hlog,h.2.2,
    h.1.1.eventually (eventually_gt_atTop 0)] with j hband hpos hℓ hs hX Z hZ _ s hsub
  dsimp only
  have hZ₀ : 0 < Z := (mul_pos hX (Real.rpow_pos_of_pos (zero_lt_one.trans hpos.2) _)).trans_le hZ
  have hJ : 0 < (D-A)*Z := mul_pos (sub_pos.mpr hAD) hZ₀
  have hprev : (∏ i ∈ Finset.Ico 2 (m j + 1), U j i) ≤ Real.log (X j) := by
    exact (Real.log_le_log_iff hpos.1 (zero_lt_one.trans hpos.2)).mp
      ((div_lt_iff₀ (Real.log_pos hpos.2)).mp hℓ |>.le.trans_eq (one_mul _))
  have hU (i : ℕ) (hi : i ∈ Finset.range (m j+2)) : 1 ≤ U j i :=
    endpoint_ge_one hpar hpos.2 hs.1 (Finset.mem_range.mp hi)
  have hL₀ : 0 < Real.log (X j) := zero_lt_one.trans hpos.2
  have hprod : ∏ i ∈ s, U j i ≤ Real.log (X j) ^ e := calc
    _ ≤ ∏ i ∈ Finset.range (m j+2), U j i :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun i hi => zero_le_one.trans (hU i (hsub hi))) (fun i hi _ => hU i hi)
    _ = Real.log (X j) ^ B₁ * Real.log (X j) ^ B *
        (∏ i ∈ Finset.Ico 2 (m j + 1), U j i) * Real.log (X j) ^ (1/10 : ℝ) := by
      rw [fullProduct _ hs.1]
      have hlast : U j (m j + 1) = Real.log (X j) ^ (1/10 : ℝ) :=
        congrArg Prod.snd (lastEndpoints hs.1)
      rw [hlast]
      rfl
    _ ≤ _ := by
      calc
        _ ≤ Real.log (X j) ^ B₁ * Real.log (X j) ^ B * Real.log (X j) *
              Real.log (X j) ^ (1/10 : ℝ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add (zero_lt_one.trans hpos.2)]
          rw [show (Real.log (X j) ^ (B₁+B)) * Real.log (X j) =
              Real.log (X j) ^ (B₁+B+1) by
            rw [Real.rpow_add (zero_lt_one.trans hpos.2) (B₁+B) 1, Real.rpow_one]]
          rw [← Real.rpow_add (zero_lt_one.trans hpos.2)]

  have hprod₀ : 0 ≤ ∏ i ∈ s, U j i :=
    Finset.prod_nonneg (fun i hi => zero_le_one.trans (hU i (hsub hi)))
  have hE : (Real.log (X j) ^ e) ^ 2 = Real.log (X j) ^ (2*e) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (zero_lt_one.trans hpos.2).le, mul_comm]
  have he₁ : ∏ i ∈ s, U j i ≤ Real.log (X j) ^ (2*e) :=
    hprod.trans (Real.rpow_le_rpow_of_exponent_le hpos.2.le (by linarith))
  have he₂ : (∏ i ∈ s, U j i) ^ 2 ≤ Real.log (X j) ^ (2*e) :=
    (pow_le_pow_left₀ hprod₀ hprod _).trans_eq hE
  have hh := moments (band b₁ B₁ b₂ B a (X j) (m j) (t j)) s (U j)
    (fun i hi q hq hn => hband.1 (hsub hi) (hsub hq) hn)
    (fun i hi => ⟨hband.2 _ (Finset.mem_range.mp (hsub hi)), fun p hp =>
      let hh := (mem_completePrimeBand _ _ _).mp hp
      ⟨hh.1,hh.2.2⟩⟩) ⟨A*Z, (D-A)*Z⟩ (by positivity) hJ
  exact ⟨hh.1.trans (div_le_div_of_nonneg_right he₁ hJ.le),
    hh.2.trans (div_le_div_of_nonneg_right he₂ hJ.le)⟩


open private location_integral card_window extend_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Start

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- A sample can occur over a set of starting points of length at most `3 * θ * X`. -/
private theorem pairingDifference {X θ : ℝ} (hX : 0 < X) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (r : ArithmeticSequence) (hr : OneBounded r)
    (a : DownSpec.Representative) (hma : DownSpec.measurableRepresentative a)
    (hsa : DownSpec.supportedOn θ a (Set.Icc X (3*X)))
    (hua : ∀ y > 0, ∀ n ∈ (DownSpec.window θ y).integers, ‖a y n‖ ≤ 1)
    (W : ℤ → ℝ) :
    let J : ShortInterval := ⟨X,5*X⟩
    ‖DownSpec.pairing θ W (fun _ => zeroExtend r) a -
      DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend r) a‖ ≤
      (3 / X) * ∑ n ∈ J.integers, |W n - 1| := by
  classical
  dsimp only
  let J : ShortInterval := ⟨X,5*X⟩
  let S := Set.Icc X (3*X)
  let R (n : ℤ) := S ∩ (Set.Ici ((n : ℝ) / (1+θ)) ∩ Set.Iio (n : ℝ))
  let f (D : ℤ → ℝ) (n : ℤ) (y : ℝ) : ℂ :=
    (R n).indicator (fun y =>
      (y⁻¹ : ℝ) • (((D n : ℂ) * (zeroExtend r n * conjugate (a y n))) /
      (θ * y : ℝ))) y
  have hR (n : ℤ) : MeasurableSet (R n) := measurableSet_Icc.inter
    (measurableSet_Ici.inter measurableSet_Iio)
  have hmember {y : ℝ} (hy : y ∈ S) (n : ℤ) :
      y ∈ R n ↔ n ∈ (DownSpec.window θ y).integers := by
    rw [mem_integers]
    change y ∈ S ∧ (n : ℝ) / (1+θ) ≤ y ∧ y < (n : ℝ) ↔
      y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ*y
    rw [div_le_iff₀ (by positivity : 0 < 1+θ)]
    rw [show y * (1+θ) = y + θ*y by ring]
    tauto
  have hsub {y : ℝ} (hy : y ∈ S) : (DownSpec.window θ y).integers ⊆ J.integers := by
    intro n hn
    have hmem := (mem_integers _ _).mp hn
    change y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ*y at hmem
    have hY : 0 ≤ y := hX.le.trans hy.1
    exact (mem_integers _ _).mpr ⟨hy.1.trans_lt hmem.1, by
      change (n : ℝ) ≤ X + 5*X
      linarith [mul_le_mul_of_nonneg_right hθ₁ hY,hy.2]⟩
  have hnorm (D : ℤ → ℝ) (n : ℤ) {y : ℝ} (hy : y ∈ S) :
      ‖f D n y‖ ≤ |D n| / (θ * X^2) := by
    have hy₀ : 0 < y := hX.trans_le hy.1
    have hθy : 0 < θ*y := mul_pos hθ hy₀
    by_cases hrn : y ∈ R n
    · dsimp only [f]
      rw [indicator_of_mem hrn, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₀),
        norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hθy, conjugate, norm_star]
      have ha₀ := hua y hy₀ n ((hmember hy n).mp hrn)
      have hr₀ := extend_bound r hr n
      have hmul : ‖zeroExtend r n‖ * ‖a y n‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hr₀ (norm_nonneg _)).trans (by simpa only [one_mul] using ha₀)
      calc
        _ ≤ y⁻¹ * (|D n| / (θ*y)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hy₀.le)
          apply div_le_div_of_nonneg_right _ hθy.le
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul (abs_nonneg (D n))
        _ = |D n| / (θ * y^2) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hy.1 2) hθ.le)
    · simp only [f, indicator_of_notMem hrn, norm_zero]
      positivity
  have hfi (D : ℤ → ℝ) (n : ℤ) : IntegrableOn (f D n) S := by
    have hm : Measurable (f D n) := by
      apply Measurable.indicator _ (hR n)
      have hc : Measurable (fun y => conjugate (a y n)) :=
        Complex.continuous_conj.measurable.comp (hma n)
      fun_prop
    exact IntegrableOn.of_bound (C := |D n| / (θ * X^2)) measure_Icc_lt_top
      hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall (fun _ hy => hnorm D n hy)))
  have hsum (D : ℤ → ℝ) :
      DownSpec.pairing θ D (fun _ => zeroExtend r) a =
        ∑ n ∈ J.integers, ∫ y in S, f D n y := by
    unfold DownSpec.pairing
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := DownSpec.pairingIntegrand θ D
      (fun _ => zeroExtend r) a) measurableSet_Ioi
      (show S ⊆ Set.Ioi (0:ℝ) from fun y hy => hX.trans_le hy.1) (by
        intro y hy
        unfold DownSpec.pairingIntegrand ShortInterval.average
        rw [Finset.sum_eq_zero (fun n hn => by simp [hsa y hy.2 n hn,conjugate]), zero_div]),
      location_integral hX, ← integral_finsetSum]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      calc
        _ = ∑ n ∈ (DownSpec.window θ y).integers, f D n y := by
          rw [Finset.sum_congr rfl (fun n hn => indicator_of_mem ((hmember hy n).mpr hn) _)]
          unfold DownSpec.pairingIntegrand ShortInterval.average
          rw [← Finset.smul_sum, ← Finset.sum_div]
          rfl
        _ = _ := Finset.sum_subset (hsub hy) (fun n _ hn =>
          indicator_of_notMem (mt ((hmember hy n).mp) hn) _)

    · exact fun n _ => hfi D n
  have hsplit (n : ℤ) : (fun y => f W n y - f (fun _ => 1) n y) = f (fun n => W n - 1) n := by
    funext y
    by_cases h : y ∈ R n
    · simp only [f,indicator_of_mem h,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,sub_div,smul_sub]
    · simp [f,indicator_of_notMem h]
  have hsingle (D : ℤ → ℝ) (n : ℤ) :
      ‖∫ y in S, f D n y‖ ≤ (3/X) * |D n| := by
    let T := Set.Icc ((n : ℝ) - 3*θ*X) (n : ℝ)
    have hRT : R n ⊆ T := by
      intro y hy
      have hmem := (mem_integers _ _).mp ((hmember hy.1 n).mp hy)
      change y < (n : ℝ) ∧ (n : ℝ) ≤ y + θ*y at hmem
      have := mul_le_mul_of_nonneg_left hy.1.2 hθ.le
      exact ⟨by linarith, hmem.1.le⟩
    have hzero (y : ℝ) (hy : y ∉ R n) : f D n y = 0 := indicator_of_notMem hy _
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := f D n) measurableSet_Icc
      (show R n ⊆ S from inter_subset_left) (fun y hy => hzero y hy.2),
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := f D n) measurableSet_Icc hRT
        (fun y hy => hzero y hy.2)]
    have hvol : volume.real T = 3*θ*X := by
      change volume.real (Set.Icc ((n : ℝ)-3*θ*X) (n : ℝ)) = _
      rw [measureReal_def, Real.volume_Icc,
        show (n : ℝ) - ((n : ℝ)-3*θ*X) = 3*θ*X by ring,
        ENNReal.toReal_ofReal (by positivity)]
    calc
      _ ≤ |D n| / (θ * X^2) * volume.real T := by
        apply norm_setIntegral_le_of_norm_le_const (μ := volume) (s := T)
          (C := |D n| / (θ*X^2)) measure_Icc_lt_top
        intro y _
        by_cases hy : y ∈ R n
        · exact hnorm D n hy.1
        · simp only [f, indicator_of_notMem hy, norm_zero]
          positivity
      _ = _ := by rw [hvol]; field_simp
  rw [hsum W,hsum (fun _ => 1), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [← integral_sub (hfi W n) (hfi (fun _ => 1) n), hsplit]
  exact hsingle (fun n => W n - 1) n

private theorem secondMain_le_exp (P : ℕ → Finset ℕ) (s : Finset ℕ)
    (hP : ∀ i ∈ s, (P i).Nonempty ∧ ∀ p ∈ P i, p.Prime) :
    secondMain P s ≤ Real.exp (∑ i ∈ s, (harmonicMass (P i))⁻¹) := by
  rw [secondMain, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i hi
    rw [← pairMain (P i) (hP i hi).2 (hP i hi).1]
    apply Finset.sum_nonneg
    intro p hp
    have hm := Finset.mem_product.mp hp
    have hν := (harmonicLaw_isProbabilityWeight _ (hP i hi).1 (hP i hi).2).1
    exact div_nonneg (mul_nonneg (mul_nonneg (hν _ hm.1) (hν _ hm.2))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · intro i _
    linarith [Real.add_one_le_exp (harmonicMass (P i))⁻¹,
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _ :
        ∀ p ∈ P i, (0:ℝ) ≤ ((p : ℝ)⁻¹)^2)) (sq_nonneg (harmonicMass (P i)))]

private theorem fullSum {α : Type*} [AddCommMonoid α] (f : ℕ → α) {m : ℕ}
    (hm : 0 < m) :
    (∑ i ∈ Finset.range (m + 2), f i) =
      f 0 + f 1 + (∑ i ∈ Finset.Ico 2 (m + 1), f i) + f (m + 1) := by
  exact @fullProduct (Multiplicative α) _ f m hm

private theorem longVariance {J : ShortInterval} {err : ℝ} (_hJ : 0 < J.length)
    (W : ℤ → ℝ) {q : ℝ}
    (h₁ : |longMean J W - 1| ≤ err)
    (h₂ : |longMean J (fun n => W n ^ 2) - q| ≤ err)
    (h₀ : |longMean J (fun _ => 1) - 1| ≤ err) :
    longMean J (fun n => (W n - 1)^2) ≤ q - 1 + 4*err := by
  have he : longMean J (fun n => (W n - 1)^2) =
      longMean J (fun n => W n ^ 2) - 2*longMean J W + longMean J (fun _ => 1) := by
    unfold longMean
    simp_rw [show ∀ x : ℝ, (x-1)^2 = x^2 - 2*x + 1 by intro x; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2, (abs_le.mp h₀).2]

universe u v

theorem insertion : insertionStatement.{u,v} := by
  classical
  intro bg C C₁ ρ η hbg hC hC₁ hρ hη
  let ε := (η / 100)^2
  have hε : 0 < ε := pow_pos (by positivity) _
  have hlim : Tendsto (fun x : ℝ => Real.exp (4/x)) atTop (𝓝 1) := by
    have hh := tendsto_inv_atTop_zero.const_mul (4:ℝ)
    simpa only [Real.exp_zero, mul_zero, div_eq_mul_inv,Function.comp_def] using
      (Real.continuous_exp.tendsto (4*0)).comp hh
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hlim.eventually
    (eventually_lt_nhds (show 1 < 1+ε/2 by linarith)))
  let R := max 2 R₀
  have hR : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hsmall : Real.exp (4/R) < 1+ε/2 := hR₀ _ (le_max_right _ _)
  let G₀ := 100 * (C+10)
  let b₁ := bg + 100 * (G₀+C+10)/ρ + 2
  let B₁ := b₁ * Real.exp (R+1)
  let b₂ := B₁ + 1
  let B := max (C+101) (b₂ * Real.exp (R+1))
  let a := 1 / (10 * Real.exp (R+1))
  let A := C₁+7
  let K := 100 * (B+G₀+C+10)
  have hG : 0 < G₀ := by dsimp [G₀]; linarith
  have hb : 1/10 < b₁ := by
    have hh : 0 ≤ 100 * (G₀+C+10)/ρ := by
      exact div_nonneg (by linarith) hρ.le
    dsimp [b₁]
    linarith
  have he : 1 < Real.exp (R+1) := Real.one_lt_exp_iff.mpr (by linarith)
  have hb₁ : b₁ < B₁ := by
    have := mul_lt_mul_of_pos_left he (show 0 < b₁ by linarith)
    dsimp [B₁]
    linarith
  have hb₂ : B₁ < b₂ := by dsimp [b₂]; linarith
  have hB : b₂ < B := by
    have := mul_lt_mul_of_pos_left he (show 0 < b₂ by linarith)
    exact (show b₂ < b₂ * Real.exp (R+1) by linarith).trans_le (le_max_right _ _)
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 / 10 := by
    dsimp [a]
    exact div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
  have hpar : fixedExponents b₁ B₁ b₂ B a := ⟨hb,hb₁,hb₂,hB,ha₀,ha₁⟩
  obtain ⟨s₀,hs₀⟩ := exists_nat_gt (max 2 ((K+2)/a+1))
  have hK : a * ((s₀ : ℝ)-1) > K+2 := by
    have hs := (le_max_right 2 ((K+2)/a+1)).trans_lt hs₀
    rw [gt_iff_lt, mul_comm a, ← div_lt_iff₀ ha₀]
    linarith [hs]
  refine ⟨G₀,b₁,B₁,b₂,B,a,A,K,s₀,rfl,by dsimp [b₁]; linarith, hpar,
    (show C+100 < C+101 by linarith).trans_le (le_max_left _ _), by dsimp [A]; linarith,
    rfl, ?_,hK,?_⟩
  · have hh := (le_max_left 2 ((K+2)/a+1)).trans_lt hs₀
    exact_mod_cast hh.le
  intro N k d M basis F hF X H m t hs r
  obtain ⟨hbands,_,hM₁,hM₂,hMm,_,hMI⟩ := bandAsymptotics b₁ B₁ b₂ B a hpar X H m t hs
  let P := fun j => band b₁ B₁ b₂ B a (X j) (m j) (t j)
  let mass := fun j i => harmonicMass (P j i)
  have hrat₁ : Real.log (B₁ / b₁) = R+1 := by
    dsimp [B₁]
    rw [mul_comm, mul_div_cancel_right₀ _ (by linarith : b₁ ≠ 0), Real.log_exp]
  have hrat₂ : R+1 ≤ Real.log (B / b₂) := by
    have hpos : 0 < b₂ := by linarith
    have hh : Real.exp (R+1) ≤ B / b₂ := (le_div_iff₀ hpos).2 (by
      rw [mul_comm]
      exact le_max_right _ _)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hh
  have hratm : Real.log (1/(10*a)) = R+1 := by
    rw [show 1/(10*a) = Real.exp (R+1) by dsimp [a]; field_simp,Real.log_exp]
  have hR₁ : ∀ᶠ j in atTop, R < mass j 0 :=
    hM₁.eventually (eventually_gt_nhds (by rw [hrat₁]; linarith))
  have hR₂ : ∀ᶠ j in atTop, R < mass j 1 :=
    hM₂.eventually (eventually_gt_nhds (lt_of_lt_of_le (by linarith) hrat₂))
  have hRm : ∀ᶠ j in atTop, R < mass j (m j+1) :=
    hMm.eventually (eventually_gt_nhds (by rw [hratm]; linarith))
  have hinvR : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans hR)
  have htotal : ∀ᶠ j in atTop,
      (∑ i ∈ Finset.range (m j+2), (mass j i)⁻¹) ≤ 4/R := by
    filter_upwards [hR₁,hR₂,hRm,hMI.eventually (eventually_lt_nhds hinvR),hs.2.2]
      with j h₁ h₂ hm hI hj
    rw [fullSum _ hj.1,div_eq_mul_inv]
    linarith [inv_anti₀ (zero_lt_one.trans hR) h₁.le,
      inv_anti₀ (zero_lt_one.trans hR) h₂.le, inv_anti₀ (zero_lt_one.trans hR) hm.le]
  obtain ⟨E,hE,hMom⟩ := scheduledMoments b₁ B₁ b₂ B a hpar
  have hMol := hMom X H m t hs 1 6 (by norm_num) (by norm_num) 0 le_rfl
  let err := fun j => Real.log (X j) ^ E / (5*X j)
  have herrLim : Tendsto err atTop (𝓝 0) := by
    have ht := (isLittleO_rpow_exp_atTop E).tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp hs.1.1)
    have ht' := ht.const_mul (1/5:ℝ)
    simp only [mul_zero] at ht'
    apply ht'.congr'
    filter_upwards [hs.1.1.eventually (eventually_gt_atTop 0)] with j hj
    dsimp [err,Function.comp_def]
    rw [Real.exp_log hj]
    ring
  filter_upwards [htotal,hbands,hMol,herrLim.eventually (eventually_lt_nhds
      (show 0 < ε/8 by positivity)),hs.1.1.eventually (eventually_ge_atTop 1),
      hs.1.2.2,hs.2.2] with j hT hb hM herr hX hj hsch a₀
  dsimp only
  intro hr ha hbias
  let θ := StartSpec.stageLength (t j 0) / X j
  let s := Finset.range (m j+2)
  let W : ℤ → ℝ := fun n => productWeight (P j) s n.toNat
  let J : ShortInterval := ⟨X j,5*X j⟩
  have hX₀ : 0 < X j := by linarith
  have hJ : 0 < J.length := by dsimp [J]; positivity
  have hboundZ₁ : X j * Real.log (X j) ^ (-(0:ℝ)) ≤ X j := by simp
  have hboundZ₂ : X j ≤ X j * Real.log (X j) ^ (0:ℝ) := by simp
  have hm := hM (X j) hboundZ₁ hboundZ₂ s (subset_refl _)
  have hm₀ := hM (X j) hboundZ₁ hboundZ₂ ∅ (Finset.empty_subset _)
  have hmean : |longMean J W - 1| ≤ err j := by
    simpa [J,W,P,s,err,show (6:ℝ)-1 = 5 by norm_num] using hm.1
  have hsecond : |longMean J (fun n => W n^2) - secondMain (P j) s| ≤ err j := by
    simpa [J,W,P,s,err,show (6:ℝ)-1 = 5 by norm_num] using hm.2
  have hnorm₀ : |longMean J (fun _ => 1) - 1| ≤ err j := by
    simpa [J,productWeight,err,show (6:ℝ)-1 = 5 by norm_num] using hm₀.1
  have hmain : secondMain (P j) s ≤ 1 + ε/2 :=
    (secondMain_le_exp _ _ (fun i hi => ⟨hb.2 _ (Finset.mem_range.mp hi),
      fun p hp => ((mem_completePrimeBand _ _ _).mp hp).1⟩)).trans
      ((Real.exp_le_exp.mpr hT).trans hsmall.le)
  have hvar := longVariance hJ W hmean hsecond hnorm₀
  have hvar' : ∑ n ∈ J.integers, (W n - 1)^2 ≤ 5*X j * ε := by
    have hh : longMean J (fun n => (W n - 1)^2) ≤ ε := by linarith
    exact ((div_le_iff₀ hJ).mp hh).trans_eq (mul_comm ..)
  have hcard : (J.integers.card : ℝ) ≤ 6 * X j := by
    exact (card_window (X j) (5*X j) (by positivity)).trans (by linarith)
  have habs₀ : 0 ≤ ∑ n ∈ J.integers, |W n - 1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcs : (∑ n ∈ J.integers, |W n - 1|)^2 ≤ (6*X j) * (5*X j * ε) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq J.integers (fun n => |W n - 1|) (fun _ => 1)
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    rw [mul_comm (∑ n ∈ J.integers, (W n - 1)^2) _] at hh
    exact hh.trans (mul_le_mul hcard hvar' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have habs : (3/X j) * (∑ n ∈ J.integers, |W n-1|) ≤ η/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hX₀]
    have hsq : ((η/2)*X j)^2 ≥ (3*(∑ n ∈ J.integers, |W n-1|))^2 := by
      calc
        _ ≤ 9 * ((6*X j) * (5*X j * ε)) := by
          rw [mul_pow]
          simpa only [show (3:ℝ)^2 = 9 by norm_num] using
            mul_le_mul_of_nonneg_left hcs (by norm_num : (0:ℝ) ≤ 9)
        _ ≤ _ := by
          dsimp [ε]
          nlinarith [sq_nonneg (η*X j)]
    exact le_of_sq_le_sq hsq (show 0 ≤ η / 2 * X j by positivity)
  have hθ : 0 < θ := div_pos (Real.exp_pos _) hX₀
  have hθ₁ : θ ≤ 1 := by
    apply (div_le_one hX₀).mpr
    exact hsch.2.2.2.2.1.trans ((Real.sqrt_le_sqrt hj.2).trans (sqrt_le_self hX))
  have hS : DownSpec.supportedOn θ a₀ (Set.Icc (X j) (3*X j)) := by
    simpa [θ,QuantSpec.locationRange,DownSpec.levelScale,mul_comm] using ha.2.1
  have hunit (y : ℝ) (hy : 0 < y) (n : ℤ) (hn : n ∈ (DownSpec.window θ y).integers) :
      ‖a₀ y n‖ ≤ 1 :=
    Atoms.closedAtomHullUnitBound basis _ _ (Atoms.conjugateFixedObservable basis F hF)
      _ (ha.2.2 y hy) ⟨n,hn⟩
  have hdiff := (pairingDifference hX₀ hθ hθ₁ (r j) hr a₀ ha.1 hS hunit W).trans habs
  have htriangle := norm_add_le (DownSpec.pairing θ W (fun _ => zeroExtend (r j)) a₀)
    (-(DownSpec.pairing θ W (fun _ => zeroExtend (r j)) a₀ -
      DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) a₀))
  rw [norm_neg, show DownSpec.pairing θ W (fun _ => zeroExtend (r j)) a₀ +
    -(DownSpec.pairing θ W (fun _ => zeroExtend (r j)) a₀ -
      DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) a₀) =
      DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) a₀ by abel] at htriangle
  change η ≤ ‖DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) a₀‖ at hbias
  change η / 2 ≤ ‖DownSpec.pairing θ W (fun _ => zeroExtend (r j)) a₀‖
  linarith

end
end LocalUniformity.Sched
