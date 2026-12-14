import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Congruences
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
open scoped BigOperators

namespace LocalUniformity.Congruences
open CongruenceSpec

universe u

private theorem gcd_lcm_dvd {a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0)
    {z : ℤ} (h₁ : (a.gcd m : ℤ) ∣ z) (h₂ : (b.gcd m : ℤ) ∣ z) :
    ((a.lcm b).gcd m : ℤ) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hza : z.natAbs ≠ 0 := by simpa using hz
  have hg (n : ℕ) : m.gcd n ≠ 0 := by simp [Nat.gcd_eq_zero_iff, hm]
  have hg' (n : ℕ) : n.gcd m ≠ 0 := by rw [Nat.gcd_comm]; exact hg n
  rw [Int.natCast_dvd] at h₁ h₂ ⊢
  have h₁' := (Nat.factorization_le_iff_dvd (hg' a) hza).2 h₁
  have h₂' := (Nat.factorization_le_iff_dvd (hg' b) hza).2 h₂
  apply (Nat.factorization_le_iff_dvd (hg' (a.lcm b)) hza).1
  intro p
  rw [Nat.factorization_gcd ha hm] at h₁'
  rw [Nat.factorization_gcd hb hm] at h₂'
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero ha hb) hm, Nat.factorization_lcm ha hb]
  change min (max (a.factorization p) (b.factorization p)) (m.factorization p) ≤ _
  rw [min_max_distrib_right]
  exact max_le (h₁' p) (h₂' p)

private theorem gcd_finset_lcm_dvd {ι : Type u} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, d i ≠ 0) {m : ℕ} (hm : m ≠ 0) (z : ℤ)
    (h : ∀ i ∈ s, ((d i).gcd m : ℤ) ∣ z) :
    ((s.lcm d).gcd m : ℤ) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd' : ∀ j ∈ s, d j ≠ 0 := fun j hj => hd j (Finset.mem_insert_of_mem hj)
    rw [Finset.lcm_insert]
    exact gcd_lcm_dvd (hd i (Finset.mem_insert_self i s))
      (Finset.lcm_ne_zero_iff.2 hd') hm
      (h i (Finset.mem_insert_self i s))
      (ih hd' fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem pair_congruences {a b : ℤ} {m n : ℕ}
    (h : Int.ModEq (m.gcd n : ℤ) a b) :
    ∃ x : ℤ, Int.ModEq (m : ℤ) a x ∧ Int.ModEq (n : ℤ) b x := by
  obtain ⟨t, ht⟩ := h.dvd
  refine ⟨a + (m : ℤ) * (Nat.gcdA m n * t), ?_, ?_⟩
  · exact Int.modEq_iff_add_fac.2 ⟨_, rfl⟩
  · refine Int.modEq_iff_add_fac.2 ⟨-(Nat.gcdB m n * t), ?_⟩
    rw [Nat.gcd_eq_gcd_ab, add_mul, mul_assoc, mul_assoc] at ht
    linear_combination -ht

private theorem shifted_dvd_iff {d : ℕ} {n b : ℤ} :
    (d : ℤ) ∣ n + b ↔ Int.ModEq (d : ℤ) (-b) n := by
  rw [Int.modEq_iff_dvd, sub_neg_eq_add]

theorem solvability_conditional : solvabilityStatement.{u} := by
  intro ι s d b hd
  constructor
  · rintro ⟨n, hn⟩ i hi j hj
    have h₁ := (shifted_dvd_iff.1 (hn i hi)).of_dvd
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (d i) (d j)))
    have h₂ := (shifted_dvd_iff.1 (hn j hj)).of_dvd
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (d i) (d j)))
    exact Int.neg_modEq_neg.1 (h₁.trans h₂.symm)
  · classical
    intro h
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s hi ih =>
      have hd' : ∀ j ∈ s, 0 < d j := fun j hj => hd j (Finset.mem_insert_of_mem hj)
      obtain ⟨r, hr⟩ := ih hd' fun j hj k hk =>
        h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
      have hri : Int.ModEq ((s.lcm d).gcd (d i) : ℤ) r (-b i) := by
        apply Int.modEq_of_dvd
        apply gcd_finset_lcm_dvd s d (fun j hj => (hd' j hj).ne')
          (hd i (Finset.mem_insert_self i s)).ne'
        intro j hj
        have h₁ := (shifted_dvd_iff.1 (hr j hj)).of_dvd
          (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (d j) (d i)))
        have h₂ := (h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i s)).neg
        exact (h₁.symm.trans h₂).dvd
      obtain ⟨n, hn, hni⟩ := pair_congruences hri
      refine ⟨n, fun j hj => shifted_dvd_iff.2 ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hni
      · exact (shifted_dvd_iff.1 (hr j hj)).trans
          (hn.of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_lcm hj)))

theorem solutionClass_conditional : solutionClassStatement.{u} := by
  intro ι s d b _ r hr n
  constructor
  · intro hn
    apply Int.modEq_of_dvd
    rw [Int.natCast_dvd, Finset.lcm_dvd_iff]
    intro i hi
    exact Int.natCast_dvd.1
      (((shifted_dvd_iff.1 (hn i hi)).symm.trans (shifted_dvd_iff.1 (hr i hi))).dvd)
  · intro h i hi
    exact shifted_dvd_iff.2 ((shifted_dvd_iff.1 (hr i hi)).trans
      (h.symm.of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_lcm hi))))

theorem chineseRemainder_conditional : chineseRemainderStatement.{u} := by
  intro ι _ d _ h
  let e := ZMod.prodEquivPi d h
  let eu := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  refine ⟨e, eu, ?_, fun _ _ => rfl⟩
  intro n i
  simp [e]

private theorem shifted_interval_count (memIntegers : BaseSpec.memIntegersStatement)
    (J : ShortInterval) (m r : ℤ) (hm : 0 < m) (hJ : 0 ≤ J.length) :
    (((J.integers.filter fun n => Int.ModEq m n r).card : ℕ) : ℤ) =
      ⌊(J.v + J.length - (r : ℝ)) / (m : ℝ)⌋ - ⌊(J.v - (r : ℝ)) / (m : ℝ)⌋ := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have affine_mem (q : ℤ) :
      r + m * q ∈ J.integers ↔
        q ∈ Finset.Ioc ⌊(J.v - (r : ℝ)) / (m : ℝ)⌋
          ⌊(J.v + J.length - (r : ℝ)) / (m : ℝ)⌋ := by
    rw [memIntegers, ShortInterval.points, Set.mem_Ioc, Finset.mem_Ioc, Int.floor_lt,
      Int.le_floor, div_lt_iff₀ hmR, le_div_iff₀ hmR, Int.cast_add, Int.cast_mul]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;>
      linarith only [h₁, h₂]
  rw [← Int.card_Ioc_of_le _ _ (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hmR.le))]
  apply congrArg (fun k : ℕ => (k : ℤ))
  symm
  refine Finset.card_bij (fun q _ => r + m * q) ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_filter.2 ⟨(affine_mem q).2 hq,
      (Int.modEq_iff_add_fac.2 ⟨q, rfl⟩).symm⟩
  · intro a ha b hb hab
    exact mul_left_cancel₀ hm.ne' (add_left_cancel hab)
  · intro n hn
    obtain ⟨hnJ, hnM⟩ := Finset.mem_filter.1 hn
    obtain ⟨q, rfl⟩ := Int.modEq_iff_add_fac.1 hnM.symm
    exact ⟨q, (affine_mem q).1 hnJ, rfl⟩

private theorem weight_eq {ι : Type u} (s : Finset ι) (d : ι → ℕ) (b : ι → ℤ) (n : ℤ) :
    divisorWeight s d b n =
      if ∀ i ∈ s, (d i : ℤ) ∣ n + b i then ∏ i ∈ s, (d i : ℝ) else 0 := by
  classical
  unfold divisorWeight
  split_ifs with h
  · exact Finset.prod_congr rfl fun i hi => ite_eq_left (h i hi)
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hni)

theorem divisorMean_conditional (memIntegers : BaseSpec.memIntegersStatement) :
    divisorMeanStatement.{u} := by
  classical
  intro ι s d b J hd hJ
  dsimp only
  let D : ℝ := ∏ i ∈ s, (d i : ℝ)
  have hD : 0 ≤ D := Finset.prod_nonneg fun i _ => Nat.cast_nonneg (α := ℝ) (d i)
  let L : ℕ := s.lcm d
  have hL : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun i hi => (hd i hi).ne')
  have hLZ : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  change |(∑ n ∈ J.integers, divisorWeight s d b n) / J.length -
      (if Compatible s d b then D / (L : ℝ) else 0)| ≤ D / J.length
  simp_rw [weight_eq]
  by_cases h : Compatible s d b
  · rw [ite_eq_left h]
    obtain ⟨r, hr⟩ := (solvability_conditional s d b hd).2 h
    simp_rw [solutionClass_conditional s d b hd r hr]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    let a : ℝ := (J.v - (r : ℝ)) / (L : ℝ)
    let c : ℝ := (J.v + J.length - (r : ℝ)) / (L : ℝ)
    have hc : c - a = J.length / (L : ℝ) := by
      dsimp [a, c]
      rw [← sub_div]
      congr 1
      ring
    have hcount := shifted_interval_count memIntegers J (L : ℤ) r hLZ hJ.le
    have hcountR := congrArg (fun n : ℤ => (n : ℝ)) hcount
    push_cast at hcountR
    change (((J.integers.filter fun n => Int.ModEq (L : ℤ) n r).card : ℕ) : ℝ) =
      (⌊c⌋ : ℝ) - (⌊a⌋ : ℝ) at hcountR
    rw [hcountR]
    have herr : |((⌊c⌋ : ℝ) - (⌊a⌋ : ℝ)) - (c - a)| ≤ 1 := by
      apply abs_le.2
      constructor <;> linarith only [Int.floor_le a, Int.floor_le c,
        Int.lt_floor_add_one a, Int.lt_floor_add_one c]
    have heq : ((⌊c⌋ : ℝ) - (⌊a⌋ : ℝ)) * D / J.length - D / (L : ℝ) =
        (((⌊c⌋ : ℝ) - (⌊a⌋ : ℝ)) - (c - a)) * (D / J.length) := by
      rw [hc]
      field_simp
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg hD hJ.le)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right herr (div_nonneg hD hJ.le)
  · rw [ite_eq_right h]
    have hn (n : ℤ) : ¬ ∀ i ∈ s, (d i : ℤ) ∣ n + b i :=
      fun hn => h ((solvability_conditional s d b hd).1 ⟨n, hn⟩)
    simp_rw [ite_eq_right (hn _)]
    simpa using div_nonneg hD hJ.le

private theorem complete_period_count (memIntegers : BaseSpec.memIntegersStatement)
    (v : ℝ) (k M : ℕ) (hM : 0 < M) (r : ℤ) :
    let J : ShortInterval := ⟨v, ((k * M : ℕ) : ℝ)⟩
    (J.integers.filter fun n => Int.ModEq (M : ℤ) n r).card = k := by
  intro J
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hJ : 0 ≤ J.length := Nat.cast_nonneg _
  have hc := shifted_interval_count memIntegers J (M : ℤ) r hMZ hJ
  have hend : (J.v + J.length - (r : ℝ)) / ((M : ℤ) : ℝ) =
      (J.v - (r : ℝ)) / ((M : ℤ) : ℝ) + ((k : ℤ) : ℝ) := by
    dsimp [J]
    push_cast
    field_simp
    ring
  rw [hend, Int.floor_add_intCast, add_sub_cancel_left] at hc
  exact_mod_cast hc

theorem residueLaw_conditional (memIntegers : BaseSpec.memIntegersStatement) :
    residueLawStatement.{u} := by
  classical
  intro ι _ d hd hcop v k A J
  let M : ℕ := ∏ i, d i
  have hM : 0 < M := Finset.prod_pos fun i _ => hd i
  obtain ⟨e, _, he, _⟩ := chineseRemainder_conditional d hd hcop
  let f : ℤ → (∀ i, ZMod (d i)) := fun n => e (n : ZMod M)
  have hf (n : ℤ) : f n ∈ Fintype.piFinset A ↔ ∀ i, (n : ZMod (d i)) ∈ A i := by
    rw [Fintype.mem_piFinset]
    simp only [f, he]
  have hfib (x : ∀ i, ZMod (d i)) :
      (J.integers.filter fun n => f n = x).card = k := by
    obtain ⟨r, hr⟩ := ZMod.intCast_surjective (e.symm x)
    have hfr : f r = x := by
      change e (r : ZMod (∏ i, d i)) = x
      rw [hr, e.apply_symm_apply]
    have hEq : (J.integers.filter fun n => f n = x) =
        (J.integers.filter fun n => Int.ModEq (M : ℤ) n r) := by
      apply Finset.filter_congr
      intro n _
      rw [← hfr]
      exact e.injective.eq_iff.trans (ZMod.intCast_eq_intCast_iff n r M)
    rw [hEq]
    exact complete_period_count memIntegers v k M hM r
  have hEq : (J.integers.filter fun n => ∀ i, (n : ZMod (d i)) ∈ A i) =
      (J.integers.filter fun n => f n ∈ Fintype.piFinset A) := by
    apply Finset.filter_congr
    intro n _
    exact (hf n).symm
  rw [hEq, ← Finset.sum_card_fiberwise_eq_card_filter _ _ f]
  simp [hfib, Nat.mul_comm]

theorem unitResidueLaw_conditional (memIntegers : BaseSpec.memIntegersStatement) :
    unitResidueLawStatement.{u} := by
  classical
  intro ι _ d hd hcop v k A J
  let B (i : ι) : Finset (ZMod (d i)) :=
    (A i).map ⟨Units.val, Units.val_injective⟩
  have hEq : (J.integers.filter fun n => ∀ i, ∃ x ∈ A i, (x : ZMod (d i)) = n) =
      (J.integers.filter fun n => ∀ i, (n : ZMod (d i)) ∈ B i) := by
    apply Finset.filter_congr
    intro n _
    simp only [B, Finset.mem_map, Function.Embedding.coeFn_mk]
  rw [hEq, residueLaw_conditional memIntegers d hd hcop v k B]
  simp [B]

end LocalUniformity.Congruences

universe v8_closure_a69b9bb2bf6ee48f_u0
theorem _root_.«LocalUniformity».«Congruences».«chineseRemainder» : _root_.«LocalUniformity».«CongruenceSpec».«chineseRemainderStatement».{v8_closure_a69b9bb2bf6ee48f_u0} :=
  @_root_.«LocalUniformity».«Congruences».«chineseRemainder_conditional».{v8_closure_a69b9bb2bf6ee48f_u0}
theorem _root_.«LocalUniformity».«Congruences».«divisorMean» : _root_.«LocalUniformity».«CongruenceSpec».«divisorMeanStatement».{v8_closure_a69b9bb2bf6ee48f_u0} :=
  @_root_.«LocalUniformity».«Congruences».«divisorMean_conditional».{v8_closure_a69b9bb2bf6ee48f_u0} (@_root_.«LocalUniformity».«mem_integers»)
theorem _root_.«LocalUniformity».«Congruences».«residueLaw» : _root_.«LocalUniformity».«CongruenceSpec».«residueLawStatement».{v8_closure_a69b9bb2bf6ee48f_u0} :=
  @_root_.«LocalUniformity».«Congruences».«residueLaw_conditional».{v8_closure_a69b9bb2bf6ee48f_u0} (@_root_.«LocalUniformity».«mem_integers»)
theorem _root_.«LocalUniformity».«Congruences».«solutionClass» : _root_.«LocalUniformity».«CongruenceSpec».«solutionClassStatement».{v8_closure_a69b9bb2bf6ee48f_u0} :=
  @_root_.«LocalUniformity».«Congruences».«solutionClass_conditional».{v8_closure_a69b9bb2bf6ee48f_u0}
theorem _root_.«LocalUniformity».«Congruences».«solvability» : _root_.«LocalUniformity».«CongruenceSpec».«solvabilityStatement».{v8_closure_a69b9bb2bf6ee48f_u0} :=
  @_root_.«LocalUniformity».«Congruences».«solvability_conditional».{v8_closure_a69b9bb2bf6ee48f_u0}
theorem _root_.«LocalUniformity».«Congruences».«unitResidueLaw» : _root_.«LocalUniformity».«CongruenceSpec».«unitResidueLawStatement».{v8_closure_a69b9bb2bf6ee48f_u0} :=
  @_root_.«LocalUniformity».«Congruences».«unitResidueLaw_conditional».{v8_closure_a69b9bb2bf6ee48f_u0} (@_root_.«LocalUniformity».«mem_integers»)
