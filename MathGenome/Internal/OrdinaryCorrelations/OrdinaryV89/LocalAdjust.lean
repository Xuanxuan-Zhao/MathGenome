import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalAdjust
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace OrdinaryV89.LocalAdjust

open Finset

private theorem factorization_eq_zero_of_notMem {p n : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp h

private theorem local_mul {m n p : ℕ} (h : m.Coprime n) (v : ℕ → ℂ) (hv : v 0 = 1) :
    v ((m * n).factorization p) = v (m.factorization p) * v (n.factorization p) := by
  rw [Nat.factorization_mul_apply_of_coprime h]
  by_cases hp : p ∈ m.primeFactors
  · have hpn : p ∉ n.primeFactors := (Finset.disjoint_left.mp h.disjoint_primeFactors) hp
    simp [factorization_eq_zero_of_notMem hpn, hv]
  · simp [factorization_eq_zero_of_notMem hp, hv]

private theorem norm_prod_le_one {α : Type*} (s : Finset α) (v : α → ℂ)
    (hv : ∀ a ∈ s, ‖v a‖ ≤ 1) : ‖∏ a ∈ s, v a‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun a _ => norm_nonneg (v a)) hv

private def outsideProduct (f : ArithmeticSequence) (s : Finset ℕ) (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors \ s, f (p ^ n.factorization p)

private theorem outsideProduct_properties (f : ArithmeticSequence) (s : Finset ℕ)
    (hf : OneBounded f) :
    OneBounded (outsideProduct f s) ∧ Multiplicative (outsideProduct f s) := by
  refine ⟨?_, ⟨by simp [outsideProduct], ?_⟩⟩
  · intro n _
    apply norm_prod_le_one
    intro p hp
    exact hf _ (pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _)
  · intro m n hm hn hmn
    rw [outsideProduct, Nat.primeFactors_mul hm.ne' hn.ne', union_sdiff_distrib,
      prod_union (hmn.disjoint_primeFactors.mono sdiff_subset sdiff_subset)]
    unfold outsideProduct
    congr 1
    · apply prod_congr rfl
      intro p hp
      have hpn : p ∉ n.primeFactors :=
        (Finset.disjoint_left.mp hmn.disjoint_primeFactors) (mem_sdiff.mp hp).1
      simp [Nat.factorization_mul_apply_of_coprime hmn, factorization_eq_zero_of_notMem hpn]
    · apply prod_congr rfl
      intro p hp
      have hpm : p ∉ m.primeFactors :=
        (Finset.disjoint_left.mp hmn.disjoint_primeFactors.symm) (mem_sdiff.mp hp).1
      simp [Nat.factorization_mul_apply_of_coprime hmn, factorization_eq_zero_of_notMem hpm]

private def localProduct (s : Finset ℕ) (v : ℕ → ℕ → ℂ) (m : ℕ) : ℂ :=
  ∏ p ∈ s, v p (m.factorization p)

private theorem localProduct_properties (s : Finset ℕ) (v : ℕ → ℕ → ℂ)
    (hv₀ : ∀ p, v p 0 = 1) (hv : ∀ p ∈ s, ∀ j, ‖v p j‖ ≤ 1) :
    OneBounded (localProduct s v) ∧ Multiplicative (localProduct s v) := by
  refine ⟨fun m _ => norm_prod_le_one _ _ (fun p hp => hv p hp _), ⟨?_, ?_⟩⟩
  · simp [localProduct, hv₀]
  · intro m n _ _ hmn
    simp only [localProduct, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => local_mul hmn (v p) (hv₀ p)

private theorem mul_properties {f g : ArithmeticSequence}
    (hf : OneBounded f ∧ Multiplicative f) (hg : OneBounded g ∧ Multiplicative g) :
    OneBounded (fun n => f n * g n) ∧ Multiplicative (fun n => f n * g n) := by
  refine ⟨?_, ⟨by simp [hf.2.1, hg.2.1], ?_⟩⟩
  · intro n hn
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf.1 n hn) (norm_nonneg _)).trans
      (by simpa using hg.1 n hn)
  · intro m n hm hn hmn
    simp only [hf.2.2 m n hm hn hmn, hg.2.2 m n hm hn hmn]
    exact mul_mul_mul_comm _ _ _ _

/-- Normalize each local factor at exponent zero, expanding the difference
against the indicator of exponent zero. -/
private theorem expand_local_product (f : ArithmeticSequence) (s : Finset ℕ)
    (hf : OneBounded f) (u : ℕ → ℕ → ℂ)
    (hu : ∀ p ∈ s, ∀ j, ‖u p j‖ ≤ 1) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (g : Fin k → ArithmeticSequence),
      (∀ i, OneBounded (g i) ∧ Multiplicative (g i)) ∧
      ∀ m : ℕ, 0 < m → outsideProduct f s m * localProduct s u m = ∑ i, c i * g i m := by
  let v : ℕ → ℕ → ℂ := fun p j => if j = 0 then 1 else u p j
  let w : ℕ → ℕ → ℂ := fun _ j => if j = 0 then 1 else 0
  have splitFactor (p j : ℕ) : u p j = v p j + (u p 0 - 1) * w p j := by
    by_cases hj : j = 0 <;> simp [v, w, hj]
  let c (t : Finset ℕ) : ℂ := ∏ p ∈ s \ t, (u p 0 - 1)
  let g (t : Finset ℕ) (m : ℕ) : ℂ :=
    outsideProduct f s m * (localProduct t v m * localProduct (s \ t) w m)
  let e := (Fintype.equivFin (↥s.powerset)).symm
  refine ⟨_, fun i => c (e i), fun i => g (e i), ?_, ?_⟩
  · intro i
    have hi := mem_powerset.mp (e i).property
    apply mul_properties (outsideProduct_properties f s hf)
    apply mul_properties
    · apply localProduct_properties _ _ (by simp [v])
      intro p hp j
      by_cases hj : j = 0 <;> simp [v, hj, hu p (hi hp) j]
    · apply localProduct_properties _ _ (by simp [w])
      intro p hp j
      by_cases hj : j = 0 <;> simp [w, hj]
  · intro m _
    rw [e.sum_comp (fun t => c t * g t m)]
    change _ = ∑ t ∈ s.powerset.attach, c t * g t m
    rw [sum_attach _ (fun t => c t * g t m)]
    have hsplit : localProduct s u m =
        ∏ p ∈ s, (v p (m.factorization p) + (u p 0 - 1) * w p (m.factorization p)) :=
      prod_congr rfl fun p _ => splitFactor p (m.factorization p)
    rw [hsplit, prod_add, mul_sum]
    apply sum_congr rfl
    intro t ht
    simp only [c, g, localProduct, prod_mul_distrib]
    ac_rfl

private theorem evaluate_on_superset {f : ArithmeticSequence}
    (hf : Multiplicative f) {n : ℕ} (hn : 0 < n) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    f n = ∏ p ∈ s, f (p ^ n.factorization p) := by
  let F : ArithmeticSequence := fun m => if m = 0 then 0 else f m
  have hF (a b : ℕ) (hab : a.Coprime b) : F (a * b) = F a * F b := by
    by_cases ha : a = 0
    · simp [F, ha]
    by_cases hb : b = 0
    · simp [F, hb]
    simpa [F, ha, hb, mul_ne_zero ha hb] using hf.2 a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab
  have he := Nat.multiplicative_factorization F hF (by simp [F, hf.1]) hn.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at he
  rw [show F n = f n by simp [F, hn.ne']] at he
  rw [he]
  calc
    (∏ p ∈ n.primeFactors, F (p ^ n.factorization p)) =
        ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
      apply prod_congr rfl
      intro p hp
      exact ite_eq_right (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := prod_subset hs (fun p _ hp => by simp [factorization_eq_zero_of_notMem hp, hf.1])

theorem dilation : LocalAdjustSpec.dilationStatement := by
  intro f d hf hfm hd
  let u (p j : ℕ) := f (p ^ (d.factorization p + j))
  obtain ⟨k, c, g, hg, he⟩ := expand_local_product f d.primeFactors hf u
    (fun p hp j => hf _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))
  refine ⟨k, c, g, hg, fun m hm => ?_⟩
  rw [← he m hm, evaluate_on_superset hfm (Nat.mul_pos hd hm)
    (s := d.primeFactors ∪ m.primeFactors) (Nat.primeFactors_mul hd.ne' hm.ne').subset]
  rw [← prod_sdiff (subset_union_left : d.primeFactors ⊆ d.primeFactors ∪ m.primeFactors)]
  simp only [union_sdiff_left, outsideProduct, localProduct, Nat.factorization_mul hd.ne' hm.ne',
    Finsupp.add_apply, u]
  congr 1
  apply prod_congr rfl
  intro p hp
  simp [factorization_eq_zero_of_notMem (mem_sdiff.mp hp).2]

theorem supportedDivision : LocalAdjustSpec.supportedDivisionStatement := by
  intro f d hf hfm hd
  let u (p j : ℕ) := if d.factorization p ≤ j then f (p ^ (j - d.factorization p)) else 0
  obtain ⟨k, c, g, hg, he⟩ := expand_local_product f d.primeFactors hf u
    (fun p hp j => by
      unfold u
      split
      · exact hf _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      · simp)
  refine ⟨k, c, g, hg, fun m hm => ?_⟩
  rw [← he m hm]
  by_cases hdm : d ∣ m
  · rw [ite_eq_left hdm]
    have hquot : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd
    have hsubset : (m / d).primeFactors ⊆ d.primeFactors ∪ m.primeFactors := by
      have hdiv : m / d ∣ m := ⟨d, (Nat.div_mul_cancel hdm).symm⟩
      exact (Nat.primeFactors_mono hdiv hm.ne').trans subset_union_right
    have hle (p : ℕ) : d.factorization p ≤ m.factorization p :=
      (Nat.factorization_le_iff_dvd hd.ne' hm.ne').mpr hdm p
    rw [evaluate_on_superset hfm hquot hsubset,
      ← prod_sdiff (subset_union_left : d.primeFactors ⊆ d.primeFactors ∪ m.primeFactors)]
    simp only [union_sdiff_left, outsideProduct, localProduct, Nat.factorization_div hdm,
      Finsupp.tsub_apply, u, ite_eq_left (hle _)]
    congr 1
    apply prod_congr rfl
    intro p hp
    simp [factorization_eq_zero_of_notMem (mem_sdiff.mp hp).2]
  · rw [ite_eq_right hdm]
    have hnot : ¬ ∀ p, d.factorization p ≤ m.factorization p := by
      intro hle
      exact hdm ((Nat.factorization_le_iff_dvd hd.ne' hm.ne').mp hle)
    push Not at hnot
    obtain ⟨p, hp⟩ := hnot
    have hpd : p ∈ d.primeFactors := by
      by_contra h
      simp [factorization_eq_zero_of_notMem h] at hp
    have hz : u p (m.factorization p) = 0 := by simp [u, not_le_of_gt hp]
    rw [localProduct, prod_eq_zero hpd hz, mul_zero]

end OrdinaryV89.LocalAdjust
