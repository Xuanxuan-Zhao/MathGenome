import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPolynomialEuler
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFields
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.Order.Antidiag.Finsupp

open Polynomial PowerSeries Finset
open scoped Polynomial PowerSeries BigOperators

namespace OrdinaryV89.ApPolynomialEuler

open Specs.OrdinaryV89.ApPolynomialEuler

variable {K R : Type*} [Field K] [CommSemiring R]

private theorem mem_monicDegree [Finite K] {f : K[X]} {d : ℕ} :
    f ∈ monicDegree d ↔ f.Monic ∧ f.natDegree = d := Set.Finite.mem_toFinset _

private theorem mem_irreduciblesThrough [Finite K] {f : K[X]} {d : ℕ} :
    f ∈ irreduciblesThrough d ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ≤ d :=
  Set.Finite.mem_toFinset _

private theorem irreducible_degree_pos {P : K[X]} (h : Irreducible P) : 0 < P.natDegree := by
  have hd := degree_pos_of_irreducible h
  rwa [degree_eq_natDegree h.ne_zero, ← Nat.cast_zero (R := WithBot ℕ), Nat.cast_lt] at hd

private theorem coprime_distinct {P Q : K[X]} (hP : P.Monic ∧ Irreducible P)
    (hQ : Q.Monic ∧ Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  rcases hP.2.isCoprime_or_dvd Q with h | h
  · exact h
  · exact (hne (eq_of_monic_of_associated hP.1 hQ.1 (hP.2.associated_of_dvd hQ.2 h))).elim

private theorem monic_power_product (s : Finset K[X]) (e : K[X] → ℕ)
    (hs : ∀ P ∈ s, P.Monic) : (∏ P ∈ s, P ^ e P).Monic := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert P s hP ih =>
      rw [prod_insert hP]
      exact ((hs P (mem_insert_self P s)).pow _).mul
        (ih (fun Q hQ => hs Q (mem_insert_of_mem hQ)))

private theorem weight_power_product (w : K[X] → R) (hw : MultiplicativeWeight w)
    (s : Finset K[X]) (e : K[X] → ℕ) (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P) :
    w (∏ P ∈ s, P ^ e P) = ∏ P ∈ s, w (P ^ e P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hw.1
  | @insert P s hP ih =>
      have hp := hs P (mem_insert_self P s)
      have hs' : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ => hs Q (mem_insert_of_mem hQ)
      rw [prod_insert hP, prod_insert hP, hw.2 _ _ (hp.1.pow _)
        (monic_power_product s e fun Q hQ => (hs' Q hQ).1), ih hs']
      exact IsCoprime.prod_right fun Q hQ =>
        (coprime_distinct hp (hs' Q hQ) fun h => hP (h ▸ hQ)).pow

private theorem coeff_localFactor (w : K[X] → R) (P : K[X]) (d : ℕ) :
    coeff d (localFactor w P) = if P.natDegree ∣ d then w (P ^ (d / P.natDegree)) else 0 := by
  rw [localFactor, coeff_mk]

theorem localFactorExpansion : LocalFactorExpansion := by
  intro K _ R _ w P hP d N hN
  classical
  have hp := irreducible_degree_pos hP
  rw [coeff_localFactor, map_sum]
  simp only [PowerSeries.coeff_monomial]
  by_cases hd : P.natDegree ∣ d
  · have heq := Nat.div_mul_cancel hd
    rw [ite_eq_left hd, sum_eq_single (d / P.natDegree)]
    · exact (ite_eq_left heq.symm).symm
    · intro a _ ha
      apply ite_eq_right
      intro h
      exact ha (Nat.eq_of_mul_eq_mul_right hp (h.symm.trans heq.symm))
    · intro h
      exact (h (mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hN)))).elim
  · rw [ite_eq_right hd]
    symm
    apply sum_eq_zero
    intro a _
    apply ite_eq_right
    intro h
    apply hd
    rw [h]
    exact Nat.dvd_mul_left _ _

/-- Each index in the coefficient convolution specifies the degree assigned to one prime.
Dividing by that prime's degree recovers its multiplicity. -/
private noncomputable def exponentVector (l : K[X] →₀ ℕ) : K[X] →₀ ℕ := by
  classical
  exact Finsupp.onFinset l.support (fun P => l P / P.natDegree)
    (fun P hp => Finsupp.mem_support_iff.mpr (fun h => hp (by simp [h])))

private theorem exponentVector_apply (l : K[X] →₀ ℕ) (P : K[X]) :
    exponentVector l P = l P / P.natDegree := rfl

private theorem exponentVector_support (l : K[X] →₀ ℕ) :
    (exponentVector l).support ⊆ l.support := by
  intro P hp
  contrapose! hp
  simp [Finsupp.mem_support_iff, exponentVector_apply, Finsupp.notMem_support_iff.mp hp]

theorem eulerExpansion : EulerExpansion := by
  classical
  intro K _ _ R _ w hw d s hcover hs
  let t := (finsuppAntidiag s d).filter (fun l => ∀ P ∈ s, P.natDegree ∣ l P)
  have ht {l : K[X] →₀ ℕ} : l ∈ t ↔
      (∑ P ∈ s, l P) = d ∧ l.support ⊆ s ∧ ∀ P ∈ s, P.natDegree ∣ l P := by
    simp [t, and_assoc]
  let f (l : K[X] →₀ ℕ) := ∏ P ∈ s, P ^ exponentVector l P
  have hfactor {l : K[X] →₀ ℕ} (hl : l ∈ t) :
      (exponentVector l).toMultiset.prod = f l ∧
        ∀ P ∈ (exponentVector l).toMultiset, P.Monic ∧ Irreducible P := by
    have hsub := (exponentVector_support l).trans (ht.mp hl).2.1
    refine ⟨?_, fun P hp => hs P (hsub ((Finsupp.mem_toMultiset _ _).1 hp))⟩
    rw [Finsupp.prod_toMultiset, Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)]
  have hmonic (l : K[X] →₀ ℕ) : (f l).Monic :=
    monic_power_product s _ fun P hp => (hs P hp).1
  have hmem {l : K[X] →₀ ℕ} (hl : l ∈ t) : f l ∈ monicDegree d := by
    refine mem_monicDegree.mpr ⟨hmonic l, ?_⟩
    change (∏ P ∈ s, P ^ exponentVector l P).natDegree = d
    rw [natDegree_prod_of_monic s _ (fun P hp => (hs P hp).1.pow _), ← (ht.mp hl).1]
    exact sum_congr rfl fun P hp => by
      rw [natDegree_pow, exponentVector_apply, Nat.div_mul_cancel ((ht.mp hl).2.2 P hp)]
  have hinj {l m : K[X] →₀ ℕ} (hl : l ∈ t) (hm : m ∈ t) (heq : f l = f m) : l = m := by
    obtain ⟨a, _, ha⟩ := OrdinaryV89.ApFields.monicFactorization (f l) (hmonic l)
    have h := (ha _ (hfactor hl)).trans
      (ha _ ⟨(hfactor hm).1.trans heq.symm, (hfactor hm).2⟩).symm
    ext P
    by_cases hp : P ∈ s
    · have hc := congrArg (fun a : Multiset K[X] => a.count P) h
      simp only [Finsupp.count_toMultiset, exponentVector_apply] at hc
      calc
        l P = l P / P.natDegree * P.natDegree := (Nat.div_mul_cancel ((ht.mp hl).2.2 P hp)).symm
        _ = m P / P.natDegree * P.natDegree := by rw [hc]
        _ = m P := Nat.div_mul_cancel ((ht.mp hm).2.2 P hp)
    · have hl' := Finsupp.notMem_support_iff.mp (fun h => hp ((ht.mp hl).2.1 h))
      have hm' := Finsupp.notMem_support_iff.mp (fun h => hp ((ht.mp hm).2.1 h))
      exact hl'.trans hm'.symm
  have hsurj {g : K[X]} (hg : g ∈ monicDegree d) : ∃ l ∈ t, f l = g := by
    obtain ⟨hgm, hgd⟩ := mem_monicDegree.mp hg
    obtain ⟨a, ⟨ha, hprime⟩, _⟩ := OrdinaryV89.ApFields.monicFactorization g hgm
    have has : a.toFinset ⊆ s := by
      intro P hp
      have hpa := Multiset.mem_toFinset.mp hp
      have hdvd : P ∣ g := ha ▸ Multiset.dvd_prod hpa
      exact hcover (mem_irreduciblesThrough.mpr
        ⟨(hprime P hpa).1, (hprime P hpa).2, hgd ▸ natDegree_le_of_dvd hdvd hgm.ne_zero⟩)
    let l : K[X] →₀ ℕ := Finsupp.onFinset a.toFinset (fun P => a.count P * P.natDegree)
      (fun P hp => Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp
        (fun h => hp (by simp [h]))))
    have hcount (P) (hp : P ∈ s) : exponentVector l P = a.count P := by
      rw [exponentVector_apply, Finsupp.onFinset_apply,
        Nat.mul_div_cancel _ (irreducible_degree_pos (hs P hp).2)]
    have hprod : (∏ P ∈ s, P ^ a.count P) = g :=
      (Finset.prod_multiset_count_of_subset a s has).symm.trans ha
    refine ⟨l, ht.mpr ⟨?_, (Finsupp.support_onFinset_subset).trans has, ?_⟩, ?_⟩
    · rw [← hprod, natDegree_prod_of_monic s _ (fun P hp => (hs P hp).1.pow _)] at hgd
      simpa only [l, Finsupp.onFinset_apply, natDegree_pow, mul_comm] using hgd
    · intro P _
      exact dvd_mul_left _ _
    · exact (prod_congr rfl fun P hp => congrArg (P ^ ·) (hcount P hp)).trans hprod
  rw [PowerSeries.coeff_prod, degreeSeries, PowerSeries.coeff_mk]
  calc
    _ = ∑ l ∈ t, ∏ P ∈ s, coeff (l P) (localFactor w P) := by
      symm
      refine sum_subset (s₁ := t) (fun l hl => ?_) ?_
      · exact mem_finsuppAntidiag.mpr ⟨(ht.mp hl).1, (ht.mp hl).2.1⟩
      · intro l hl hnot
        have hidx := mem_finsuppAntidiag.mp hl
        have hnot' : ¬∀ P ∈ s, P.natDegree ∣ l P := fun h =>
          hnot (ht.mpr ⟨hidx.1, hidx.2, h⟩)
        push Not at hnot'
        obtain ⟨P, hp, hnd⟩ := hnot'
        exact prod_eq_zero hp (by rw [coeff_localFactor, ite_eq_right hnd])
    _ = ∑ l ∈ t, w (f l) := by
      apply sum_congr rfl
      intro l hl
      rw [show f l = ∏ P ∈ s, P ^ exponentVector l P from rfl,
        weight_power_product w hw s _ hs]
      exact prod_congr rfl fun P hp => by
        rw [coeff_localFactor, ite_eq_left ((ht.mp hl).2.2 P hp), exponentVector_apply]
    _ = _ := sum_bij (fun l _ => f l) (fun _ hl => hmem hl)
        (fun _ ha _ hb h => hinj ha hb h) (fun _ hg => by
          obtain ⟨l, hl, h⟩ := hsurj hg
          exact ⟨l, hl, h⟩) (fun _ _ => rfl)

theorem termwiseDifferentiation : TermwiseDifferentiation := by
  intro K _ _ R _ w d
  rw [PowerSeries.coeff_derivative, degreeSeries, coeff_mk]

private theorem derivative_finset_product {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → R⟦X⟧) :
    PowerSeries.derivative (∏ P ∈ s, F P) =
      ∑ P ∈ s, (∏ Q ∈ s.erase P, F Q) * PowerSeries.derivative (F P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert P s hp ih =>
      rw [prod_insert hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        ih, mul_sum, sum_insert hp, erase_insert hp, add_comm]
      congr 1
      apply sum_congr rfl
      intro Q hq
      rw [erase_insert_of_ne (show P ≠ Q from fun h => hp (h ▸ hq)),
        prod_insert (fun h => hp (mem_of_mem_erase h)), mul_assoc]

theorem eulerProductRule : EulerProductRule := by
  classical
  intro K _ _ R _ w hw d s hcover hs
  rw [← derivative_finset_product, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    eulerExpansion w hw (d + 1) s hcover hs]

theorem geometricFactor : GeometricFactor := by
  classical
  intro K _ _ R _ w hw P hP hirr
  have hp : 0 < P.natDegree := irreducible_degree_pos hirr
  have hpow (a : ℕ) : w (P ^ a) = w P ^ a := by
    induction a with
    | zero => simpa using hw.1
    | succ a ih =>
      rw [pow_succ, hw.2 _ _ (hP.pow _) hP, ih, pow_succ]
  apply PowerSeries.ext
  intro d
  rw [mul_sub, mul_one, ← mul_assoc,
    mul_comm (localFactor w P) (PowerSeries.C (w P)), mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one,
    coeff_localFactor]
  by_cases hle : P.natDegree ≤ d
  · have hd := Nat.sub_add_cancel hle
    have hdiv : (d - P.natDegree) / P.natDegree + 1 = d / P.natDegree := by
      rw [← Nat.add_div_right _ hp, hd]
    have hiff := Nat.dvd_sub_iff_left hle (dvd_refl P.natDegree)
    have hd0 : d ≠ 0 := by omega
    rw [ite_eq_left hle, ite_eq_right hd0, coeff_localFactor]
    by_cases h : P.natDegree ∣ d
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), hpow, hpow, ← hdiv, pow_succ',
        sub_self]
    · rw [ite_eq_right h, ite_eq_right (hiff.not.mpr h), mul_zero, sub_zero]
  · rw [ite_eq_right hle, mul_zero, sub_zero]
    by_cases hd : d = 0
    · simp [hd, hw.1]
    · have hnd : ¬P.natDegree ∣ d := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h)
      simp [hd, hnd]

end OrdinaryV89.ApPolynomialEuler
