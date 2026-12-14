import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ReflectActiveSums
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZLocalReflection
import Mathlib.Algebra.GroupWithZero.Units.Fintype

open scoped BigOperators

namespace LocalUniformity.Eisenstein.ReflectActiveSums

open Classical
open ReflectActiveSumsSpec
open ReflectLiftedCuspSpec (localMultiplier localPhase fixedUnit levelUnit residueUnit)
open ZMaskSpec (movingPrimes localFourier)
open ZLocalReflectionSpec (activeSum localFactor)
open ZLocalReflection (local_sums)

noncomputable section

universe u v

noncomputable abbrev frequencySupport : frequencySupportType.{u, v} :=
  @ReflectActiveSumsSpec.frequencySupport

noncomputable def frequencyEquiv : frequencyEquivType.{u, v} :=
  @ReflectActiveSumsSpec.frequencyEquiv

theorem sum_frequencySupport : sum_frequencySupportStatement.{u, v} := by
  intro ι _ Q _ _ f
  exact (Fintype.sum_fiberwise (ReflectActiveSumsSpec.frequencySupport (Q := Q)) f).symm

private theorem sum_frequency_product {ι : Type u} [Fintype ι] {Q : ι → Type v}
    [∀ i, Fintype (Q i)] [∀ i, Zero (Q i)] (s : Finset ι) (f : ∀ i, Q i → ℂ) :
    letI (i : ι) := Fintype.ofFinite (FrequencyAt (Q := Q) s i)
    ∑ x : FrequencyFiber (Q := Q) s, ∏ i, f i (x.val i) =
      ∏ i, ∑ x : FrequencyAt (Q := Q) s i, f i x.val := by
  let (i : ι) := Fintype.ofFinite (FrequencyAt (Q := Q) s i)
  rw [Fintype.prod_sum (fun i (x : FrequencyAt (Q := Q) s i) => f i x.val)]
  exact Fintype.sum_equiv (ReflectActiveSumsSpec.frequencyEquiv s) _ _ fun _ => rfl

private theorem sum_frequency_inactive {ι : Type u} {Q : ι → Type v}
    [∀ i, Fintype (Q i)] [∀ i, Zero (Q i)] (s : Finset ι) (i : ι) (hi : i ∉ s)
    (f : Q i → ℂ) :
    (letI := Fintype.ofFinite (FrequencyAt (Q := Q) s i)
     ∑ x : FrequencyAt (Q := Q) s i, f x.val) = f 0 := by
  let := Fintype.ofFinite (FrequencyAt (Q := Q) s i)
  let a : FrequencyAt (Q := Q) s i := ⟨0, by simp [hi]⟩
  apply Fintype.sum_eq_single a
  intro x hx
  exact (hx (Subtype.ext (not_ne_iff.mp (mt x.property.mp hi)))).elim

private theorem sum_frequency_parts {ι : Type u} [Fintype ι] {Q : ι → Type v}
    [∀ i, Fintype (Q i)] [∀ i, Zero (Q i)] (s : Finset ι) (f : ∀ i, Q i → ℂ)
    (f₀ f₁ : ι → ℂ)
    (h₀ : ∀ i ∉ s, f i 0 = f₀ i)
    (h₁ : ∀ i ∈ s, (letI := Fintype.ofFinite (FrequencyAt (Q := Q) s i)
      ∑ x : FrequencyAt (Q := Q) s i, f i x.val) = f₁ i) :
    ∑ x : FrequencyFiber (Q := Q) s, ∏ i, f i (x.val i) =
      (∏ i ∈ Finset.univ.filter (· ∉ s), f₀ i) * ∏ i ∈ s, f₁ i := by
  let J (i : ι) : ℂ :=
    letI := Fintype.ofFinite (FrequencyAt (Q := Q) s i)
    ∑ x : FrequencyAt (Q := Q) s i, f i x.val
  have hs : ∑ x : FrequencyFiber (Q := Q) s, ∏ i, f i (x.val i) =
      ∏ i, J i := sum_frequency_product s f
  have hactive : (∏ i ∈ s, J i) = ∏ i ∈ s, f₁ i :=
    Finset.prod_congr rfl h₁
  have hinactive : (∏ i ∈ Finset.univ.filter (· ∉ s), J i) =
      ∏ i ∈ Finset.univ.filter (· ∉ s), f₀ i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ s := (Finset.mem_filter.mp hi).2
    exact (sum_frequency_inactive s i hn (f i)).trans (h₀ i hn)
  rw [hs, ← Finset.prod_filter_not_mul_prod_filter Finset.univ (· ∈ s) J,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hinactive, hactive]

private theorem residue_isUnit {P : NonzeroIdeal} (hp : P.val.IsPrime)
    {x : Integer ⧸ P.val} (hx : x ≠ 0) : IsUnit x := by
  let : P.val.IsMaximal := (Residue.prime_residue P hp).1
  let := Ideal.Quotient.field P.val
  exact isUnit_iff_ne_zero.mpr hx

private theorem residueUnit_ne_zero {P : NonzeroIdeal} (hp : P.val.IsPrime)
    (a : (Integer ⧸ P.val)ˣ) : (a : Integer ⧸ P.val) ≠ 0 := by
  let : P.val.IsMaximal := (Residue.prime_residue P hp).1
  let := Ideal.Quotient.field P.val
  exact a.ne_zero

private theorem coe_residueUnit {P : NonzeroIdeal} {x : Integer ⧸ P.val} (hx : IsUnit x) :
    (residueUnit x : Integer ⧸ P.val) = x := by
  rw [residueUnit, dite_eq_left hx, IsUnit.unit_spec]

private def activeResidueEquiv {S w} (s : Finset (movingPrimes S w))
    (P : movingPrimes S w) (hP : P ∈ s) :
    FrequencyAt (Q := fun Q : movingPrimes S w => Integer ⧸ Q.val.val) s P ≃
      (Integer ⧸ P.val.val)ˣ where
  toFun x := residueUnit x.val
  invFun a := ⟨a, iff_of_true (residueUnit_ne_zero P.property.1 a) hP⟩
  left_inv x := Subtype.ext (coe_residueUnit (residue_isUnit P.property.1 (x.property.mpr hP)))
  right_inv a := Units.ext (coe_residueUnit a.isUnit)

private theorem local_sum_eq_active {S w}
    [∀ P : movingPrimes S w, Fintype (Integer ⧸ P.val.val)]
    (s : Finset (movingPrimes S w)) (P : movingPrimes S w) (hP : P ∈ s)
    (j : Fin 6) (a R : (Integer ⧸ P.val.val)ˣ) (h : Integer) :
    letI := Fintype.ofFinite
      (FrequencyAt (Q := fun Q : movingPrimes S w => Integer ⧸ Q.val.val) s P)
    (∑ x : FrequencyAt (Q := fun Q : movingPrimes S w => Integer ⧸ Q.val.val) s P,
      localFourier P.val j x.val * localMultiplier P.val a R (residueUnit x.val) h) =
      activeSum P.val j a R (Ideal.Quotient.mk P.val.val h) := by
  let := Fintype.ofFinite
    (FrequencyAt (Q := fun Q : movingPrimes S w => Integer ⧸ Q.val.val) s P)
  let := Fintype.ofFinite (Integer ⧸ P.val.val)ˣ
  change (∑ x : FrequencyAt (Q := fun Q : movingPrimes S w => Integer ⧸ Q.val.val) s P,
      localFourier P.val j x.val * localMultiplier P.val a R (residueUnit x.val) h) = _
  simp only [activeSum, finsum_eq_sum_of_fintype]
  apply Fintype.sum_equiv (activeResidueEquiv s P hP)
  intro x
  dsimp [activeResidueEquiv, localMultiplier, localPhase]
  rw [coe_residueUnit (residue_isUnit P.property.1 (x.property.mpr hP))]
  exact (mul_assoc _ _ _).symm

theorem sum_local_multipliers : sum_local_multipliersStatement := by
  intro S w _ _ s j cF h
  let f (P : movingPrimes S w) (x : Integer ⧸ P.val.val) :=
    localFourier P.val (j P.val) x * if P ∈ s then
      localMultiplier P.val (fixedUnit cF (activeIdeals s) P.val)
        (levelUnit P.val) (residueUnit x) h else 1
  unfold fiberSum
  calc
    _ = ∑ x : FrequencyFiber (Q := fun P : movingPrimes S w => Integer ⧸ P.val.val) s,
        ∏ P, f P (x.val P) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [f]
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    _ = _ := by
      unfold activeIdeals
      erw [Finset.prod_map]
      apply sum_frequency_parts s f
      · intro P hP
        simp [f, hP]
      · intro P hP
        simpa only [f, ite_eq_left hP, activeIdeals, Function.Embedding.coeFn_mk] using
          local_sum_eq_active s P hP (j P.val) (fixedUnit cF (activeIdeals s) P.val)
            (levelUnit P.val) h

theorem product_active_sums : product_active_sumsStatement := by
  intro s j u R hprime hgood
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert P s hPs ih =>
    have hp := Finset.mem_insert_self P s
    obtain ⟨a, ha, hf⟩ := (local_sums P (hprime P hp) (hgood P hp) (j P)).2.2 (u P) (R P)
    obtain ⟨b, hb, hs⟩ := ih
      (fun Q hQ => hprime Q (Finset.mem_insert_of_mem hQ))
      (fun Q hQ => hgood Q (Finset.mem_insert_of_mem hQ))
    refine ⟨a * b, ?_, fun h => ?_⟩
    · rw [norm_mul]
      simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
    · rw [Finset.prod_insert hPs, Finset.prod_insert hPs, hf, hs]
      ring

private theorem moving_six {moduli S w} (hS : ValidExclusions moduli S)
    (P : movingPrimes S w) : (6 : Integer) ∉ P.val.val := by
  intro h
  rw [show (6 : Integer) = 2 * 3 by decide] at h
  have hp := P.property.1
  exact P.property.2.1 (hS.2.2.2 P.val.val P.val.property hp
    ((hp.mem_or_mem h).imp id Or.inl))

theorem vanishing_fiber : vanishing_fiberStatement := by
  intro moduli S w hS _ _ s j cF hbad h
  obtain ⟨P, hP, hj⟩ := hbad
  have hz : localFourier P.val (j P.val) 0 = 0 := by
    by_contra hne
    exact hj ((local_sums P.val P.property.1 (moving_six hS P) (j P.val)).1 hne)
  rw [sum_local_multipliers,
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩) hz, zero_mul]

theorem evaluated_fiber : evaluated_fiberStatement := by
  intro moduli S w hS _ _ s j cF _
  obtain ⟨A, hA, he⟩ := product_active_sums (activeIdeals s) j
    (fixedUnit cF (activeIdeals s)) levelUnit
    (by
      intro P hP
      obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP
      exact Q.property.1)
    (by
      intro P hP
      obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP
      exact moving_six hS Q)
  let B := ∏ P ∈ Finset.univ.filter (· ∉ s), localFourier P.val (j P.val) 0
  have hB : ‖B‖ ≤ 1 := by
    dsimp only [B]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun P _ =>
      (local_sums P.val P.property.1 (moving_six hS P) (j P.val)).2.1)
  refine ⟨B * A, ?_, fun h => ?_⟩
  · rw [norm_mul]
    simpa using mul_le_mul hB hA (norm_nonneg _) zero_le_one
  · rw [sum_local_multipliers, he, mul_assoc]

end
end LocalUniformity.Eisenstein.ReflectActiveSums
