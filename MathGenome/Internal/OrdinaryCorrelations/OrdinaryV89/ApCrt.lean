import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCrt
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OrdinaryV89.ApCrt

theorem euclideanStep : ApCrtSpec.EuclideanStep := by
  intro a b hb
  dsimp
  have hrem : a - a / b * b = a % b := by rw [Int.emod_def, mul_comm]
  refine ⟨hrem ▸ ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩, ?_⟩
  intro d
  constructor
  · rintro ⟨ha, hd⟩
    exact ⟨hd, dvd_sub ha (dvd_mul_of_dvd_right hd _)⟩
  · rintro ⟨hd, hr⟩
    have h := dvd_add hr (dvd_mul_of_dvd_right hd (a / b))
    simpa using And.intro h hd

theorem bezout : ApCrtSpec.Bezout := by
  intro a b
  exact ⟨Int.gcdA a b, Int.gcdB a b, by
    simpa [mul_comm] using (Int.gcd_eq_gcd_ab a b).symm⟩

theorem coprimeCancellation : ApCrtSpec.CoprimeCancellation := by
  intro p a b h hab
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hab h

theorem primeFactorization : ApCrtSpec.PrimeFactorization := by
  intro n hn
  refine ⟨n.factorization, ⟨?_, Nat.prod_factorization_pow_eq_self hn.ne'⟩, ?_⟩
  · rw [Nat.support_factorization]
    exact fun _ => Nat.prime_of_mem_primeFactors
  · rintro f ⟨hf, heq⟩
    rw [← heq]
    exact (Nat.factorization_prod_pow_eq_self hf).symm

theorem bezoutSolution : ApCrtSpec.BezoutSolution := by
  intro a b u v x y huv z
  let t := x * v * b + y * u * a
  have ht₁ : t ≡ x [ZMOD a] := Int.modEq_iff_dvd.mpr
    ⟨(x - y) * u, by dsimp [t]; linear_combination -x * huv⟩
  have ht₂ : t ≡ y [ZMOD b] := Int.modEq_iff_dvd.mpr
    ⟨(y - x) * v, by dsimp [t]; linear_combination -y * huv⟩
  have hg : a.natAbs.Coprime b.natAbs := by
    have hd : (a.gcd b : ℤ) ∣ u * a + v * b :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) u)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) v)
    rw [huv, Int.natCast_dvd] at hd
    exact Nat.dvd_one.mp hd
  constructor
  · rintro ⟨ha, hb⟩
    exact (Int.modEq_and_modEq_iff_modEq_mul hg).mp ⟨ha.trans ht₁.symm, hb.trans ht₂.symm⟩
  · intro h
    obtain ⟨ha, hb⟩ := (Int.modEq_and_modEq_iff_modEq_mul hg).mpr h
    exact ⟨ha.trans ht₁, hb.trans ht₂⟩

private theorem natGcdLcm (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a.gcd (b.lcm c) = (a.gcd b).lcm (a.gcd c) := by
  have gcd_ne {x y : ℕ} (hx : x ≠ 0) : x.gcd y ≠ 0 :=
    fun h => hx (Nat.gcd_eq_zero_iff.mp h).1
  apply Nat.factorization_inj (gcd_ne ha)
    (Nat.lcm_ne_zero (gcd_ne ha) (gcd_ne ha))
  rw [Nat.factorization_gcd ha (Nat.lcm_ne_zero hb hc),
    Nat.factorization_lcm hb hc, Nat.factorization_lcm (gcd_ne ha) (gcd_ne ha),
    Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc]
  ext p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact min_max_distrib_left _ _ _

private theorem gcdFinsetLcm {ι : Type*} (s : Finset ι) (m : ι → ℕ) (a : ℕ)
    (ha : a ≠ 0) (hm : ∀ i ∈ s, m i ≠ 0) :
    a.gcd (s.lcm m) = s.lcm (fun i => a.gcd (m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hm' (j) (hj : j ∈ s) := hm j (Finset.mem_insert_of_mem hj)
      have hs : s.lcm m ≠ 0 := fun h => by
        obtain ⟨j, hj, hzero⟩ := Finset.lcm_eq_zero_iff.mp h
        exact hm' j hj hzero
      rw [Finset.lcm_insert, Finset.lcm_insert]
      change a.gcd ((m i).lcm (s.lcm m)) = (a.gcd (m i)).lcm (s.lcm _)
      rw [natGcdLcm a (m i) (s.lcm m) ha (hm i (Finset.mem_insert_self i s)) hs, ih hm']

private theorem intDvdFinsetLcm {ι : Type*} (s : Finset ι) (m : ι → ℕ) (z : ℤ) :
    ((s.lcm m : ℕ) : ℤ) ∣ z ↔ ∀ i ∈ s, (m i : ℤ) ∣ z := by
  simp only [Int.natCast_dvd, Finset.lcm_dvd_iff]

private theorem compatiblePair (a b : ℕ) (x y : ℤ)
    (h : ((a.gcd b : ℕ) : ℤ) ∣ y - x) :
    ∃ z : ℤ, (z ≡ x [ZMOD (a : ℤ)]) ∧ (z ≡ y [ZMOD (b : ℤ)]) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨x + a * Nat.gcdA a b * k, Int.modEq_iff_dvd.mpr ?_, Int.modEq_iff_dvd.mpr ?_⟩
  · exact ⟨-(Nat.gcdA a b * k), by ring⟩
  · exact ⟨Nat.gcdB a b * k, by linear_combination hk + k * Nat.gcd_eq_gcd_ab a b⟩

private theorem existsCongruences {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r : ι → ℤ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hr : ∀ i ∈ s, ∀ j ∈ s, ((m i).gcd (m j) : ℤ) ∣ r i - r j) :
    ∃ x : ℤ, ∀ i ∈ s, x ≡ r i [ZMOD (m i : ℤ)] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      have hmem (i) (hi : i ∈ s) := (Finset.mem_insert_of_mem hi : i ∈ insert a s)
      obtain ⟨x, hx⟩ := ih (fun i hi => hm i (hmem i hi))
        (fun i hi j hj => hr i (hmem i hi) j (hmem j hj))
      have hcompat : (((m a).gcd (s.lcm m) : ℕ) : ℤ) ∣ x - r a := by
        rw [gcdFinsetLcm s m (m a) (hm a (Finset.mem_insert_self a s)).ne'
          (fun i hi => (hm i (hmem i hi)).ne'), intDvdFinsetLcm]
        intro j hj
        have h₁ := hr j (hmem j hj) a (Finset.mem_insert_self a s)
        rw [Nat.gcd_comm] at h₁
        have h₂ := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (m a) (m j))).trans
          (Int.modEq_iff_dvd.mp (hx j hj).symm)
        convert dvd_add h₁ h₂ using 1
        ring
      obtain ⟨z, hza, hzx⟩ := compatiblePair (m a) (s.lcm m) (r a) x hcompat
      refine ⟨z, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hza
      · exact (hzx.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hi))).trans (hx i hi)

theorem finiteCongruences : ApCrtSpec.FiniteCongruences := by
  intro ι s m r hm
  constructor
  · intro hr
    obtain ⟨x, hx⟩ := existsCongruences s m r hm hr
    refine ⟨x, fun z => ?_⟩
    rw [Int.modEq_iff_dvd, intDvdFinsetLcm]
    exact ⟨fun hz i hi => Int.modEq_iff_dvd.mp ((hz i hi).trans (hx i hi).symm),
      fun hz i hi => (Int.modEq_iff_dvd.mpr (hz i hi)).trans (hx i hi)⟩
  · rintro ⟨x, hx⟩ i hi j hj
    have h := (hx x).mpr Int.ModEq.rfl
    exact Int.modEq_iff_dvd.mp
      (((h j hj).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))).symm.trans
        ((h i hi).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))))


theorem coprimeCoordinates : ApCrtSpec.CoprimeCoordinates := by
  classical
  intro ι _ m hm hcop
  let M := ∏ i, m i
  change ∃ e : ZMod M ≃+* (∀ i, ZMod (m i)), _
  let : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'⟩
  let (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  have hprod (i : ι) : (∏ j ∈ Finset.univ.erase i, m j) * m i = M :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hquot (i : ι) : M / m i = ∏ j ∈ Finset.univ.erase i, m j := by
    rw [← hprod i, Nat.mul_div_cancel _ (hm i)]
  have hqcop (i : ι) : (M / m i).Coprime (m i) := by
    rw [hquot, Nat.coprime_prod_left_iff]
    exact fun j hj => hcop (Finset.ne_of_mem_erase hj)
  have hdvd (i : ι) : m i ∣ M := by
    rw [← hprod i]
    exact dvd_mul_left _ _
  let reduce : ZMod M →+* (∀ i, ZMod (m i)) :=
    RingHom.pi (fun i => ZMod.castHom (hdvd i) _)
  have hcast (z : ℤ) (i : ι) : reduce (z : ZMod M) i = (z : ZMod (m i)) :=
    map_intCast (ZMod.castHom (hdvd i) _) z
  have hcoef (i : ι) : (M / m i : ℕ) * (Nat.gcdA (M / m i) (m i) : ZMod (m i)) =
      (1 : ZMod (m i)) := by
    have h := Int.gcd_a_modEq (M / m i) (m i)
    rw [show (M / m i).gcd (m i) = 1 from hqcop i, Nat.cast_one] at h
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  have hidem (i j : ι) : reduce (ApCrtSpec.cofactorIdempotent m i : ZMod M) j =
      if i = j then 1 else 0 := by
    rw [hcast]
    by_cases h : i = j
    · subst j
      simp only [ApCrtSpec.cofactorIdempotent, Int.cast_mul, Int.cast_natCast]
      exact hcoef i
    · have hdiv : m j ∣ M / m i := by
        rw [hquot]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨fun heq => h heq.symm, Finset.mem_univ _⟩)
      have hz : ((M / m i : ℕ) : ZMod (m j)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      simp only [ApCrtSpec.cofactorIdempotent, Int.cast_mul, Int.cast_natCast]
      rw [hz, zero_mul]
      simp [h]
  let lift (x : ∀ i, ZMod (m i)) : ZMod M :=
    ∑ i, (x i).val * (ApCrtSpec.cofactorIdempotent m i : ZMod M)
  have hlift (x : ∀ i, ZMod (m i)) : reduce (lift x) = x := by
    funext j
    let proj := (Pi.evalRingHom (fun i => ZMod (m i)) j).comp reduce
    change proj (lift x) = x j
    simp only [lift, map_sum, map_mul, map_natCast]
    change (∑ i, ((x i).val : ZMod (m j)) * reduce
      (ApCrtSpec.cofactorIdempotent m i : ZMod M) j) = x j
    simp only [hidem, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ZMod.natCast_zmod_val]
  have hinj : Function.Injective reduce := by
    intro x y hxy
    have hx : ((x.val : ℤ) : ZMod M) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hy : ((y.val : ℤ) : ZMod M) = y := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hx, ← hy] at hxy ⊢
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    rw [Int.modEq_iff_dvd]
    have hlcm : (Finset.univ.lcm m : ℕ) = M := Finset.lcm_eq_prod (fun _ _ _ _ h => hcop h)
    conv_lhs => rw [← hlcm]
    rw [intDvdFinsetLcm]
    intro i _
    have hi := congrFun hxy i
    rw [hcast, hcast] at hi
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi
  let e := RingEquiv.ofBijective reduce ⟨hinj, fun x => ⟨lift x, hlift x⟩⟩
  refine ⟨e, hcast, ?_, hidem, ?_⟩
  · intro i
    exact (ZMod.inv_eq_of_mul_eq_one _ _ _ (hcoef i)).symm
  · intro x
    apply e.injective
    rw [e.apply_symm_apply]
    exact (hlift x).symm

/-- The cofactor lifts are idempotents in the ring modulo the product. -/
theorem cofactorIdempotent_sq {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j))) (i : ι) :
    let t := (ApCrtSpec.cofactorIdempotent m i : ZMod (∏ j, m j))
    t * t = t := by
  classical
  obtain ⟨e, _, _, hdelta, _⟩ := coprimeCoordinates m hm hcop
  apply e.injective
  ext j
  rw [map_mul]
  change e _ j * e _ j = _
  rw [hdelta]
  by_cases h : i = j <;> simp [h]

/-- A bijection with a product preserves the uniform counting law on rectangles. -/
theorem rectangleUniform {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (e : ZMod M ≃ (∀ i, ZMod (m i))) :
    ApCrtSpec.RectangleUniform m e := by
  classical
  let (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  have hM : M = ∏ i, m i := by
    simpa only [Fintype.card_pi, ZMod.card] using Fintype.card_congr e
  intro A
  let S := Finset.univ.filter (fun z => ∀ i, e z i ∈ A i)
  let restricted : S ≃ (∀ i, A i) :=
    { toFun := fun z i => ⟨e z i, (Finset.mem_filter.mp z.property).2 i⟩
      invFun := fun x => ⟨e.symm (fun i => (x i : ZMod (m i))),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          rw [e.apply_symm_apply]
          exact (x i).property⟩⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun x => funext fun i => Subtype.ext (congrFun (e.apply_symm_apply _) i) }
  have hcard : S.card = ∏ i, (A i).card := by
    simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr restricted
  change (S.card : ℚ) / (M : ℚ) = _
  rw [hcard, hM, Finset.prod_div_distrib]
  simp only [Nat.cast_prod]

theorem primePowerUniform : ApCrtSpec.PrimePowerUniform := by
  intro n _
  let m := ApCrtSpec.primePowerModulus n
  have hp (p : n.primeFactors) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  have hm (p) : 0 < m p := pow_pos (hp p).pos _
  have hcop : Pairwise (fun p q => (m p).Coprime (m q)) := by
    intro p q hpq
    exact ((Nat.coprime_primes (hp p) (hp q)).mpr
      (fun h => hpq (Subtype.ext h))).pow _ _
  have hprod : ∏ p, m p = n := by
    have hfac := Nat.prod_factorization_pow_eq_self (NeZero.ne n)
    change (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n at hfac
    rw [Nat.support_factorization, Finset.prod_subtype _ (fun _ => Iff.rfl)] at hfac
    exact hfac
  obtain ⟨e, he, -⟩ := coprimeCoordinates m hm hcop
  have hex : ∃ e : ZMod (∏ p, m p) ≃+* (∀ p, ZMod (m p)),
      ∀ (z : ℤ) p, e (z : ZMod (∏ p, m p)) p = (z : ZMod (m p)) := ⟨e, he⟩
  rw [hprod] at hex
  obtain ⟨e', he'⟩ := hex
  exact ⟨e', he', rectangleUniform m hm e'.toEquiv⟩

end OrdinaryV89.ApCrt
