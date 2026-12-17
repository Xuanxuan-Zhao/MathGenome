import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CandidateBounds
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteCoset
import Mathlib.Data.Nat.Factorization.Induction

namespace ComplexShiftLimits

open FiniteCosetSpec
open ResidueSpec (ModelCharacter)
open scoped BigOperators

private theorem unit_iff_prime_reductions {m : ℕ} [NeZero m] (n : ℤ) :
    IsUnit (n : ZMod m) ↔
      ∀ p : Nat.Primes, p.val ∣ m → (n : ZMod p.val) ≠ 0 := by
  constructor
  · intro hn p hp
    let : Fact p.val.Prime := ⟨p.prop⟩
    simpa only [map_intCast] using (hn.map (ZMod.castHom hp (ZMod p.val))).ne_zero
  · intro hn
    by_contra h
    have hc : ¬(n : ZMod m).val.Coprime m := by
      simpa only [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] using h
    obtain ⟨p, hp, hval, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    apply hn ⟨p, hp⟩ hpm
    rw [← ZMod.cast_intCast hpm n, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hval

private theorem allowed_int_iff (L : ℕ+) (a : ℤ) :
    IsAllowedDisplacement L a ↔ ∀ p : Nat.Primes, p.val ∣ (L : ℕ) →
      (a : ZMod p.val) = 0 := by
  constructor
  · intro h p hp
    simpa only [ZMod.cast_intCast hp a] using h p hp
  · intro h p hp
    rw [ZMod.cast_intCast hp a]
    exact h p hp

private theorem cast_progression (m : ℕ) (n i : ℤ) :
    ((n + i * (m : ℤ) : ℤ) : ZMod m) = n := by simp

private theorem progression_hits {m : ℕ} (p : Nat.Primes) (hp : ¬ p.val ∣ m)
    (n : ℤ) (x : ZMod p.val) :
    ∃ b : ℤ, ((n + b * (m : ℤ) : ℤ) : ZMod p.val) = x := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  have hm : (m : ZMod p.val) ≠ 0 := fun h => hp ((ZMod.natCast_eq_zero_iff _ _).1 h)
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective ((x - (n : ZMod p.val)) / (m : ZMod p.val))
  refine ⟨b, ?_⟩
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, hb, div_mul_cancel₀ _ hm, add_sub_cancel]

private theorem congruences_prime_step {k m : ℕ} [NeZero m] (p : Nat.Primes)
    (hp : p.val ∣ m ∨ k + 2 < p.val) (Q : Path Circle) (hQ : IsPhasePolynomial k Q)
    (f : ZMod m → Circle)
    (h : ∀ n : ℤ, IsUnit (n : ZMod (p.val * m)) → Q n = f n) :
    ∀ n : ℤ, IsUnit (n : ZMod m) → Q n = f n := by
  let : NeZero (p.val * m) := ⟨mul_ne_zero p.prop.ne_zero (NeZero.ne _)⟩
  intro n hn
  by_cases hd : p.val ∣ m
  · apply h n
    apply (unit_iff_prime_reductions n).2
    intro r hr
    apply (unit_iff_prime_reductions n).1 hn r
    rcases r.prop.dvd_mul.mp hr with hrp | hrm
    · exact ((Nat.prime_dvd_prime_iff_eq r.prop p.prop).1 hrp) ▸ hd
    · exact hrm
  · let : Fact p.val.Prime := ⟨p.prop⟩
    obtain ⟨b, hb⟩ := progression_hits p hd n (m : ZMod p.val)
    have hcast (j : ℤ) :
        ((n + b * (m : ℤ) + j * (m : ℤ) : ℤ) : ZMod m) = n := by
      rw [cast_progression, cast_progression]
    have heq := phasePolynomialProgressionConstant k Q (n + b * (m : ℤ)) m (f n) hQ
      (fun j => by
        let t : ℤ := n + b * (m : ℤ) + (j.val : ℤ) * (m : ℤ)
        have ht' : (t : ZMod m) = n := hcast j.val
        have ht : IsUnit (t : ZMod (p.val * m)) := by
          apply (unit_iff_prime_reductions t).2
          intro r hr
          rcases r.prop.dvd_mul.mp hr with hrp | hrm
          · have hr_eq : r = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.prop p.prop).1 hrp)
            subst r
            have hm : (m : ZMod p.val) ≠ 0 :=
              fun hz => hd ((ZMod.natCast_eq_zero_iff _ _).1 hz)
            have hj : ((j.val + 1 : ℕ) : ZMod p.val) ≠ 0 := by
              rw [ne_eq, ZMod.natCast_eq_zero_iff]
              have hlt := hp.resolve_left hd
              exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := j.isLt; omega)
            change ((n + b * (m : ℤ) + (j.val : ℤ) * (m : ℤ) : ℤ) : ZMod p.val) ≠ 0
            rw [Int.cast_add, hb, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
              ← one_add_mul, add_comm (1 : ZMod p.val)]
            exact mul_ne_zero (by simpa only [Nat.cast_add, Nat.cast_one] using hj) hm
          · have hh := (unit_iff_prime_reductions n).1 hn r hrm
            rwa [← ZMod.cast_intCast hrm t, ht', ZMod.cast_intCast hrm n]
        exact ht' ▸ h t ht)
      (-b)
    convert heq using 2
    ring

private theorem congruences_descend {k L d : ℕ} [NeZero L]
    (hlarge : ∀ p : Nat.Primes, p.val ∣ d → ¬ p.val ∣ L → k + 2 < p.val)
    (Q : Path Circle) (hQ : IsPhasePolynomial k Q) (f : ZMod L → Circle)
    (hd0 : d ≠ 0) (h : ∀ n : ℤ, IsUnit (n : ZMod (d * L)) → Q n = f n) :
    ∀ n : ℤ, IsUnit (n : ZMod L) → Q n = f n := by
  revert hlarge hd0 h
  induction d using induction_on_primes with
  | zero => simp
  | one =>
    intro _ _ h
    rwa [one_mul] at h
  | prime_mul p d hp ih =>
    intro hl hd0 h
    have hd := right_ne_zero_of_mul hd0
    let : NeZero (d * L) := ⟨mul_ne_zero hd (NeZero.ne _)⟩
    let reduce := ZMod.castHom (dvd_mul_left L d) (ZMod L)
    apply ih (fun r hr => hl r (dvd_mul_of_dvd_right hr p)) hd
    intro n hn
    have h' := congruences_prime_step ⟨p, hp⟩
      (m := d * L) (Q := Q) (k := k)
      (or_iff_not_imp_left.mpr fun hp' =>
        hl ⟨p, hp⟩ (dvd_mul_right p d)
          (fun hpL => hp' (dvd_mul_of_dvd_right hpL d)))
      hQ (f ∘ reduce) (fun t ht => by
        rw [Function.comp_apply, map_intCast]
        apply h t
        rw [Nat.mul_assoc]
        exact ht) n hn
    simpa only [Function.comp_apply, map_intCast] using h'

private theorem allowed_lift_mul {L d : ℕ} (a : ℤ)
    (ha : ∀ p : Nat.Primes, p.val ∣ L → (a : ZMod p.val) = 0)
    (hd : d ≠ 0) :
    ∃ b : ℤ, (b : ZMod L) = a ∧
      ∀ p : Nat.Primes, p.val ∣ d * L → (b : ZMod p.val) = 0 := by
  revert hd
  induction d using induction_on_primes with
  | zero => simp
  | one =>
    intro _
    exact ⟨a, rfl, fun p hp => ha p (by simpa using hp)⟩
  | prime_mul p d hp ih =>
    intro hd
    obtain ⟨b, hb, hb'⟩ := ih (right_ne_zero_of_mul hd)
    by_cases hp' : p ∣ d * L
    · refine ⟨b, hb, fun r hr => hb' r ?_⟩
      rcases r.prop.dvd_mul.mp (by simpa only [Nat.mul_assoc] using hr) with hr | hr
      · rwa [(Nat.prime_dvd_prime_iff_eq r.prop hp).1 hr]
      · exact hr
    · obtain ⟨j, hj⟩ := progression_hits ⟨p, hp⟩ hp' b 0
      refine ⟨b + j * ((d * L : ℕ) : ℤ), ?_, ?_⟩
      · have h := congrArg (ZMod.castHom (dvd_mul_left L d) (ZMod L))
          (cast_progression (d * L) b j)
        simp only [map_intCast] at h
        exact h.trans hb
      · intro r hr
        rcases r.prop.dvd_mul.mp (by simpa only [Nat.mul_assoc] using hr) with hr | hr
        · have he : r = ⟨p, hp⟩ := Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.prop hp).1 hr)
          subst r
          exact hj
        · have h := congrArg (ZMod.castHom hr (ZMod r.val))
            (cast_progression (d * L) b j)
          simp only [map_intCast] at h
          exact h.trans (hb' r hr)

theorem comparisonCandidatesEnlarge : comparisonCandidatesEnlargeStatement := by
  intro B k χ₁ χ₂ w₁ w₂ M L hd hl
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  obtain ⟨d, hd'⟩ := hd
  have HM : (M : ℕ) = d * (L : ℕ) := hd'.trans (Nat.mul_comm ..)
  have hd0 : d ≠ 0 := by
    intro h
    exact M.ne_zero (by simp [HM, h])
  have hl' (p : Nat.Primes) (hp : p.val ∣ d) :
      ¬p.val ∣ (L : ℕ) → k + 2 < p.val :=
    hl p (HM ▸ dvd_mul_of_dvd_left hp _)
  ext c
  obtain ⟨a, Q⟩ := c
  constructor
  · rintro ⟨⟨b, R⟩, ⟨hb, hR, he⟩, hc⟩
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective b
    injection hc with ha hRQ
    subst Q
    rw [ZMod.cast_intCast (HM ▸ dvd_mul_left _ _)] at ha
    subst a
    refine ⟨(allowed_int_iff L t).2 (fun p hp =>
      (allowed_int_iff M t).1 hb p (HM ▸ dvd_mul_of_dvd_right hp d)), hR, ?_⟩
    apply congruences_descend hl' R hR _ hd0
    intro n hn
    simpa only [ZMod.cast_intCast (HM ▸ dvd_mul_left _ _)] using
      he n (by rw [HM]; exact hn)
  · rintro ⟨ha, hQ, he⟩
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, hb, hb'⟩ := allowed_lift_mul t ((allowed_int_iff L t).1 ha) hd0
    have hbL : (ZMod.cast (b : ZMod (M : ℕ)) : ZMod (L : ℕ)) = t :=
      (ZMod.cast_intCast (HM ▸ dvd_mul_left _ _) b).trans hb
    refine ⟨((b : ZMod (M : ℕ)), Q), ⟨(allowed_int_iff M b).2 ?_, hQ, ?_⟩, ?_⟩
    · intro p hp
      exact hb' p (HM ▸ hp)
    · intro n hn
      rw [hbL]
      exact he n (by
        simpa only [map_intCast] using hn.map (ZMod.castHom (HM ▸ dvd_mul_left _ _) (ZMod (L : ℕ))))
    · exact Prod.ext hbL rfl

private theorem comparisonModulus_comm (B : Set Nat.Primes) (k : ℕ) (χ ψ : ModelCharacter) :
    comparisonModulus B k χ ψ = comparisonModulus B k ψ χ := by
  unfold comparisonModulus CosetTestSpec.comparisonModulus
  congr 1
  exact Subtype.ext (Nat.lcm_comm ..)

private theorem small_prime_dvd_comparison {B : Set Nat.Primes} {k : ℕ}
    {χ ψ : ModelCharacter} {p : Nat.Primes} (hB : p ∈ B) (hp : p.val ≤ k + 2) :
    p.val ∣ (comparisonModulus B k χ ψ : ℕ) :=
  (primeDvdLiveModulus ..).2 ((memLiveModulusPrimes ..).2 ⟨hB, Or.inr hp⟩)

private theorem prime_mem_bad_of_dvd_comparison {B : Set Nat.Primes} {k : ℕ}
    {χ ψ : ModelCharacter} {p : Nat.Primes} (hp : p.val ∣ (comparisonModulus B k χ ψ : ℕ)) :
    p ∈ B :=
  ((memLiveModulusPrimes ..).1 ((primeDvdLiveModulus ..).1 hp)).1

private noncomputable def badCharacterPrimes (B : Set Nat.Primes) (χ : ModelCharacter) :
    Finset Nat.Primes := by
  classical
  exact ((χ.level : ℕ).primeFactors.subtype Nat.Prime).filter (· ∈ B)

private noncomputable def badCharacterValue (B : Set Nat.Primes) (χ : ModelCharacter)
    (n : ℤ) : Circle :=
  ∏ p ∈ badCharacterPrimes B χ, residuePrimeCharacter χ p (L := χ.level) n

private theorem mem_badCharacterPrimes {B : Set Nat.Primes} {χ : ModelCharacter}
    {p : Nat.Primes} :
    p ∈ badCharacterPrimes B χ ↔ p.val ∈ (χ.level : ℕ).primeFactors ∧ p ∈ B := by
  classical
  unfold badCharacterPrimes
  unfold Nat.Primes at B p ⊢
  rw [Finset.mem_filter, Finset.mem_subtype]

private theorem residuePrimeCharacter_eq_on_integer (χ : ModelCharacter) (p : Nat.Primes)
    {L : ℕ+} (hd : p.val ^ (χ.level : ℕ).factorization p.val ∣ (L : ℕ)) (n : ℤ) :
    residuePrimeCharacter χ p (L := L) n = residuePrimeCharacter χ p (L := χ.level) n := by
  classical
  by_cases hp : p.val ∈ (χ.level : ℕ).primeFactors
  · have hd' := Nat.ordProj_dvd (χ.level : ℕ) p.val
    let g (r : ZMod (p.val ^ (χ.level : ℕ).factorization p.val)) : Circle :=
      let ψ := LocalPairsSpec.conductorPrimeCharacter χ ⟨p.val, hp⟩
      if hr : IsUnit r then
        ⟨ψ r, (mem_sphere_zero_iff_norm).2
          (by rw [← hr.unit_spec]; exact ψ.unit_norm_eq_one hr.unit)⟩
      else 1
    simp only [CosetTestSpec.residuePrimeCharacter, hp, dite_eq_left]
    change g (ZMod.cast (n : ZMod (L : ℕ))) = g (ZMod.cast (n : ZMod (χ.level : ℕ)))
    exact congrArg g ((ZMod.cast_intCast hd n).trans (ZMod.cast_intCast hd' n).symm)
  · simp [CosetTestSpec.residuePrimeCharacter, hp]

private theorem badCharacterValue_eq_prod (B : Set Nat.Primes) (k : ℕ)
    (q : ℕ+) (χ : ModelCharacter) (hq : (χ.level : ℕ) ∣ (q : ℕ)) (n : ℤ) :
    (∏ p ∈ liveModulusPrimes B k q, residuePrimeCharacter χ p (L := liveModulus B k q) n) =
      badCharacterValue B χ n := by
  classical
  have hsub : badCharacterPrimes B χ ⊆ liveModulusPrimes B k q := by
    intro p hp
    obtain ⟨hc, hB⟩ := mem_badCharacterPrimes.mp hp
    exact (memLiveModulusPrimes ..).2 ⟨hB, Or.inl ((Nat.dvd_of_mem_primeFactors hc).trans hq)⟩
  unfold badCharacterValue
  rw [← Finset.prod_subset hsub (fun p hp hn => by
    have hc : p.val ∉ (χ.level : ℕ).primeFactors := fun hc =>
      hn (mem_badCharacterPrimes.mpr ⟨hc, ((memLiveModulusPrimes ..).1 hp).1⟩)
    simp [CosetTestSpec.residuePrimeCharacter, hc])]
  exact Finset.prod_congr rfl fun p hp =>
    residuePrimeCharacter_eq_on_integer χ p (primePower_dvd_liveModulus (hsub hp) hq) n

private theorem ratio_on_integers (B : Set Nat.Primes) (k : ℕ) (χ ψ : ModelCharacter)
    (w v : Phase) (a n : ℤ) :
    comparisonRatio B k χ ψ w v a n =
      comparisonCentre B χ ψ w v * (badCharacterValue B χ n / badCharacterValue B ψ (n + a)) := by
  classical
  unfold comparisonRatio CosetTestSpec.comparisonRatio
  rw [Finset.prod_div_distrib, ← Int.cast_add]
  exact congrArg₂ (fun x y => comparisonCentre B χ ψ w v * (x / y))
    (badCharacterValue_eq_prod B k (χ.level.lcm ψ.level) χ (Nat.dvd_lcm_left ..) n)
    (badCharacterValue_eq_prod B k (χ.level.lcm ψ.level) ψ (Nat.dvd_lcm_right ..) (n + a))

private theorem comparisonCentre_swap (B : Set Nat.Primes) (χ ψ : ModelCharacter)
    (w v : Phase) :
    comparisonCentre B ψ χ v w = (comparisonCentre B χ ψ w v)⁻¹ := by
  classical
  unfold comparisonCentre CosetTestSpec.comparisonCentre
  have he : ψ.level.lcm χ.level = χ.level.lcm ψ.level := Subtype.ext (Nat.lcm_comm ..)
  rw [he, ← Circle.exp_neg, neg_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [← neg_div, neg_sub]

private theorem comparisonCentre_self (B : Set Nat.Primes) (χ : ModelCharacter) (w : Phase) :
    comparisonCentre B χ χ w w = 1 := by
  simp [comparisonCentre, CosetTestSpec.comparisonCentre, Circle.exp_zero]

private theorem summable_good_angles {B : Set Nat.Primes} {χ ψ : ModelCharacter} {w v : Phase}
    (h : ∀ p ∉ B, LocalPairsSpec.localPhasePair χ w p = LocalPairsSpec.localPhasePair ψ v p) :
    Summable (fun p : {p : Nat.Primes // p ∉ B} =>
      (ResidueSpec.principalAngle w p.val - ResidueSpec.principalAngle v p.val) /
        ((p.val.val : ℝ) - 1)) := by
  classical
  let q := χ.level.lcm ψ.level
  let s := ((q : ℕ).primeFactors.subtype Nat.Prime).subtype (· ∉ B)
  apply summable_of_ne_finset_zero (s := s)
  intro p hp
  have hq : p.val.val ∉ (q : ℕ).primeFactors :=
    fun hq => hp (Finset.mem_subtype.mpr (Finset.mem_subtype.mpr hq))
  have hoff (θ : ModelCharacter) (hθ : (θ.level : ℕ) ∣ (q : ℕ)) :
      p.val.val ∉ (θ.level : ℕ).primeFactors := by
    intro hm
    exact hq (Nat.mem_primeFactors.mpr
      ⟨p.val.prop, (Nat.dvd_of_mem_primeFactors hm).trans hθ, q.ne_zero⟩)
  have hw := congrArg Prod.snd (h p.val p.prop)
  change LocalPairsSpec.localPhaseMultiplier χ w p.val =
    LocalPairsSpec.localPhaseMultiplier ψ v p.val at hw
  simp only [LocalPairsSpec.localPhaseMultiplier, hoff χ (Nat.dvd_lcm_left ..),
    hoff ψ (Nat.dvd_lcm_right ..), ite_false] at hw
  simp [ResidueSpec.principalAngle, hw]

private theorem comparisonCentre_mul {B : Set Nat.Primes} {χ₁ χ₂ χ₃ : ModelCharacter}
    {w₁ w₂ w₃ : Phase}
    (h₁₂ : ∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p)
    (h₂₃ : ∀ p ∉ B, LocalPairsSpec.localPhasePair χ₂ w₂ p = LocalPairsSpec.localPhasePair χ₃ w₃ p) :
    comparisonCentre B χ₁ χ₂ w₁ w₂ * comparisonCentre B χ₂ χ₃ w₂ w₃ =
      comparisonCentre B χ₁ χ₃ w₁ w₃ := by
  rw [comparisonCentre_eq_tsum _ _ _ _ _ h₁₂, comparisonCentre_eq_tsum _ _ _ _ _ h₂₃,
    comparisonCentre_eq_tsum _ _ _ _ _ (fun p hp => (h₁₂ p hp).trans (h₂₃ p hp)),
    ← Circle.exp_add, ← neg_add, ← (summable_good_angles h₁₂).tsum_add (summable_good_angles h₂₃)]
  apply congrArg (fun z : ℝ => Circle.exp (-z))
  apply tsum_congr
  intro p
  rw [← add_div, sub_add_sub_cancel]

private theorem phaseDifference_mul (P Q : Path Circle) (j : ℕ) :
    iteratedPhaseDifference j (P * Q) = iteratedPhaseDifference j P * iteratedPhaseDifference j Q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (unitPhaseDifference^[j + 1]) (P * Q) =
      (unitPhaseDifference^[j + 1]) P * (unitPhaseDifference^[j + 1]) Q
    simp only [Function.iterate_succ_apply']
    change unitPhaseDifference (iteratedPhaseDifference j (P * Q)) = _
    rw [ih]
    funext n
    simp only [unitPhaseDifference, TopCoordinatesSpec.phaseDifference,
      TopCoordinatesSpec.unitPhaseDifference, Pi.mul_apply, mul_div_mul_comm]
    rfl

private theorem phaseDifference_inv (P : Path Circle) (j : ℕ) :
    iteratedPhaseDifference j P⁻¹ = (iteratedPhaseDifference j P)⁻¹ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (unitPhaseDifference^[j + 1]) P⁻¹ = ((unitPhaseDifference^[j + 1]) P)⁻¹
    simp only [Function.iterate_succ_apply']
    change unitPhaseDifference (iteratedPhaseDifference j P⁻¹) = _
    rw [ih]
    funext n
    simp only [unitPhaseDifference, TopCoordinatesSpec.phaseDifference,
      TopCoordinatesSpec.unitPhaseDifference, Pi.inv_apply, inv_div_inv, inv_div]
    rfl

private theorem phasePolynomial_one (k : ℕ) :
    IsPhasePolynomial k (1 : Path Circle) ∧ leadingDifference k (1 : Path Circle) = 1 := by
  have h : unitPhaseDifference (1 : Path Circle) = 1 := by
    funext n
    exact div_self' (1 : Circle)
  exact ⟨Function.iterate_fixed h _, congrFun (Function.iterate_fixed h k) 0⟩

private theorem phasePolynomial_translate {k : ℕ} {P : Path Circle}
    (hP : IsPhasePolynomial k P) (a : ℤ) :
    IsPhasePolynomial k (fun n => P (n + a)) ∧
      leadingDifference k (fun n => P (n + a)) = leadingDifference k P := by
  simpa [add_comm a] using phasePolynomialProgression k P a 1 hP

private theorem lift_phase_candidate {B : Set Nat.Primes} {k : ℕ} {χ ψ : ModelCharacter}
    {w v : Phase} {M : ℕ+} (hd : (comparisonModulus B k χ ψ : ℕ) ∣ (M : ℕ))
    (hM : ∀ p : Nat.Primes, p.val ∣ (M : ℕ) → p ∈ B)
    {x : Circle} (hx : x ∈ comparisonPhases B k χ ψ w v) :
    ∃ a : ℤ, ∃ Q : Path Circle,
      IsAllowedDisplacement M a ∧ IsPhasePolynomial k Q ∧ leadingDifference k Q = x ∧
      ∀ n : ℤ, IsUnit (n : ZMod (M : ℕ)) → Q n = comparisonRatio B k χ ψ w v a n := by
  obtain ⟨⟨a, Q⟩, hc, rfl⟩ := hx
  rw [← comparisonCandidatesEnlarge B k χ ψ w v M hd
    (fun p hp hn => Nat.lt_of_not_ge (fun hle => hn (small_prime_dvd_comparison (hM p hp) hle)))] at hc
  obtain ⟨⟨b, R⟩, ⟨hb, hR, htest⟩, he⟩ := hc
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective b
  have hr : R = Q := congrArg Prod.snd he
  subst R
  exact ⟨t, Q, hb, hR, rfl, fun n hn => by
    simpa only [ZMod.cast_intCast hd t] using htest n hn⟩

private theorem descend_phase_candidate {B : Set Nat.Primes} {k : ℕ} {χ ψ : ModelCharacter}
    {w v : Phase} {M : ℕ+} (hd : (comparisonModulus B k χ ψ : ℕ) ∣ (M : ℕ))
    (hM : ∀ p : Nat.Primes, p.val ∣ (M : ℕ) → p ∈ B)
    (a : ℤ) (Q : Path Circle) (ha : IsAllowedDisplacement M a) (hQ : IsPhasePolynomial k Q)
    (hQ' : ∀ n : ℤ, IsUnit (n : ZMod (M : ℕ)) → Q n = comparisonRatio B k χ ψ w v a n) :
    leadingDifference k Q ∈ comparisonPhases B k χ ψ w v := by
  refine ⟨((a : ZMod (comparisonModulus B k χ ψ : ℕ)), Q), ?_, rfl⟩
  rw [← comparisonCandidatesEnlarge B k χ ψ w v M hd
    (fun p hp hn => Nat.lt_of_not_ge (fun hle => hn (small_prime_dvd_comparison (hM p hp) hle)))]
  exact ⟨((a : ZMod (M : ℕ)), Q), ⟨ha, hQ, fun n hn => by
    simpa only [ZMod.cast_intCast hd a] using hQ' n hn⟩, Prod.ext (ZMod.cast_intCast hd a) rfl⟩

private theorem allowed_add {M : ℕ+} {a b : ℤ}
    (ha : IsAllowedDisplacement M a) (hb : IsAllowedDisplacement M b) :
    IsAllowedDisplacement M (a + b : ℤ) := by
  apply (allowed_int_iff M _).2
  intro p hp
  simp only [Int.cast_add, (allowed_int_iff M a).1 ha p hp, (allowed_int_iff M b).1 hb p hp,
    add_zero]

private theorem allowed_neg {M : ℕ+} {a : ℤ} (ha : IsAllowedDisplacement M a) :
    IsAllowedDisplacement M (-a : ℤ) := by
  apply (allowed_int_iff M _).2
  intro p hp
  simp only [Int.cast_neg, (allowed_int_iff M a).1 ha p hp, neg_zero]

private theorem unit_translate {M : ℕ+} {a n : ℤ}
    (ha : IsAllowedDisplacement M a) (hn : IsUnit (n : ZMod (M : ℕ))) :
    IsUnit ((n + a : ℤ) : ZMod (M : ℕ)) := by
  rw [Int.cast_add]
  exact isUnit_add_of_isAllowedDisplacement ha hn

theorem comparisonComposition : comparisonCompositionStatement := by
  intro B k χ₁ χ₂ χ₃ w₁ w₂ w₃ h₁₂ h₂₃ x hx y hy
  let L₁₂ := comparisonModulus B k χ₁ χ₂
  let L₂₃ := comparisonModulus B k χ₂ χ₃
  let L₁₃ := comparisonModulus B k χ₁ χ₃
  let M := L₁₂ * (L₂₃ * L₁₃)
  have hd₁₂ : (L₁₂ : ℕ) ∣ (M : ℕ) := dvd_mul_right _ _
  have hd₂₃ : (L₂₃ : ℕ) ∣ (M : ℕ) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hd₁₃ : (L₁₃ : ℕ) ∣ (M : ℕ) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hM (p : Nat.Primes) (hp : p.val ∣ (M : ℕ)) : p ∈ B := by
    change p.val ∣ (L₁₂ : ℕ) * ((L₂₃ : ℕ) * (L₁₃ : ℕ)) at hp
    rcases p.prop.dvd_mul.mp hp with hp | hp
    · exact prime_mem_bad_of_dvd_comparison hp
    rcases p.prop.dvd_mul.mp hp with hp | hp
    · exact prime_mem_bad_of_dvd_comparison hp
    · exact prime_mem_bad_of_dvd_comparison hp
  obtain ⟨a, P, ha, hP, hPx, htestP⟩ := lift_phase_candidate hd₁₂ hM hx
  obtain ⟨b, Q, hb, hQ, hQy, htestQ⟩ := lift_phase_candidate hd₂₃ hM hy
  let Q' : Path Circle := fun n => Q (n + a)
  have hQ' := phasePolynomial_translate hQ a
  have hdeg : IsPhasePolynomial k (P * Q') := by
    change iteratedPhaseDifference (k + 1) (P * Q') = 1
    rw [phaseDifference_mul, show iteratedPhaseDifference (k + 1) P = 1 from hP,
      show iteratedPhaseDifference (k + 1) Q' = 1 from hQ'.1, mul_one]
  have htop : leadingDifference k (P * Q') = x * y := by
    change iteratedPhaseDifference k (P * Q') 0 = _
    rw [phaseDifference_mul, Pi.mul_apply]
    exact congrArg₂ (· * ·) hPx (hQ'.2.trans hQy)
  rw [← htop]
  apply descend_phase_candidate hd₁₃ hM (a + b) (P * Q') (allowed_add ha hb) hdeg
  intro n hn
  change P n * Q (n + a) = _
  rw [htestP n hn, htestQ (n + a) (unit_translate ha hn),
    ratio_on_integers, ratio_on_integers, ratio_on_integers,
    ← comparisonCentre_mul h₁₂ h₂₃, add_assoc]
  rw [mul_mul_mul_comm, div_mul_div_cancel]

private theorem comparison_inverse_mem {B : Set Nat.Primes} {k : ℕ} {χ ψ : ModelCharacter}
    {w v : Phase} {x : Circle} (hx : x ∈ comparisonPhases B k χ ψ w v) :
    x⁻¹ ∈ comparisonPhases B k ψ χ v w := by
  let M := comparisonModulus B k χ ψ
  have hM (p : Nat.Primes) (hp : p.val ∣ (M : ℕ)) : p ∈ B :=
    prime_mem_bad_of_dvd_comparison hp
  obtain ⟨a, Q, ha, hQ, htop, htest⟩ := lift_phase_candidate (M := M) dvd_rfl hM hx
  let Q' : Path Circle := fun n => Q (n + (-a))
  have hQ' := phasePolynomial_translate hQ (-a)
  have hdeg : IsPhasePolynomial k Q'⁻¹ := by
    change iteratedPhaseDifference (k + 1) Q'⁻¹ = 1
    rw [phaseDifference_inv, show iteratedPhaseDifference (k + 1) Q' = 1 from hQ'.1, inv_one]
  have ht : leadingDifference k Q'⁻¹ = x⁻¹ := by
    change iteratedPhaseDifference k Q'⁻¹ 0 = x⁻¹
    rw [phaseDifference_inv, Pi.inv_apply]
    exact congrArg Inv.inv (hQ'.2.trans htop)
  have hd : (comparisonModulus B k ψ χ : ℕ) ∣ (M : ℕ) := by
    rw [comparisonModulus_comm B k ψ χ]
  rw [← ht]
  apply descend_phase_candidate hd hM (-a) Q'⁻¹ (allowed_neg ha) hdeg
  intro n hn
  change (Q (n + (-a)))⁻¹ = _
  rw [htest _ (unit_translate (allowed_neg ha) hn), ratio_on_integers, ratio_on_integers,
    neg_add_cancel_right, mul_inv_rev, inv_div, ← comparisonCentre_swap, mul_comm]

theorem comparisonInverse : comparisonInverseStatement := by
  intro B k χ ψ w v x
  constructor
  · intro h
    simpa only [inv_inv] using comparison_inverse_mem h
  · exact comparison_inverse_mem

private theorem comparison_one (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    (1 : Circle) ∈ comparisonPhases B k χ χ w w := by
  rw [← (phasePolynomial_one k).2]
  refine ⟨((0 : ℤ), (1 : Path Circle)), ⟨?_, (phasePolynomial_one k).1, ?_⟩, rfl⟩
  · exact (allowed_int_iff _ _).2 (fun p _ => Int.cast_zero)
  · intro n _
    change 1 = comparisonRatio B k χ χ w w (0 : ℤ) n
    rw [ratio_on_integers, comparisonCentre_self, add_zero, div_self', mul_one]

theorem comparisonSelfSubgroup : comparisonSelfSubgroupStatement := by
  intro B k χ w
  let H : Subgroup Circle :=
    { carrier := comparisonPhases B k χ χ w w
      one_mem' := comparison_one B k χ w
      mul_mem' := fun hx hy => comparisonComposition B k χ χ χ w w w
        (fun _ _ => rfl) (fun _ _ => rfl) _ hx _ hy
      inv_mem' := comparison_inverse_mem }
  exact ⟨H, rfl, comparisonPhasesFinite B k χ χ w w⟩

theorem comparisonCoset : comparisonCosetStatement := by
  intro B k χ ψ w v h t ht
  have ht' := comparison_inverse_mem ht
  have hr : ∀ p ∉ B, LocalPairsSpec.localPhasePair ψ v p = LocalPairsSpec.localPhasePair χ w p :=
    fun p hp => (h p hp).symm
  have hχ : ∀ p ∉ B, LocalPairsSpec.localPhasePair χ w p = LocalPairsSpec.localPhasePair χ w p :=
    fun _ _ => rfl
  have hψ : ∀ p ∉ B, LocalPairsSpec.localPhasePair ψ v p = LocalPairsSpec.localPhasePair ψ v p :=
    fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · ext u
    constructor
    · intro hu
      have h₁ := comparisonComposition B k ψ χ χ v w w hr hχ _ ht' _ hu
      have h₂ := comparisonComposition B k ψ χ ψ v w v hr h _ h₁ _ ht
      rwa [show t⁻¹ * u * t = u by rw [mul_assoc, inv_mul_cancel_comm_assoc]] at h₂
    · intro hu
      have h₁ := comparisonComposition B k χ ψ ψ w v v h hψ _ ht _ hu
      have h₂ := comparisonComposition B k χ ψ χ w v w h hr _ h₁ _ ht'
      rwa [show t * u * t⁻¹ = u by rw [mul_assoc, mul_inv_cancel_comm_assoc]] at h₂
  · ext u
    constructor
    · intro hu
      refine ⟨u * t⁻¹, comparisonComposition B k χ ψ χ w v w h hr _ hu _ ht', ?_⟩
      exact mul_inv_cancel_comm_assoc t u
    · rintro ⟨z, hz, rfl⟩
      change t * z ∈ comparisonPhases B k χ ψ w v
      rw [mul_comm]
      exact comparisonComposition B k χ χ ψ w w v hχ h _ hz _ ht

end ComplexShiftLimits
