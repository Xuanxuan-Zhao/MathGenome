import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedZeroCoordinates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimitiveParts
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section
open ResidueSpec (ModelCharacter)
open ShiftSpec (Path Phase)
open TopCoordinatesSpec (topCoefficient binomialPhase)
open PrimitiveParts (primitiveLocalFactors primitiveInjectiveOnLastKernel)
open CosetTestSpec (residuePrimeCharacter)
open private selfModulusEq from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RawCoordinates
open private comparisonCRT badCharacter phaseRelated_iff allowed_difference
  badCoordinate_eq_of_same from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses
open private unit_iff_prime_reductions from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset

set_option backward.isDefEq.respectTransparency false

/-- Every nonzero residue modulo a prime power has a multiple in the last
nonzero additive layer, with the specified generator of that layer. -/
private theorem lastLayerMultiple {p e : ℕ} (hp : p.Prime) (a : ZMod (p ^ e))
    (ha : a ≠ 0) : ∃ b : ZMod (p ^ e), b * a = ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) := by
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨j, hj, hg⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right a.val (p ^ e))
  have hj' : j < e := by
    refine lt_of_le_of_ne hj fun h => ha ?_
    have hd : p ^ e ∣ a.val := by
      rw [h] at hg
      exact (congrArg (fun n : ℕ => n ∣ a.val) hg).mp (Nat.gcd_dvd_left _ _)
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact hd
  have hdiv : p ^ j ∣ p ^ (e - 1) := Nat.pow_dvd_pow _ (by omega)
  obtain ⟨c, hc⟩ := hdiv
  refine ⟨(c : ZMod (p ^ e)) * a⁻¹, ?_⟩
  rw [mul_assoc, mul_comm a⁻¹ a, ZMod.mul_inv_eq_gcd, hg, hc, Nat.cast_mul, mul_comm]

private theorem localPrimitive (χ : ModelCharacter)
    (p : (χ.level : ℕ).primeFactors) :
    (LocalPairsSpec.conductorPrimeCharacter χ p).IsPrimitive := by
  let : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  apply primitiveLocalFactors (χ.level : ℕ) χ.character
    (LocalPairsSpec.conductorPrimeCharacter χ) _ χ.primitive p
  intro u
  apply Units.ext
  push_cast
  exact conductorPrimeCharacterProduct χ u

private theorem lastLayerCharacter {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (ψ : DirichletCharacter ℂ (p ^ e)) (hψ : ψ.IsPrimitive) :
    IsUnit (1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e))) ∧
      ψ (1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e))) ≠ 1 := by
  have hd : p ^ (e - 1) ∣ p ^ e := Nat.pow_dvd_pow _ (by omega)
  let d : ZMod (p ^ e) := (p ^ (e - 1) : ℕ)
  have hunit : IsUnit (1 + d) := by
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)]
    intro h
    have h' := dvd_pow_self p (by omega : e - 1 ≠ 0)
    exact hp.not_dvd_one (((Nat.dvd_add_iff_left h').2 h))
  refine ⟨hunit, ?_⟩
  intro hv
  let u := hunit.unit
  have hu : (u : ZMod (p ^ e)) = 1 + d := hunit.unit_spec
  have huk : u ∈ (ZMod.unitsMap hd).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change ZMod.castHom hd (ZMod (p ^ (e - 1))) (u : ZMod (p ^ e)) = 1
    rw [hu, map_add, map_one]
    dsimp only [d]
    rw [map_natCast, ZMod.natCast_self, add_zero]
  let K := (ZMod.unitsMap hd).ker
  let v : K := ⟨u, huk⟩
  have hv' : ψ.toUnitHom v.val = ψ.toUnitHom (1 : K).val := by
    apply Units.ext
    simpa [v, hu, d] using hv
  have h1 := primitiveInjectiveOnLastKernel hp he ψ hψ hd hv'
  have hco := congrArg (fun t : K => ((t.val : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) h1
  change (u : ZMod (p ^ e)) = 1 at hco
  have hz : d = 0 := by simpa [hu] using hco
  have hh := (ZMod.natCast_eq_zero_iff _ _).1 hz
  exact (by omega : ¬ e ≤ e - 1) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hh)

private theorem comparisonCRT_apply {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (z : BadResidueCoordinates B χ.level) (i : liveModulusPrimes B k χ.level) :
    comparisonCRT (B := B) k χ (selfComparisonResidue k χ z) i =
      z ⟨i.val, ((memLiveModulusPrimes B k χ.level i.val).1 i.prop).1⟩ := by
  simp [comparisonCRT, selfComparisonResidue, RawCoordinatesSpec.selfComparisonResidue,
    RawCoordinatesSpec.liveCoordinateResidue]

private theorem comparisonCRT_conductor {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (i : liveModulusPrimes B k χ.level)
    (x : ZMod (comparisonModulus B k χ χ : ℕ)) :
    (ZMod.cast x : ZMod (i.val.val ^ (χ.level : ℕ).factorization i.val.val)) =
      ZMod.cast (comparisonCRT (B := B) k χ x i) := by
  let e := (χ.level : ℕ).factorization i.val.val
  let m := i.val.val ^ badPrimeExponent χ.level i.val
  let L := comparisonModulus B k χ χ
  have hd : i.val.val ^ e ∣ m := Nat.pow_dvd_pow _ (le_max_right _ _)
  have hm : m ∣ (L : ℕ) := by
    change m ∣ (comparisonModulus B k χ χ : ℕ)
    rw [← selfModulusEq B k χ]
    exact Finset.dvd_prod_of_mem (fun p => p.val ^ badPrimeExponent χ.level p) i.prop
  let ev := Pi.evalRingHom
    (fun i : liveModulusPrimes B k χ.level => ZMod (i.val.val ^ badPrimeExponent χ.level i.val)) i
  exact DFunLike.congr_fun
    (RingHom.ext_zmod (ZMod.castHom (hd.trans hm) _) ((ZMod.castHom hd _).comp
      (ev.comp (comparisonCRT (B := B) k χ).toRingHom))) x

private theorem badCharacter_period {B : Set Nat.Primes} {χ : ModelCharacter}
    {z z' : BadResidueCoordinates B χ.level} {w : Phase} {P : Path Circle}
    (hr : phaseCoordinatesRelated 0 χ w z z' P P) :
    ∀ t : ZMod (comparisonModulus B 0 χ χ : ℕ),
      badCharacter χ (1 + t * (selfComparisonResidue 0 χ z' - selfComparisonResidue 0 χ z)) =
        badCharacter χ (1 : ZMod (comparisonModulus B 0 χ χ : ℕ)) := by
  let L := comparisonModulus B 0 χ χ
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  let a := selfComparisonResidue 0 χ z' - selfComparisonResidue 0 χ z
  have ha (p : Nat.Primes) (hp : p.val ∣ (L : ℕ)) :
      (ZMod.castHom hp (ZMod p.val)) a = 0 := allowed_difference (k := 0) hr.1 p hp
  have hperiod (x : ZMod (L : ℕ)) (hx : IsUnit x) :
      badCharacter χ (x + a) = badCharacter χ x := by
    obtain ⟨h, hh⟩ := ZMod.intCast_surjective (x - selfComparisonResidue 0 χ z)
    have he : selfComparisonResidue 0 χ z + (h : ZMod (L : ℕ)) = x := by
      rw [hh]; abel
    have he' : selfComparisonResidue 0 χ z' + (h : ZMod (L : ℕ)) = x + a := by
      rw [hh]
      dsimp [a]
      abel
    have hh' := (phaseRelated_iff.1 hr).2 h (he.symm ▸ hx)
    rw [he, he'] at hh'
    exact mul_left_cancel hh'.symm
  have hu (n : ℕ) : IsUnit (1 + (n : ZMod (L : ℕ)) * a) := by
    obtain ⟨h, hh⟩ := ZMod.intCast_surjective (1 + (n : ZMod (L : ℕ)) * a)
    rw [← hh, unit_iff_prime_reductions]
    intro p hp
    rw [← map_intCast (ZMod.castHom hp (ZMod p.val)) h]
    rw [hh, map_add, map_mul, ha, mul_zero, add_zero, map_one]
    let : Fact p.val.Prime := ⟨p.prop⟩
    exact one_ne_zero
  intro t
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective t
  change badCharacter χ (1 + (n : ZMod (L : ℕ)) * a) = badCharacter χ (1 : ZMod (L : ℕ))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hperiod _ (hu n), ih]


private theorem degreeZeroBadCoordinates {B : Set Nat.Primes} {χ : ModelCharacter}
    {w : Phase} {z z' : BadResidueCoordinates B χ.level} {P : Path Circle}
    (hr : phaseCoordinatesRelated 0 χ w z z' P P) : z = z' := by
  classical
  funext p
  by_cases hp : p.val ∈ liveModulusPrimes B 0 χ.level
  · let E := comparisonCRT (B := B) 0 χ
    let a := selfComparisonResidue 0 χ z' - selfComparisonResidue 0 χ z
    let i : liveModulusPrimes B 0 χ.level := ⟨p.val, hp⟩
    let e := (χ.level : ℕ).factorization p.val.val
    let f := badPrimeExponent χ.level p.val
    by_cases hf : f = 1
    · have hn : p.val.val ^ f = p.val.val := by rw [hf, pow_one]
      have hd : p.val.val ∣ p.val.val ^ f := dvd_pow_self _ (by omega)
      have hc : ZMod.castHom hd (ZMod p.val.val) =
          (ZMod.ringEquivCongr hn).toRingHom := RingHom.ext_zmod _ _
      apply (ZMod.ringEquivCongr hn).injective
      exact (DFunLike.congr_fun hc (z p)).symm.trans ((hr.1 p).trans (DFunLike.congr_fun hc (z' p)))
    have he : 2 ≤ e := by
      change max 1 e ≠ 1 at hf
      omega
    have hfe : f = e := max_eq_right (by omega)
    have hi : p.val.val ∈ (χ.level : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨p.val.prop,
        Nat.dvd_of_factorization_pos (by omega : e ≠ 0), χ.level.ne_zero⟩
    have hEa : E a i = z' p - z p := by
      change E (selfComparisonResidue 0 χ z' - selfComparisonResidue 0 χ z) i = _
      rw [map_sub, Pi.sub_apply, comparisonCRT_apply, comparisonCRT_apply]
    by_contra hne
    obtain ⟨b, hb⟩ := lastLayerMultiple p.val.prop (E a i)
      (by rw [hEa]; exact sub_ne_zero.mpr (Ne.symm hne))
    let v : (j : liveModulusPrimes B 0 χ.level) →
        ZMod (j.val.val ^ badPrimeExponent χ.level j.val) := Pi.single i b
    let t := E.symm v
    let x := 1 + t * a
    have hx : E x = 1 + v * E a := by
      simp only [x, t, map_add, map_one, map_mul, RingEquiv.apply_symm_apply]
    have hxi : E x i = 1 + ((p.val.val ^ (f - 1) : ℕ) : ZMod (p.val.val ^ f)) := by
      rw [hx]
      change 1 + v i * E a i = _
      rw [show v i = b by simp [v], hb]
    have hxj (j : liveModulusPrimes B 0 χ.level) (hj : j ≠ i) : E x j = E 1 j := by
      rw [hx, map_one]
      change 1 + v j * E a j = 1
      rw [show v j = 0 by simp [v, Pi.single_eq_of_ne hj], zero_mul, add_zero]
    have hcast : (ZMod.cast x : ZMod (p.val.val ^ e)) =
        1 + ((p.val.val ^ (e - 1) : ℕ) : ZMod (p.val.val ^ e)) := by
      rw [comparisonCRT_conductor 0 χ i x, hxi]
      change (ZMod.castHom (Nat.pow_dvd_pow _ (show e ≤ f from le_max_right _ _)) _) _ = _
      rw [map_add, map_one, map_natCast, hfe]
    have hcast1 : (ZMod.cast (1 : ZMod (comparisonModulus B 0 χ χ : ℕ)) :
        ZMod (p.val.val ^ e)) = 1 := by
      rw [comparisonCRT_conductor 0 χ i, map_one]
      change (ZMod.castHom (Nat.pow_dvd_pow _ (show e ≤ f from le_max_right _ _)) _) 1 = _
      exact map_one _
    have hcancel : residuePrimeCharacter χ p.val x = residuePrimeCharacter χ p.val
        (1 : ZMod (comparisonModulus B 0 χ χ : ℕ)) := by
      have hprod := badCharacter_period hr t
      change badCharacter χ x = badCharacter χ (1 : ZMod (comparisonModulus B 0 χ χ : ℕ)) at hprod
      have hlcm : χ.level.lcm χ.level = χ.level := Subtype.ext (Nat.lcm_self _)
      unfold badCharacter at hprod
      simp only [hlcm] at hprod
      have hothers : ∏ q ∈ (liveModulusPrimes B 0 χ.level).erase p.val,
          residuePrimeCharacter χ q x =
          ∏ q ∈ (liveModulusPrimes B 0 χ.level).erase p.val,
            residuePrimeCharacter χ q (1 : ZMod (comparisonModulus B 0 χ χ : ℕ)) := by
        apply Finset.prod_congr rfl
        intro q hq
        obtain ⟨hne', hq'⟩ := Finset.mem_erase.mp hq
        let j : liveModulusPrimes B 0 χ.level := ⟨q, hq'⟩
        have hcast' : (ZMod.cast x : ZMod (q.val ^ (χ.level : ℕ).factorization q.val)) =
            ZMod.cast (1 : ZMod (comparisonModulus B 0 χ χ : ℕ)) := by
          rw [comparisonCRT_conductor 0 χ j x, comparisonCRT_conductor 0 χ j 1,
            hxj j (fun h => hne' (congrArg Subtype.val h))]
        change CosetTestSpec.residuePrimeCharacter χ q x =
          CosetTestSpec.residuePrimeCharacter χ q (1 : ZMod (comparisonModulus B 0 χ χ : ℕ))
        by_cases hq'' : q.val ∈ (χ.level : ℕ).primeFactors <;>
          simp [CosetTestSpec.residuePrimeCharacter, hq'', hcast']
      rw [← Finset.prod_erase_mul _ _ hp, ← Finset.prod_erase_mul
        (f := fun q => residuePrimeCharacter χ q
          (1 : ZMod (comparisonModulus B 0 χ χ : ℕ))) _ hp, hothers] at hprod
      exact mul_left_cancel hprod
    obtain ⟨hu, hψ⟩ := lastLayerCharacter p.val.prop he
      (LocalPairsSpec.conductorPrimeCharacter χ ⟨p.val.val, hi⟩) (localPrimitive χ _)
    apply hψ
    have h := congrArg (fun c : Circle => (c : ℂ)) hcancel
    simp only [CosetTestSpec.residuePrimeCharacter, dite_eq_left hi, hcast, hcast1,
      dite_eq_left hu, dite_eq_left isUnit_one] at h
    simpa only [map_one] using h
  · exact badCoordinate_eq_of_same (k := 0) hr.1 hp

private theorem degreeZeroPhase {B : Set Nat.Primes} {k : ℕ} (hk : k = 0)
    {χ : ModelCharacter} {w : Phase} {z z' : BadResidueCoordinates B χ.level}
    {A A' : Fin (k + 1) → Circle} (ht : topCoefficient A = topCoefficient A')
    (h : phaseCoordinatesRelated k χ w z z' (binomialPhase A) (binomialPhase A')) :
    z = z' ∧ A = A' := by
  subst k
  have hA : A = A' := by
    funext j
    have hj : j = Fin.last 0 := by
      apply Fin.ext
      change j.val = 0
      have := j.isLt
      omega
    rw [hj]
    exact ht
  subst A'
  exact ⟨degreeZeroBadCoordinates h, rfl⟩

theorem fixedZeroCoordinates : FixedZeroCoordinatesSpec.fixedZeroCoordinatesStatement := by
  intro B a phase hk C C' ht hr
  cases phase with
  | haar => exact hr
  | fixed r χ w t η =>
    have h := degreeZeroPhase rfl (Option.some.inj ht) hr.2
    exact Prod.ext (Prod.ext hr.1 h.1) h.2
  | moving r χ w d β ρ =>
    have h := degreeZeroPhase hk (Option.some.inj ht) hr.2
    exact Prod.ext (Prod.ext hr.1 h.1) h.2

end
end ComplexShiftLimits
