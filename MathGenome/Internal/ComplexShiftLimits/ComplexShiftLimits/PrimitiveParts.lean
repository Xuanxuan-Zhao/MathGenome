import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimitiveParts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLastLayer
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

open scoped BigOperators
open DirichletCharacter
open OrdinaryV89

namespace ComplexShiftLimits.PrimitiveParts

open PrimitivePartsSpec

theorem unitsReduction : UnitsReduction := ApConductor.unitsReduction

private theorem crt_values_iff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p)) :
    (∀ x : (ZMod q)ˣ, χ.toUnitHom x =
      ∏ p : q.primeFactors, (ψ p).toUnitHom (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) ↔
    (∀ x : (ZMod q)ˣ, χ (x : ZMod q) =
      ∏ p : q.primeFactors, ψ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) := by
  simp only [← Units.val_inj (α := ℂ), Units.coe_prod, MulChar.coe_toUnitHom]

theorem primePowerFactors : PrimePowerFactors := by
  intro q _ χ
  simpa only [crt_values_iff] using ApConductor.primePowerFactors q χ

theorem conductorFromLocalExponents : ConductorFromLocalExponents :=
  ApConductor.conductorFromLocalExponents

theorem primitiveInducing : PrimitiveInducing := ApConductor.primitiveInducing

theorem primitiveLocalFactors : PrimitiveLocalFactors := by
  intro q _ χ ψ hψ hχ p
  obtain ⟨b, hb, hprod, -⟩ :=
    conductorFromLocalExponents q χ ψ ((crt_values_iff χ ψ).mp hψ)
  have hle (r : q.primeFactors) : (r : ℕ) ^ b r ≤ (r : ℕ) ^ q.factorization r :=
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors r.2).pos (hb r).1.1.1
  have heq : (∏ r : q.primeFactors, (r : ℕ) ^ b r) =
      ∏ r : q.primeFactors, (r : ℕ) ^ q.factorization r :=
    hprod.symm.trans (hχ.trans (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne q)))
  rw [isPrimitive_def, (hb p).2]
  by_contra hne
  have hlt := Finset.prod_lt_prod₀
    (s := (Finset.univ : Finset q.primeFactors))
    (fun r _ => pow_pos (Nat.prime_of_mem_primeFactors r.2).pos (b r))
    (fun r _ => hle r)
    ⟨p, Finset.mem_univ _, lt_of_le_of_ne (hle p) hne⟩
  exact (ne_of_lt hlt) heq

theorem leastExponentZero : LeastExponentZero := by
  intro p e hp χ b hb
  constructor
  · rintro rfl
    exact (factorsThrough_one_iff χ).mp (by simpa using hb.1.2)
  · intro h
    have hz : 0 ∈ {a : ℕ | a ≤ e ∧ χ.FactorsThrough (p ^ a)} :=
      ⟨Nat.zero_le _, by simpa using (factorsThrough_one_iff χ).mpr h⟩
    exact Nat.eq_zero_of_le_zero (hb.2 hz)

theorem levelOne : LevelOne := ApConductor.levelOne

theorem primitivePairsOfAgreement : PrimitivePairsOfAgreement :=
  ApConductor.primitivePairsOfAgreement

noncomputable abbrev primitiveModel := @PrimitivePartsSpec.primitiveModel

noncomputable abbrev completeCharacter := @PrimitivePartsSpec.completeCharacter

set_option backward.isDefEq.respectTransparency false in
theorem completeCharacterPrime : CompleteCharacterPrime := by
  intro q χ p hp
  unfold PrimitivePartsSpec.completeCharacter
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ p hp]
  constructor
  · intro h
    rw [dite_eq_left ⟨hp, h⟩]
  · intro h
    rw [dite_eq_right (fun h' => h'.2 h)]

theorem completeModelCharacter : CompleteModelCharacter := by
  intro χ
  rfl

private theorem reduce_prime_unit {d q p : ℕ} (h : d ∣ q) (hp : p.Prime) (hn : ¬ p ∣ q) :
    (↑(ZMod.unitsMap h (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hn))) : ZMod d) =
      (p : ZMod d) := by
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast h]

theorem primitiveExtensionAgreement : PrimitiveExtensionAgreement := by
  intro q _ χ p hp hn
  rw [← completeModelCharacter]
  apply Subtype.ext
  rw [(completeCharacterPrime χ hp).1 hn,
    (completeCharacterPrime (primitiveModel χ).character hp).1
      (fun hd => hn (hd.trans χ.conductor_dvd_level))]
  have heq := χ.changeLevel_primitiveCharacter
  let u := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hn)
  have hu := DFunLike.congr_fun heq (u : ZMod q)
  rw [changeLevel_eq_cast_of_dvd, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast χ.conductor_dvd_level] at hu
  exact hu.symm

theorem primitiveProduct : PrimitiveProduct := by
  classical
  intro ι _ q _ d hd χ m
  let f : (ZMod q)ˣ →* ℂˣ :=
    ∏ i, ((χ i).toUnitHom.comp (ZMod.unitsMap (hd i))) ^ m i
  let η : DirichletCharacter ℂ q := MulChar.ofUnitHom f
  let ξ := primitiveModel η
  let hξdvd : (ξ.level : ℕ) ∣ q := η.conductor_dvd_level
  have hξ : changeLevel hξdvd ξ.character = η :=
    η.changeLevel_primitiveCharacter
  have hu (x : (ZMod q)ˣ) :
      ξ.character.toUnitHom (ZMod.unitsMap hξdvd x) =
        ∏ i, (χ i).toUnitHom (ZMod.unitsMap (hd i) x) ^ m i := by
    have h := congrArg (fun ζ : DirichletCharacter ℂ q => ζ.toUnitHom x) hξ
    change (changeLevel hξdvd ξ.character).toUnitHom x = η.toUnitHom x at h
    rw [changeLevel_toUnitHom, MonoidHom.comp_apply] at h
    simpa [η, f, MonoidHom.prod_apply] using h
  refine ⟨ξ, hξdvd, hu, ?_⟩
  intro p hp hn
  have h := congrArg (fun u : ℂˣ => (u : ℂ))
    (hu (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hn)))
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, MulChar.coe_toUnitHom,
    reduce_prime_unit _ hp hn] at h
  rw [← completeModelCharacter]
  apply Subtype.ext
  change (completeCharacter ξ.character p : ℂ) = Circle.coeHom (∏ i, completeCharacter (χ i) p ^ m i)
  rw [(completeCharacterPrime ξ.character hp).1 (fun hh => hn (hh.trans hξdvd)),
    map_prod, h]
  congr 1
  ext i
  rw [map_zpow]
  exact congrArg (fun z : ℂ => z ^ m i)
    ((completeCharacterPrime (χ i) hp).1 (fun hh => hn (hh.trans (hd i)))).symm

theorem primitiveIffLastLayer : PrimitiveIffLastLayer := ApLastLayer.primitiveIffLastLayer

theorem lastKernelCard : LastKernelCard := by
  intro p e hp he h
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc := Subgroup.card_ker_mul_card_of_surjective (f := ZMod.unitsMap h) (unitsReduction h)
  rw [Nat.card_eq_fintype_card (α := (ZMod (p ^ e))ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (p ^ (e - 1)))ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hc
  apply Nat.mul_right_cancel (Nat.totient_pos.mpr (pow_pos hp.pos _))
  rw [hc, Nat.totient_prime_pow hp (by omega : 0 < e),
    Nat.totient_prime_pow hp (by omega : 0 < e - 1)]
  have he' : e - 1 = (e - 1 - 1) + 1 := by omega
  nth_rewrite 1 [he']
  rw [pow_succ']
  ac_rfl

theorem primitiveInjectiveOnLastKernel : PrimitiveInjectiveOnLastKernel := by
  intro p e hp he χ hχ h
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let K := (ZMod.unitsMap h).ker
  let f : K →* ℂˣ := χ.toUnitHom.comp K.subtype
  change Function.Injective f
  apply (MonoidHom.ker_eq_bot_iff f).mp
  have hcard : Nat.card K = p := lastKernelCard hp he h
  have hd := Subgroup.card_dvd_of_le (show f.ker ≤ ⊤ from le_top)
  rw [Subgroup.card_top, hcard] at hd
  rcases (Nat.dvd_prime hp).mp hd with hone | hfull
  · exact Subgroup.card_eq_one.mp hone
  · have htop : f.ker = ⊤ := Subgroup.eq_top_of_card_eq f.ker (hfull.trans hcard.symm)
    have hf : χ.FactorsThrough (p ^ (e - 1)) :=
      (ApConductor.factorsThroughIffKernel h χ).mpr fun u hu => by
        have hfu : f ⟨u, hu⟩ = 1 := by
          change (⟨u, hu⟩ : K) ∈ f.ker
          rw [htop]
          exact Subgroup.mem_top _
        simpa only [f, MonoidHom.comp_apply, Subgroup.subtype_apply,
          MulChar.coe_toUnitHom, Units.val_one] using congrArg (fun z : ℂˣ => (z : ℂ)) hfu
    have hdiv := χ.conductor_dvd_of_mem_conductorSet hf
    rw [(isPrimitive_def χ).mp hχ] at hdiv
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdiv
    omega

end ComplexShiftLimits.PrimitiveParts
