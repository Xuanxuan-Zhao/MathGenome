import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApConductor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chars
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open DirichletCharacter

open private coprimeFactorsOfProd from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chars
open private changeLevel_apply_unit from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chars

namespace OrdinaryV89.ApConductor

open ApConductorSpec

universe u v

theorem characterDescent : CharacterDescent.{u, v} := by
  intro G H _ _ f hf χ
  constructor
  · intro h
    have hker : f.ker ≤ χ.ker := fun x hx => h x hx
    let ψ := MonoidHom.liftOfSurjective f hf ⟨χ, hker⟩
    have hψ : ψ.comp f = χ := MonoidHom.liftOfRightInverse_comp ..
    refine ⟨ψ, hψ, fun θ hθ => ?_⟩
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact DFunLike.congr_fun (hθ.trans hψ.symm) x
  · rintro ⟨ψ, hψ, _⟩ x hx
    rw [← hψ, MonoidHom.comp_apply, hx, map_one]

theorem unitsReduction : UnitsReduction := by
  intro d q _ h
  exact ZMod.unitsMap_surjective h

theorem factorsThroughIffKernel : FactorsThroughIffKernel := by
  intro d q _ h χ
  rw [factorsThrough_iff_ker_unitsMap h]
  change (∀ ⦃x⦄, ZMod.unitsMap h x = 1 → χ.toUnitHom x = 1) ↔ _
  constructor
  · intro hk x hx
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using
      congrArg (fun u : ℂˣ => (u : ℂ)) (hk hx)
  · intro hk x hx
    apply Units.ext
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using hk x hx

theorem primePowerFactors : PrimePowerFactors := by
  intro q _ χ
  exact coprimeFactorsOfProd
    (fun p : q.primeFactors => (p : ℕ) ^ q.factorization p)
    (fun p => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)
    (Nat.pairwise_coprime_pow_primeFactors_factorization (n := q))
    q (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne q)) χ
    (fun p => Nat.ordProj_dvd q p)

private theorem leastInducingExponent {p e : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ e)) :
    ∃ b : ℕ, IsLeast {a : ℕ | a ≤ e ∧ χ.FactorsThrough (p ^ a)} b ∧
      χ.conductor = p ^ b := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨b, hbe, hb⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
  refine ⟨b, ⟨⟨hbe, hb ▸ χ.factorsThrough_conductor⟩, ?_⟩, hb⟩
  intro a ha
  have hdiv : p ^ b ∣ p ^ a := hb ▸ χ.conductor_dvd_of_mem_conductorSet ha.2
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdiv

theorem conductorFromLocalExponents : ConductorFromLocalExponents := by
  intro q _ χ ψ hψ
  obtain ⟨θ, ⟨hθ, hcond, _⟩, _⟩ := LocalUniformity.Chars.primePowerFactors q χ
  obtain ⟨φ, _, hφ⟩ := primePowerFactors q χ
  have heq := (hφ ψ hψ).trans (hφ θ hθ).symm
  subst θ
  choose b hb using fun p : q.primeFactors =>
    leastInducingExponent (Nat.prime_of_mem_primeFactors p.2) (ψ p)
  have hprod : χ.conductor = ∏ p : q.primeFactors, (p : ℕ) ^ b p :=
    hcond.trans (Finset.prod_congr rfl fun p _ => (hb p).2)
  refine ⟨b, hb, hprod, hprod ▸ χ.factorsThrough_conductor, ?_⟩
  intro d hd
  rw [← hprod]
  exact χ.mem_conductorSet_iff_conductor_dvd hd

theorem primitiveInducing : PrimitiveInducing := by
  intro q _ χ
  refine ⟨χ.conductor_ne_zero, χ.primitiveCharacter_isPrimitive,
    χ.changeLevel_primitiveCharacter, ?_⟩
  refine ⟨⟨χ.conductor, χ.primitiveCharacter⟩, ⟨χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩, ?_⟩
  rintro ⟨d, ψ⟩ ⟨h, hprim, hind⟩
  have hd : d = χ.conductor := hprim.symm.trans
    ((ψ.conductor_changeLevel h).symm.trans (congrArg conductor hind))
  subst d
  exact congrArg (Sigma.mk χ.conductor)
    (changeLevel_injective h (hind.trans χ.changeLevel_primitiveCharacter.symm))

theorem induction : Induction := LocalUniformity.Chars.induction

theorem inductionTrans : InductionTrans := LocalUniformity.Chars.inductionTrans

theorem primitivePairsOfAgreement : PrimitivePairsOfAgreement := by
  intro d e q _ hd he χ ψ hagree
  let η := changeLevel hd χ
  have heq : changeLevel he ψ = η := by
    apply MulChar.ext
    intro x
    change changeLevel he ψ (x : ZMod q) = changeLevel hd χ (x : ZMod q)
    rw [changeLevel_apply_unit, changeLevel_apply_unit]
    exact (hagree x).symm
  obtain ⟨_, _, _, ⟨pair, _, huniq⟩⟩ := primitiveInducing q η
  have hχ := huniq ⟨χ.conductor, χ.primitiveCharacter⟩
    ⟨χ.conductor_dvd_level.trans hd, χ.primitiveCharacter_isPrimitive, by
      exact (χ.primitiveCharacter.changeLevel_trans χ.conductor_dvd_level hd).trans
        (congrArg (changeLevel hd) χ.changeLevel_primitiveCharacter)⟩
  have hψ := huniq ⟨ψ.conductor, ψ.primitiveCharacter⟩
    ⟨ψ.conductor_dvd_level.trans he, ψ.primitiveCharacter_isPrimitive, by
      exact (ψ.primitiveCharacter.changeLevel_trans ψ.conductor_dvd_level he).trans
        ((congrArg (changeLevel he) ψ.changeLevel_primitiveCharacter).trans heq)⟩
  exact hχ.trans hψ.symm

theorem levelOne : LevelOne := by
  refine ⟨fun u => Units.ext (Subsingleton.elim _ _), LocalUniformity.Chars.levelOne, ?_⟩
  intro f
  have : IsEmpty ((1 : ℕ).primeFactors : Type) :=
    ⟨fun p => by simpa using p.property⟩
  exact Finset.prod_of_isEmpty Finset.univ

theorem totient : Totient := LocalUniformity.Chars.totient

end OrdinaryV89.ApConductor
