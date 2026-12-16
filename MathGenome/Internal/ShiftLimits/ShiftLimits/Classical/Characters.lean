import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Characters
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLastLayer

namespace ShiftLimits.Classical.Characters

open CharactersSpec
open OrdinaryV89

universe u v

theorem characterValues : CharacterValues := by
  intro q _ χ
  exact ⟨χ.unit_norm_eq_one, fun _ hx => χ.map_nonunit hx⟩

theorem unitsReduction : UnitsReduction := ApConductor.unitsReduction

theorem characterDescent : CharacterDescent.{u, v} := ApConductor.characterDescent

theorem factorsThroughIffKernel : FactorsThroughIffKernel :=
  ApConductor.factorsThroughIffKernel

theorem primePowerFactors : PrimePowerFactors := ApConductor.primePowerFactors

theorem conductorFromLocalExponents : ConductorFromLocalExponents :=
  ApConductor.conductorFromLocalExponents

theorem primitiveLocalFactors : PrimitiveLocalFactors := by
  intro q _ χ hχ ψ hψ
  obtain ⟨θ, hθ, _⟩ := LocalUniformity.Chars.primePowerFactors q χ
  obtain ⟨φ, _, hφ⟩ := primePowerFactors q χ
  have h : ψ = θ := (hφ ψ hψ).trans (hφ θ hθ.1).symm
  exact h.symm ▸ hθ.2.2 hχ

theorem primitiveInducing : PrimitiveInducing := ApConductor.primitiveInducing

theorem primitivePairsOfAgreement : PrimitivePairsOfAgreement :=
  ApConductor.primitivePairsOfAgreement

theorem levelOne : LevelOne := ApConductor.levelOne

theorem distinctZeroExtensions : DistinctZeroExtensions := by
  refine ⟨1, 2, 2, one_dvd _, dvd_refl _, by decide, 1, 1, ?_, 2, ?_⟩
  · intro x
    rw [MulChar.one_apply_coe, MulChar.one_apply_coe]
  · change (1 : DirichletCharacter ℂ 1) (2 : ZMod 1) ≠
      (1 : DirichletCharacter ℂ 2) (2 : ZMod 2)
    rw [levelOne.2.1 _ |>.2, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2,
      MulChar.map_zero]
    exact one_ne_zero

theorem totient : Totient := ApConductor.totient

theorem primitiveIffLastLayer : PrimitiveIffLastLayer := ApLastLayer.primitiveIffLastLayer

theorem principalUnitAddition : PrincipalUnitAddition := by
  intro p e a ha he x y hx hy
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hx' : ((p ^ a : ℕ) : ZMod (p ^ e)) ∣ (x : ZMod (p ^ e)) :=
    ⟨(k : ZMod (p ^ e)), by rw [hk, Int.cast_mul, Int.cast_natCast]⟩
  have hy' : ((p ^ a : ℕ) : ZMod (p ^ e)) ∣ (y : ZMod (p ^ e)) :=
    ⟨(l : ZMod (p ^ e)), by rw [hl, Int.cast_mul, Int.cast_natCast]⟩
  simpa only [Int.cast_add] using ApLastLayer.principalUnitAddition ha he _ _ hx' hy'

theorem primitivePrincipalUnitPhase : PrimitivePrincipalUnitPhase :=
  ApLastLayer.primitivePrincipalUnitPhase

end ShiftLimits.Classical.Characters
