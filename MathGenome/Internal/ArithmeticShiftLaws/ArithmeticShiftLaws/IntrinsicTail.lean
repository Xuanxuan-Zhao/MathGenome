import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FiniteRank
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailDimension
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailTable
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IntrinsicTail
import Batteries.Tactic.OpenPrivate

namespace ArithmeticShiftLaws

open private tailQuotient_finiteDimensional from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailDimension

theorem intrinsicDecomposition : IntrinsicTailSpec.intrinsicDecompositionStatement := by
  classical
  intro F hF hr
  obtain ⟨_, A, _, _, _, _, V, L, hrep⟩ :=
    (finiteCoprimeRank_iff_inScalarClass F).mp hr
  obtain ⟨Q, hQ, _⟩ := exists_minimal_stablePrimeSet V
  obtain ⟨W, hW⟩ := exists_stableSubalgebra V Q hrep.1 hQ
  obtain ⟨U⟩ := exists_tailIdentification F V L Q W hW hrep hQ
  have hsub : exceptionalPrimes F ⊆ (Q : Set ℕ) := by
    intro p hp
    by_contra hpQ
    exact hp.2 (U.regular p hp.1 hpQ)
  let hfinite := Q.finite_toSet.subset hsub
  let Q₀ := hfinite.toFinset
  have h₀ : (Q₀ : Set ℕ) = exceptionalPrimes F := hfinite.coe_toFinset
  have outside (p : ℕ) (hp : IsRegularPrime F p) : p ∉ Q₀ := by
    intro hpQ
    have he : p ∈ exceptionalPrimes F :=
      h₀ ▸ (show p ∈ (Q₀ : Set ℕ) from hpQ)
    exact he.2 hp
  have hB : FiniteDimensional ℂ (RowDual F) := by
    let := tailQuotient_finiteDimensional V L Q W
    exact FiniteDimensional.of_surjective U.dualEquiv.toLinearMap U.dualEquiv.surjective
  let I : IntrinsicData F := ⟨U.algebra, tailAlgebra_regular_mul U hQ hrep.1⟩
  refine ⟨Q₀, h₀, hB, tailRank_eq_intrinsicDimension U hQ hrep hF I Q₀ h₀,
    ?_, I, ?_, ?_⟩
  · intro p
    have hp : p.val ∈ exceptionalPrimes F :=
      h₀ ▸ (show p.val ∈ (Q₀ : Set ℕ) from p.property)
    exact primeSpace_finite F p.val (ENat.lift (coprimeRank F) hr) hp.1
      (ENat.natCast_lift _ hr).ge
  · intro J
    have hJ := tailAlgebra_unique U hQ hrep.1 J
    cases J with
    | mk algebra regular_mul =>
      change algebra = U.algebra at hJ
      cases hJ
      rfl
  · let := I.toGermAlgebra.toCommRing
    obtain ⟨hmul, hpow⟩ := regularTailMap_spec F I Q₀
    refine ⟨hmul, (fun p hp ν hν => hpow p hp ν hν (outside p hp)), ?_,
      (fun S hS hQS => regularTailMap_span U hQ hrep.1 I Q₀ S h₀ hS hQS),
      regularTailMap_normal F I Q₀ h₀, existsUnique_tailTable F hF hr Q₀ h₀⟩
    intro H hOne hMul hPow
    let label : ℕ → ℕ → RowDual F := fun p ν =>
      if h : IsRegularPrime F p ∧ 0 < ν then regularLabel F p h.1 ν h.2 else 1
    change ∀ v : ℕ, 0 < v → Avoids v Q₀ → H v = primePowerProduct Q₀ label v
    refine primePowerProduct_unique Q₀ label H hOne hMul ?_
    intro p ν hp hpQ hν
    have hreg : IsRegularPrime F p := by
      by_contra hnr
      have he : p ∈ exceptionalPrimes F := ⟨hp, hnr⟩
      rw [← h₀] at he
      exact hpQ he
    simpa [label, hreg, hν] using hPow p hreg ν hν

end ArithmeticShiftLaws
