import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FitEquivalence
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FitEquations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FiniteCoordinates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankBound
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.IntrinsicTail
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FiniteMinimum

open scoped BigOperators

namespace ArithmeticShiftLaws

private theorem minimumDimension_le_of_hasRepresentation {F : ℕ → ℂ} {k : ℕ}
    (hk : 0 < k) (hrep : HasRepresentationOfDimension F k) :
    minimumDimension F ≤ (k : ℕ∞) :=
  iInf_le_of_le k (iInf_le _ ⟨hk, hrep⟩)

private theorem minimumDimension_intrinsic_upper {F : ℕ → ℂ}
    (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0) (hr : coprimeRank F < ⊤)
    {Q : Finset ℕ} (hQ : (Q : Set ℕ) = exceptionalPrimes F) :
    minimumDimension F ≤
      tailRank F * (↑(∏ p ∈ Q, Module.finrank ℂ (PrimeSpace F p)) : ℕ∞) := by
  classical
  obtain ⟨Q₀, hQ₀, hB, hdim, _, I, _, hmul, _, _, _, hnormal, _⟩ :=
    intrinsicDecomposition F hF hr
  have heq : Q = Q₀ := Finset.coe_injective (hQ.trans hQ₀.symm)
  subst Q
  let := I.toGermAlgebra.toCommRing
  let := I.toGermAlgebra.toAlgebra
  let forms (s : ℕ) : RowDual F →ₗ[ℂ] ℂ :=
    if hs : 0 < s then Module.Dual.eval ℂ (rowSpace F) (row F ⟨s, hs⟩) else 0
  have hprime : IsPrimeSet Q₀ := by
    intro p hp
    have he : p ∈ GermsSpec.exceptionalPrimes F := by
      rw [← hQ₀]
      exact hp
    exact he.1
  obtain ⟨k, hk, hbound, hrep⟩ :=
    finiteExceptionalCoordinates F (ENat.lift (coprimeRank F) hr) Q₀ (RowDual F)
      hF (ENat.natCast_lift _ hr).ge hprime (regularTailMap F I Q₀) forms
      hmul.1 (fun m n hm hn _ _ hc => hmul.2 m n hm hn hc)
      (fun s v hs hv hS hV => by
        simpa [forms, hs] using hnormal s v hs hS hv hV)
  change tailRank F = _ at hdim
  rw [hdim, ← ENat.natCast_mul]
  exact (minimumDimension_le_of_hasRepresentation hk hrep).trans
    (ENat.natCast_le_natCast.mpr hbound)

theorem finiteMinimum : FiniteMinimumSpec.finiteMinimumStatement := by
  intro F hF hr I Q T hQ hT
  have hu := minimumDimension_intrinsic_upper hF hr hQ
  obtain ⟨Q₀, _, _, hdim, _, _⟩ := intrinsicDecomposition F hF hr
  change tailRank F = _ at hdim
  have hfinite : minimumDimension F < ⊤ := by
    apply lt_of_le_of_lt hu
    rw [hdim, ← ENat.natCast_mul]
    exact ENat.natCast_lt_top _
  obtain ⟨k, _, hrep, hk⟩ := minimumDimension_attained F hfinite
  refine ⟨k, hk, hk ▸ ?_, hk ▸ ?_, ?_, ?_⟩
  · exact coprimeRank_le_minimumDimension F
  · exact hu
  · obtain ⟨A, _, _, _, hd, V, L, hV⟩ := hrep
    obtain ⟨S, _⟩ := fitSystem_of_representation F I Q T hQ hT V L hV
    exact ⟨A, ‹CommRing A›, ‹Algebra ℂ A›, ‹FiniteDimensional ℂ A›, ⟨S⟩, hd⟩
  · rintro m ⟨A, _, _, _, ⟨S⟩, hd⟩
    obtain ⟨V, hV, _⟩ := representation_of_fitSystem F I Q T hQ hT S
    have hrA := coprimeRank_le_of_representation hV
    rw [hd] at hrA
    have hm : 0 < m := by
      have hOne := (one_le_tailRank hF).trans ((tailRank_le_coprimeRank F).trans hrA)
      exact ENat.natCast_le_natCast.mp hOne
    have hmrep : HasRepresentationOfDimension F m :=
      ⟨A, ‹CommRing A›, ‹Algebra ℂ A›, ‹FiniteDimensional ℂ A›, hd, V, S.L, hV⟩
    exact ENat.natCast_le_natCast.mp (hk.le.trans (minimumDimension_le_of_hasRepresentation hm hmrep))

theorem finiteMinimumByEquations : FiniteMinimumSpec.finiteMinimumByEquationsStatement := by
  intro F hF hr I Q T hQ hT β ε
  obtain ⟨k, hk, hlower, hupper, hleast⟩ := finiteMinimum F hF hr I Q T hQ hT
  obtain ⟨Q₀, _, _, hdim, _, _⟩ := intrinsicDecomposition F hF hr
  refine ⟨k, hk, ?_, ?_⟩
  · obtain ⟨A, _, _, _, ⟨S⟩, hd⟩ := hleast.1
    have hkpos : 0 < k :=
      ENat.natCast_le_natCast.mp
        ((one_le_tailRank hF).trans ((tailRank_le_coprimeRank F).trans hlower))
    let : Nontrivial A := Module.nontrivial_of_finrank_pos (hd ▸ hkpos)
    have hspos : 0 < Module.finrank ℂ S.subalgebra := Module.finrank_pos
    have hsle : Module.finrank ℂ S.subalgebra ≤ k :=
      hd ▸ S.subalgebra.toSubmodule.finrank_le
    let d := k - 1
    let s := Module.finrank ℂ S.subalgebra - 1
    have hkd : k = d + 1 := by dsimp [d]; omega
    have hss : Module.finrank ℂ S.subalgebra = s + 1 := by dsimp [s]; omega
    have h : s ≤ d := by omega
    rw [hdim, ← ENat.natCast_mul] at hupper
    have hbound := ENat.natCast_le_natCast.mp hupper
    refine ⟨d, Finset.mem_range.mpr (by omega), hkd, hlower, s,
      Finset.mem_range.mpr (Nat.lt_succ_of_le h), h, ?_⟩
    exact (fitSystem_iff_fitEquations I T h β ε).mp
      ⟨A, ‹CommRing A›, ‹Algebra ℂ A›, ‹FiniteDimensional ℂ A›, S, hd.trans hkd, hss⟩
  · rintro m ⟨d, _, hm, _, s, _, h, hz⟩
    obtain ⟨A, _, _, _, S, hd, _⟩ := (fitSystem_iff_fitEquations I T h β ε).mpr hz
    exact hleast.2 ⟨A, ‹CommRing A›, ‹Algebra ℂ A›, ‹FiniteDimensional ℂ A›,
      ⟨S⟩, hd.trans hm.symm⟩

end ArithmeticShiftLaws
