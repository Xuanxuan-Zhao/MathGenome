import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RankCriterion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FiniteRank
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.IntrinsicTail
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailMinimum
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FiniteMinimum
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankOne

namespace ArithmeticShiftLaws

theorem coprimeRankCriterion : RankCriterionSpec.coprimeRankCriterionStatement := by
  intro F hF
  refine ⟨finiteCoprimeRank_iff_finiteMinimumDimension F, ?_, ?_⟩
  · intro hr
    obtain ⟨hpos, hdr, hrm⟩ := coprimeRank_dimension_bounds F hF
    obtain ⟨Q, hQ, hB, hd, hE, I, hI, hmul, hpow, _, hspan, hnormal, htable⟩ :=
      intrinsicDecomposition F hF hr
    have hempty : Q = ∅ ↔ exceptionalPrimes F = ∅ := by
      constructor
      · rintro rfl
        simpa using hQ.symm
      · intro he
        apply Finset.coe_injective
        simpa [he] using hQ
    refine ⟨hpos, hdr, hrm, Q, hQ, hB, hd, hE, I, hI, hmul, hpow, hspan, hnormal,
      (minimumDimension_eq_tailRank_iff F hF hr).trans hempty.symm, ?_, ?_⟩
    · intro he
      have hExceptional := hempty.mp he
      subst Q
      refine ⟨⟨hmul, ?_⟩, ?_⟩
      · intro n hn
        have h := hnormal 1 n Nat.one_pos
          (fun _ hp hp1 => (hp.not_dvd_one hp1).elim) hn
          (fun p hp => (Finset.notMem_empty p hp).elim)
        change F n = regularTailMap F I ∅ n (row F 1)
        rw [one_mul] at h
        exact h
      · exact minimalRepresentation_equiv_intrinsic F hF hr hExceptional I
    · obtain ⟨T, hT, hUnique⟩ := htable
      obtain ⟨k, hk, hlower, hupper, hleast⟩ := finiteMinimum F hF hr I Q T hQ hT
      refine ⟨T, hT, hUnique, k, hk, hlower, hupper, hleast, ?_⟩
      intro β ε
      obtain ⟨j, hj, hjleast⟩ := finiteMinimumByEquations F hF hr I Q T hQ hT β ε
      have hjk : j = k := ENat.natCast_inj.mp (hj.trans hk.symm)
      simpa only [hjk] using hjleast
  · intro hr
    obtain ⟨S, hS, hm⟩ := minimumDimension_eq_of_coprimeRank_one F hF hr
    refine ⟨S, ?_, hm.trans (add_comm _ _)⟩
    intro p
    rw [hS]
    change (p.Prime ∧ PrimeSpacesSpec.primeSlice F p 0 = 0) ↔ _
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · intro h n hn hpn
      have hv := congrFun h (⟨⟨n, hn⟩, hpn⟩ : PrimeSpacesSpec.PrimeSliceIndex p)
      simpa [PrimeSpacesSpec.primeSlice] using hv
    · intro h
      funext n
      simpa [PrimeSpacesSpec.primeSlice] using h (n.val : ℕ) n.val.pos n.property

end ArithmeticShiftLaws
