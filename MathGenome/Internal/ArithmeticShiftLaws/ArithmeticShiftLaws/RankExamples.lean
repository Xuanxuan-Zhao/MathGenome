import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankBound
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DivisibilityMinimum
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RankExamples

namespace ArithmeticShiftLaws

theorem exists_rankOne_with_primePowerValues :
    RankExamplesSpec.exists_rankOne_with_primePowerValuesStatement := by
  intro p hp values
  let label (q k : ℕ) : ℂ := if q = p then values k else 1
  let F := primePowerProduct ∅ label
  obtain ⟨hF, hlabel⟩ := primePowerProduct_spec ∅ label
  have hrep : IsRepresentation F F (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
    ⟨hF, fun _ _ => rfl⟩
  have hnonzero : ∃ n : ℕ, 0 < n ∧ F n ≠ 0 :=
    ⟨1, Nat.one_pos, hF.1.trans_ne one_ne_zero⟩
  have hrank : coprimeRank F = 1 := by
    apply le_antisymm
    · simpa only [CommSemiring.finrank_self, Nat.cast_one] using
        coprimeRank_le_of_representation hrep
    · exact one_le_restrictedCoprimeRank hnonzero (Q := ∅) (by simp [CoreSpec.IsPrimeSet])
  refine ⟨F, hF, hrank, fun k hk => ?_⟩
  simpa [label] using hlabel p k hp (Finset.notMem_empty p) hk

theorem prime_divisibility_rank_restrictions :
    RankExamplesSpec.prime_divisibility_rank_restrictionsStatement := by
  intro p hp
  let F := divisibilityIndicator p
  change (∃ n : ℕ, 0 < n ∧ F n ≠ 0) ∧ restrictedCoprimeRank F {p} = 1 ∧ _
  have hnonzero : ∃ n : ℕ, 0 < n ∧ F n ≠ 0 :=
    ⟨p, hp.pos, by simp [F, divisibilityIndicator, DivisibilityMinimumSpec.divisibilityIndicator]⟩
  have hQ : IsPrimeSet {p} := by simpa [CoreSpec.IsPrimeSet] using hp
  refine ⟨hnonzero, le_antisymm ?_ (one_le_restrictedCoprimeRank hnonzero hQ), ?_⟩
  · have hrank : coprimeRank F = 1 := divisibilityIndicator_rank p hp.pos
    rw [← hrank]
    unfold restrictedCoprimeRank CoreSpec.restrictedCoprimeRank
    refine iSup_le fun m => iSup_le fun n => iSup_le fun a => iSup_le fun b =>
      iSup_le fun hab => ?_
    exact rectangle_rank_le_restrictedCoprimeRank F ∅ a b hab.1
      (fun _ => by simp [CoreSpec.Avoids])
  · intro m n a b _ ha hb
    ext i j
    have hndvd : ¬ p ∣ (a i : ℕ) * (b j : ℕ) := by
      intro hd
      exact (hp.dvd_mul.mp hd).elim (ha i p (Finset.mem_singleton_self p))
        (hb j p (Finset.mem_singleton_self p))
    change DivisibilityMinimumSpec.divisibilityIndicator p ((a i : ℕ) * (b j : ℕ)) = 0
    simp [DivisibilityMinimumSpec.divisibilityIndicator, hndvd]

end ArithmeticShiftLaws
