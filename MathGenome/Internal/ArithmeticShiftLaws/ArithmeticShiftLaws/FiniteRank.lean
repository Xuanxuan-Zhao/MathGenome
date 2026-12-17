import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FiniteRank
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankBound
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CommutingFamily
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FiniteCoordinates

namespace ArithmeticShiftLaws

private theorem exists_positive_representation_of_finite_rank
    {F : ℕ → ℂ} (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0)
    (hr : coprimeRank F < ⊤) :
    ∃ k : ℕ, 0 < k ∧ HasRepresentationOfDimension F k := by
  let r := ENat.lift (coprimeRank F) hr
  have hr' : coprimeRank F = (r : ℕ∞) := (ENat.natCast_lift _ hr).symm
  obtain ⟨Q, W, hQ, hcomm, T, forms, hone, hmul, hforms⟩ :=
    exists_commuting_family hF hr'
  let : CommRing W := { W.toRing with mul_comm := hcomm }
  obtain ⟨k, hk, _, hrep⟩ :=
    finiteExceptionalCoordinates F r Q W hF hr'.le hQ T forms hone hmul hforms
  exact ⟨k, hk, hrep⟩

theorem finiteCoprimeRank_iff_finiteMinimumDimension :
    FiniteRankSpec.finiteCoprimeRankIffFiniteMinimumDimension := by
  intro F
  constructor
  · intro hr
    by_cases hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0
    · obtain ⟨k, hk, hrep⟩ := exists_positive_representation_of_finite_rank hF hr
      have hmin : minimumDimension F ≤ (k : ℕ∞) :=
        iInf_le_of_le k (iInf_le _ ⟨hk, hrep⟩)
      exact hmin.trans_lt (ENat.natCast_lt_top k)
    · have hzero : EqOnPositive F 0 := by
        intro n hn
        by_contra hne
        exact hF ⟨n, hn, hne⟩
      change minimumDimension F < ⊤
      rw [minimumDimension_eq_one_of_eqOnPositive hzero]
      exact ENat.natCast_lt_top 1
  · exact (coprimeRank_le_minimumDimension F).trans_lt

theorem finiteCoprimeRank_iff_inScalarClass :
    FiniteRankSpec.finiteCoprimeRankIffInScalarClass := by
  intro F
  constructor
  · intro hr
    obtain ⟨k, _, hrep, _⟩ :=
      minimumDimension_attained F ((finiteCoprimeRank_iff_finiteMinimumDimension F).mp hr)
    exact ⟨k, hrep⟩
  · rintro ⟨k, A, _, _, _, hdim, V, L, hrep⟩
    -- The rank bound also applies to a zero-dimensional presentation.
    exact (coprimeRank_le_of_representation hrep).trans_lt (ENat.natCast_lt_top _)

theorem coprimeRank_dimension_bounds : FiniteRankSpec.coprimeRankDimensionBounds := by
  intro F hF
  exact ⟨one_le_tailRank hF, tailRank_le_coprimeRank F, coprimeRank_le_minimumDimension F⟩

end ArithmeticShiftLaws
