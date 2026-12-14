import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace LocalUniformity

/-! The exports use the canonical definitions from the shared Specs. -/

namespace Base

noncomputable section

abbrev zeroExtend := LocalUniformity.zeroExtend
abbrev restrictToNat := LocalUniformity.restrictToNat
abbrev additivePhase := LocalUniformity.additivePhase
abbrev archimedeanTwist := LocalUniformity.archimedeanTwist
abbrev conjugate := LocalUniformity.conjugate
abbrev initialSegment := LocalUniformity.initialSegment
abbrev finiteAverage := @LocalUniformity.finiteAverage
abbrev weightedAverage := @LocalUniformity.weightedAverage
abbrev IsProbabilityWeight := @LocalUniformity.IsProbabilityWeight
abbrev intervalPoints := ShortInterval.points
abbrev intervalIntegers := ShortInterval.integers
abbrev intervalDivide := ShortInterval.divide
abbrev intervalAverage := @ShortInterval.average
abbrev OneBounded := LocalUniformity.OneBounded
abbrev OneBoundedOnIntegers := LocalUniformity.OneBoundedOnIntegers
abbrev CoprimeMultiplicative := LocalUniformity.CoprimeMultiplicative
abbrev CompletelyMultiplicative := LocalUniformity.CompletelyMultiplicative
abbrev BoundedPeriodic := LocalUniformity.BoundedPeriodic
abbrev characterSequence := @LocalUniformity.characterSequence
abbrev characterTwist := @LocalUniformity.characterTwist
abbrev primesUpTo := LocalUniformity.primesUpTo
abbrev pretentiousDistanceSq := LocalUniformity.pretentiousDistanceSq
abbrev pretentiousDistance := LocalUniformity.pretentiousDistance
abbrev LogAdmissible := LocalUniformity.LogAdmissible
abbrev logWindow := LocalUniformity.logWindow
abbrev logAverage := LocalUniformity.logAverage
abbrev liouville := LocalUniformity.liouville
abbrev moebius := LocalUniformity.moebius
abbrev ShortAdmissible := LocalUniformity.ShortAdmissible
abbrev UniformlyVanishesOn := @LocalUniformity.UniformlyVanishesOn

end
end Base

theorem mem_integers : BaseSpec.memIntegersStatement := by
  intro J n
  simp only [ShortInterval.integers, ShortInterval.points, Finset.mem_Ioc, Set.mem_Ioc,
    Int.floor_lt, Int.le_floor]

theorem mem_divide : BaseSpec.memDivideStatement := by
  intro J d x hd
  simp only [ShortInterval.divide, ShortInterval.points, Set.mem_Ioc]
  rw [← add_div, div_lt_iff₀ hd, le_div_iff₀ hd]

theorem unweighted_average : BaseSpec.unweightedAverageStatement := by
  intro J a
  simp [ShortInterval.average]

theorem restrict_zeroExtend : BaseSpec.restrictZeroExtendStatement := by
  intro f n hn
  simp [restrictToNat, zeroExtend, hn]

theorem mem_primesUpTo : BaseSpec.memPrimesUpToStatement := by
  intro X p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpX⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hpX⟩
  · rintro ⟨hp, hpX⟩
    exact ⟨⟨hp.pos, Nat.le_floor hpX⟩, hp⟩

theorem mem_logWindow : BaseSpec.memLogWindowStatement := by
  intro X ω n
  simp only [logWindow, Finset.mem_Icc, max_le_iff, Nat.ceil_le]
  constructor
  · rintro ⟨⟨hn, hleft⟩, hright⟩
    exact ⟨hn, hleft, (Nat.le_floor_iff' (Nat.ne_of_gt hn)).mp hright⟩
  · rintro ⟨hn, hleft, hright⟩
    exact ⟨⟨hn, hleft⟩, Nat.le_floor hright⟩

theorem pretentiousDistanceSq_nonneg (f g : ArithmeticSequence) (X : ℝ)
    (hf : OneBounded f) (hg : OneBounded g) :
    0 ≤ pretentiousDistanceSq f g X := by
  unfold pretentiousDistanceSq
  refine Finset.sum_nonneg fun p hp => ?_
  have hp' := ((mem_primesUpTo X p).mp hp).1
  have hnorm : (f p * conjugate (g p)).re ≤ 1 := calc
    _ ≤ ‖f p * conjugate (g p)‖ := Complex.re_le_norm _
    _ = ‖f p‖ * ‖g p‖ := by simp [conjugate]
    _ ≤ 1 * ‖g p‖ := mul_le_mul_of_nonneg_right (hf p hp'.pos) (norm_nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using hg p hp'.pos
  exact div_nonneg (sub_nonneg.mpr hnorm) (Nat.cast_nonneg p)

theorem pretentiousDistance_sq : BaseSpec.distanceSquareStatement := by
  intro f g X hf hg
  exact Real.sq_sqrt (pretentiousDistanceSq_nonneg f g X hf hg)

theorem characterSequence_eq_zero : BaseSpec.characterZeroStatement := by
  intro q _ χ n hn
  exact χ.map_nonunit hn

theorem characterSequence_mod_one : BaseSpec.modOneStatement := by
  intro χ n
  have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [characterSequence, hn, map_one]

theorem liouville_eq_parity : BaseSpec.liouvilleParityStatement := by
  intro n hn
  change (ArithmeticFunction.liouville n : ℂ) = _
  rw [ArithmeticFunction.liouville_apply (Nat.ne_of_gt hn)]
  simp

end LocalUniformity
