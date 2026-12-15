import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Topology.Order.Compact

open Filter
open scoped BigOperators ComplexConjugate Topology

namespace OrdinaryV89

noncomputable section

namespace CharacterDefs

abbrev characterSequence := @OrdinaryV89.characterSequence
abbrev characterTwist := @OrdinaryV89.characterTwist
abbrev pretentiousDistanceSq := OrdinaryV89.pretentiousDistanceSq
abbrev frequencyBox := OrdinaryV89.frequencyBox
abbrev minimumDistanceSq := @OrdinaryV89.minimumDistanceSq
abbrev twistedPrefixAverage := @OrdinaryV89.twistedPrefixAverage
abbrev maximumTwistedPrefixNorm := @OrdinaryV89.maximumTwistedPrefixNorm
abbrev DAtHeight := OrdinaryV89.DAtHeight
abbrev D := OrdinaryV89.D
abbrev T := OrdinaryV89.T

end CharacterDefs

theorem characterSequence_eq_zero : CharacterDefsSpec.characterSequenceEqZeroStatement := by
  intro q _ χ n hn
  exact χ.map_nonunit hn

theorem characterSequence_norm_of_isUnit :
    CharacterDefsSpec.characterSequenceNormOfIsUnitStatement := by
  intro q _ χ n hn
  change ‖χ (n : ZMod q)‖ = 1
  rw [← hn.unit_spec]
  exact χ.unit_norm_eq_one hn.unit

theorem characterSequence_mod_one : CharacterDefsSpec.characterSequenceModOneStatement := by
  intro χ n
  change χ (n : ZMod 1) = 1
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one]

theorem conjugate_characterTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) :
    star (characterTwist χ t n) =
      star (characterSequence χ n) * LocalUniformity.archimedeanTwist (-t) n := by
  change conj (characterSequence χ n * Complex.exp _) = conj (characterSequence χ n) * _
  rw [map_mul, ← Complex.exp_conj]
  simp only [LocalUniformity.archimedeanTwist, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

theorem pretentiousDistanceSq_twist {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pretentiousDistanceSq b (characterTwist χ t) X =
      ∑ p ∈ LocalUniformity.primesUpTo X,
        (1 - (b p * star (characterSequence χ p) *
          LocalUniformity.archimedeanTwist (-t) p).re) / (p : ℝ) := by
  simp only [LocalUniformity.pretentiousDistanceSq, LocalUniformity.conjugate,
    conjugate_characterTwist, mul_assoc]

theorem twistedPrefixNorm_eq : CharacterDefsSpec.twistedPrefixNormStatement := by
  intro q _ b χ v X hX
  simp only [twistedPrefixAverage, prefixAverage, conjugate_characterTwist, mul_assoc]
  rw [norm_div, Complex.norm_of_nonneg hX.le, div_eq_inv_mul, one_div]

theorem mem_frequencyBox : CharacterDefsSpec.memFrequencyBoxStatement := by
  intro A X t
  exact abs_le.symm

private theorem frequencyBox_nonempty (A X : ℝ) (hX : 0 ≤ X) :
    (frequencyBox A X).Nonempty := by
  refine ⟨0, (mem_frequencyBox A X 0).2 ?_⟩
  simpa only [abs_zero] using Real.rpow_nonneg hX A

private theorem continuous_archimedeanTwist (n : ℕ) :
    Continuous (fun t : ℝ => LocalUniformity.archimedeanTwist t n) := by
  unfold LocalUniformity.archimedeanTwist
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)

private theorem continuous_distanceSq {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (X : ℝ) :
    Continuous (fun t => pretentiousDistanceSq b (characterTwist χ t) X) := by
  simp only [pretentiousDistanceSq_twist]
  refine continuous_finsetSum _ fun p _ => ?_
  have hphase := (continuous_archimedeanTwist p).comp continuous_neg
  exact (continuous_const.sub (Complex.continuous_re.comp
    (continuous_const.mul hphase))).div_const _

private theorem continuous_twistedPrefixNorm {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (X : ℝ) :
    Continuous (fun v => ‖twistedPrefixAverage b χ v X‖) := by
  simp only [twistedPrefixAverage, prefixAverage, conjugate_characterTwist, ← mul_assoc]
  refine ((continuous_finsetSum _ fun n _ => ?_).div_const (X : ℂ)).norm
  exact continuous_const.mul ((continuous_archimedeanTwist n).comp continuous_neg)

theorem minimumDistanceSq_attained : CharacterDefsSpec.minimumDistanceSqAttainedStatement := by
  intro q _ b χ A X hX
  let f : ℝ → ℝ := fun t => pretentiousDistanceSq b (characterTwist χ t) X
  have hcompact : IsCompact (frequencyBox A X) := isCompact_Icc
  obtain ⟨t, ht, hmin⟩ := hcompact.exists_isMinOn
    (frequencyBox_nonempty A X hX) (continuous_distanceSq b χ X).continuousOn
  have hleast : IsLeast (f '' frequencyBox A X) (f t) := by
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmin hu
  change IsLeast (f '' frequencyBox A X) (sInf (f '' frequencyBox A X))
  rwa [hleast.csInf_eq]

theorem maximumTwistedPrefixNorm_attained :
    CharacterDefsSpec.maximumTwistedPrefixNormAttainedStatement := by
  intro q _ b χ A X hX
  let f : ℝ → ℝ := fun v => ‖twistedPrefixAverage b χ v X‖
  have hcompact : IsCompact (frequencyBox A X) := isCompact_Icc
  obtain ⟨v, hv, hmax⟩ := hcompact.exists_isMaxOn
    (frequencyBox_nonempty A X hX) (continuous_twistedPrefixNorm b χ X).continuousOn
  have hgreatest : IsGreatest (f '' frequencyBox A X) (f v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmax hu
  change IsGreatest (f '' frequencyBox A X) (sSup (f '' frequencyBox A X))
  rwa [hgreatest.csSup_eq]

theorem dAtHeight_iff_uniform : CharacterDefsSpec.dAtHeightIffUniformStatement := by
  intro A b
  have hX : ∀ᶠ X : ℝ in atTop, 0 ≤ X := eventually_ge_atTop 0
  constructor
  · intro h q _ χ M
    filter_upwards [hX, tendsto_atTop.mp (h q χ) M] with X hX hM t ht
    exact hM.trans ((minimumDistanceSq_attained b χ A X hX).2
      ⟨t, (mem_frequencyBox A X t).2 ht, rfl⟩)
  · intro h q _ χ
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [hX, h q χ M] with X hX hM
    obtain ⟨t, ht, heq⟩ := (minimumDistanceSq_attained b χ A X hX).1
    rw [← heq]
    exact hM t ((mem_frequencyBox A X t).1 ht)

theorem t_iff_uniform : CharacterDefsSpec.tIffUniformStatement := by
  intro b
  have hX : ∀ᶠ X : ℝ in atTop, 0 ≤ X := eventually_ge_atTop 0
  constructor
  · intro h A hA q _ χ ε hε
    filter_upwards [hX, (tendsto_order.mp (h A hA q χ)).2 ε hε] with X hX hmax v hv
    exact ((maximumTwistedPrefixNorm_attained b χ A X hX).2
      ⟨v, (mem_frequencyBox A X v).2 hv, rfl⟩).trans_lt hmax
  · intro h A hA q _ χ
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [hX] with X hX
      obtain ⟨v, _, heq⟩ := (maximumTwistedPrefixNorm_attained b χ A X hX).1
      rw [← heq]
      exact ha.trans_le (norm_nonneg _)
    · intro ε hε
      filter_upwards [hX, h A hA q χ ε hε] with X hX hsmall
      obtain ⟨v, hv, heq⟩ := (maximumTwistedPrefixNorm_attained b χ A X hX).1
      rw [← heq]
      exact hsmall v ((mem_frequencyBox A X v).1 hv)

end
end OrdinaryV89
