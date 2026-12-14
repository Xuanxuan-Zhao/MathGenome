import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Topology.Order.Compact

open Set

namespace LocalUniformity.Model

noncomputable section

abbrev zeroPair := ModelSpec.zeroPair
abbrev objective := ModelSpec.objective
abbrev AdmissiblePair := ModelSpec.AdmissiblePair
abbrev IsMaximizer := ModelSpec.IsMaximizer
abbrev IsChoice := ModelSpec.IsChoice
abbrev coefficient := ModelSpec.coefficient
abbrev model := ModelSpec.model
abbrev complete := ModelSpec.complete
abbrev remainder := ModelSpec.remainder

open ModelSpec (LargeScale ZeroOnPositive)

private theorem upperLog_pos {X : ℝ} (hX : LargeScale X) : 0 < modelUpperLog X := by
  have hX' : Real.exp 1 ≤ X := hX
  have hX₁ : 1 < X := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hX'
  have hL : 1 ≤ modelLog X := by
    rw [modelLog, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hX'
  have hl : 0 ≤ modelLogLog X := Real.log_nonneg hL
  have hexp : 1 ≤ Real.exp (modelLogLog X ^ 5) :=
    Real.one_le_exp (pow_nonneg hl _)
  have hupper : X ≤ modelUpper X :=
    le_mul_of_one_le_right (by positivity) hexp
  exact Real.log_pos (hX₁.trans_le hupper)

private theorem objective_continuous {f : ArithmeticSequence} (hf : OneBounded f)
    {X : ℝ} (hX : LargeScale X) (χ : ModelCharacter) :
    Continuous (objective f X χ) := by
  let a := roughCoefficients (modelCutoff X) (completeExtension f) χ.character
  have habs : LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact ModelData.rough_summable _ _ _ _
      (ModelData.completeExtension_one_bounded f hf) (by simpa using hy)
  let z : ℝ → ℂ := fun v ↦
    ((1 + (1 / modelUpperLog X : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I
  have hz : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hre (v : ℝ) : 1 < (z v).re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (upperLog_pos hX))
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  have h : LSeries.abscissaOfAbsConv a < (z v).re :=
    habs.trans_lt (by exact_mod_cast hre v)
  exact ((LSeries_hasDerivAt h).continuousAt.comp hz.continuousAt).norm

private theorem finite_characters (B : ℝ) (hB : 0 ≤ B) :
    ({χ : ModelCharacter | (χ.character.conductor : ℝ) ≤ B} : Set ModelCharacter).Finite := by
  let Level := {q : ℕ+ // (q : ℕ) ≤ Nat.floor B}
  let : Finite Level := Finite.of_injective
    (fun q : Level ↦ (⟨(q.val : ℕ), Nat.lt_succ_of_le q.prop⟩ : Fin (Nat.floor B + 1)))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Fin.val h)))
  let toSigma (χ : {χ : ModelCharacter | (χ.character.conductor : ℝ) ≤ B}) :
      Σ q : Level, DirichletCharacter ℂ (q.val : ℕ) :=
    ⟨⟨χ.val.level, (Nat.le_floor_iff hB).mpr (by
      have hχ : (χ.val.character.conductor : ℝ) ≤ B := χ.prop
      rwa [show χ.val.character.conductor = (χ.val.level : ℕ) from χ.val.primitive] at hχ)⟩, χ.val.character⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective toSigma ?_
  rintro ⟨⟨p, χ, hχ⟩, hp⟩ ⟨⟨q, ψ, hψ⟩, hq⟩ h
  have hpq : p = q := congrArg (fun x ↦ x.1.val) h
  subst q
  have hχψ : χ = ψ := eq_of_heq (Sigma.ext_iff.mp h).2
  subst ψ
  rfl

private theorem zeroPair_admissible {X : ℝ} (hX : LargeScale X) :
    AdmissiblePair X zeroPair := by
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hcut : 1 ≤ modelCutoff X := Real.one_le_exp (sq_nonneg _)
  constructor
  · have h := (Real.sqrt_le_sqrt hcut : Real.sqrt 1 ≤ Real.sqrt (modelCutoff X))
    change ((DirichletCharacter.conductor (1 : DirichletCharacter ℂ 1) : ℕ) : ℝ) ≤ _
    simpa only [DirichletCharacter.conductor_one, Nat.cast_one, Real.sqrt_one] using h
  · change |(0 : ℝ)| ≤ Real.rpow X (modelLogLog X)
    exact abs_zero.trans_le (Real.rpow_nonneg hXpos.le _)

theorem maximizer_exists : ModelSpec.maximizerExistsStatement := by
  intro f X hf _ hX _
  let C : Set ModelCharacter := {χ | (χ.character.conductor : ℝ) ≤ Real.sqrt (modelCutoff X)}
  let J : Set ℝ := Icc (-modelHeight X) (modelHeight X)
  let S : Set ℝ := ⋃ χ ∈ C, objective f X χ '' J
  have hC : C.Finite := finite_characters _ (Real.sqrt_nonneg _)
  have hS : IsCompact S :=
    hC.isCompact_biUnion fun χ _ ↦ isCompact_Icc.image (objective_continuous hf hX χ)
  have memS (a : ModelPair) (ha : AdmissiblePair X a) : objective f X a.xi a.tau ∈ S :=
    mem_iUnion₂.mpr ⟨a.xi, ha.1, ⟨a.tau, abs_le.mp ha.2, rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := hS.exists_isMaxOn ⟨_, memS zeroPair (zeroPair_admissible hX)⟩
    continuous_id.continuousOn
  rcases mem_iUnion₂.mp hm with ⟨χ, hχ, v, hv, rfl⟩
  exact ⟨⟨χ, v⟩, ⟨hχ, abs_le.mpr hv⟩, fun b hb ↦ hmax (memS b hb)⟩

theorem choice_exists : ModelSpec.choiceExistsStatement := by
  intro f X hf hm hX
  classical
  by_cases hz : ZeroOnPositive f
  · exact ⟨zeroPair, fun _ ↦ rfl, fun hn ↦ (hn hz).elim⟩
  · obtain ⟨a, ha⟩ := maximizer_exists f X hf hm hX hz
    exact ⟨a, fun h ↦ (hz h).elim, fun _ ↦ ha⟩

theorem choice_rule : ModelSpec.choiceRuleStatement := by
  classical
  let select (f : ArithmeticSequence) (X : ℝ) :=
    if h : OneBounded f ∧ CoprimeMultiplicative f ∧ LargeScale X then
      Classical.choose (choice_exists f X h.1 h.2.1 h.2.2)
    else zeroPair
  refine ⟨select, fun f X hf hm hX ↦ ?_⟩
  simpa only [select, dite_eq_left (show OneBounded f ∧ CoprimeMultiplicative f ∧ LargeScale X
    from ⟨hf, hm, hX⟩)] using Classical.choose_spec (choice_exists f X hf hm hX)

theorem zero_model : ModelSpec.zeroModelStatement := by
  intro f X a hz ha
  have hc : coefficient f X a = 0 := by simp [ModelSpec.coefficient, hz]
  refine ⟨ha.1 hz, hc, ?_, ?_, ?_⟩
  · simp [ModelSpec.model, hz]
  · simp [ModelSpec.complete, hz]
  · intro n hn
    simp [ModelSpec.remainder, hc, hz n hn]

end
end LocalUniformity.Model
