import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RecoverI
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.EqualityChain
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.JointPower
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.SelectPower
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FactorMoments
import Mathlib.MeasureTheory.Group.Integral

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.EqualityChain
open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

noncomputable section

private theorem map_probability_comp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {g : A → B} {f : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map g).map f = μ.map (f ∘ g) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hf hg

private theorem fourierMoment_haar_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    fourierMoment circleHaar a = 0 := by
  let v := Circle.exp (Real.pi / (a : ℝ))
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hv : v ^ a = Circle.exp Real.pi := by
    dsimp only [v]
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ ha']
  have hv' : (v : ℂ) ^ a = -1 := by
    rw [← Circle.coe_zpow, hv, Circle.coe_exp, Complex.exp_pi_mul_I]
  change (∫ z : Circle, (z : ℂ) ^ a ∂(circleHaar : Measure Circle)) = 0
  have : (circleHaar : Measure Circle).IsMulLeftInvariant := by
    change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  apply integral_eq_zero_of_mul_left_eq_neg (g := v)
  intro z
  rw [Circle.coe_mul, mul_zpow, hv', neg_one_mul]

private theorem representedLaw_of_residualJoining
    {X : ProcessLaw Circle} {P : ProcessLaw (Circle × Circle)} {ν : ProbabilityMeasure Circle}
    (hX : X = P.map (symbolCoding (fun p : Circle × Circle => p.1)))
    (hprod : ((EqualityChainSpec.residualRootJoining P : ProcessLaw (Circle × Circle)) :
      Measure (Path (Circle × Circle))).map
        (fun x => ((fun i => (x i).1), (fun i => (x i).2))) =
      ((iid ν : ProcessLaw Circle) : Measure (Path Circle)).prod
        (secondProcessMarginal (EqualityChainSpec.residualRootJoining P) : Measure (Path Circle))) :
    X = representedLaw (secondProcessMarginal (EqualityChainSpec.residualRootJoining P)) ν := by
  let divide := symbolCoding (fun p : Circle × Circle => (p.1 / p.2, p.2))
  let split := fun x : Path (Circle × Circle) => ((fun i => (x i).1), (fun i => (x i).2))
  have hdivide : Measurable divide :=
    measurable_symbolCoding ((measurable_fst.div measurable_snd).prodMk measurable_snd)
  have hsplit : Measurable split :=
    (measurable_symbolCoding measurable_fst).prodMk (measurable_symbolCoding measurable_snd)
  have hcomp : ((multiplyPaths ∘ Prod.swap) ∘ split) ∘ divide =
      symbolCoding (fun p : Circle × Circle => p.1) := by
    funext x i
    change (x i).2 * ((x i).1 / (x i).2) = (x i).1
    rw [mul_comm, div_mul_cancel]
  apply ProbabilityMeasure.toMeasure_injective
  rw [hX, ProbabilityMeasure.toMeasure_map, ← hcomp]
  rw [← Measure.map_map ((measurable_multiplyPaths.comp measurable_swap).comp hsplit) hdivide,
    ← Measure.map_map (measurable_multiplyPaths.comp measurable_swap) hsplit,
    ← Measure.map_map measurable_multiplyPaths measurable_swap]
  change Measure.map multiplyPaths (Measure.map Prod.swap
    (Measure.map split (↑(EqualityChainSpec.residualRootJoining P)))) = _
  rw [hprod, Measure.prod_swap]
  rfl

private theorem exists_uniformPowerApproximation_subsequence
    (hzero : EqualityChainSpec.noPowerEqualityChainStatement)
    (hpos : EqualityChainSpec.positiveEqualityChainStatement)
    {α : ℝ} (hα : ArcSpec.IsArcLength α) (hB : ArithmeticEntropyCriterion α)
    {f : Phase} {N : ℕ → ℕ+} {X : ProcessLaw Circle}
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) N X)
    {H : Finset ℤ} {a : ℤ → ℤ} (hm : processMoment X H a ≠ 0)
    {i : ℤ} (hi : i ∈ H) (hai : a i ≠ 0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ UniformPowerApproximation f (N ∘ s) (a i) := by
  obtain ⟨data, _⟩ := exists_powerData f N hX.1
  cases data with
  | noPower hnone =>
    obtain ⟨_, hfirst, _, _, _, _, _, heq⟩ :=
      hzero α hα hnone id strictMono_id X hX
    obtain ⟨_, _, hnoise, _⟩ := heq (hB f N hX.1 (.noPower hnone))
    rw [hfirst] at hnoise
    exact (hm (by
      rw [hnoise, processMoment_iid]
      exact Finset.prod_eq_zero hi (fourierMoment_haar_of_ne_zero hai))).elim
  | positive d =>
    obtain ⟨t, L, ht, hL, hkeep, _⟩ :=
      exists_jointPower_subsequence d id strictMono_id hX.1
    have hL0 : processMarginal 0 L = X :=
      hkeep 0 X ⟨hX.1.comp d.approximation.strictMono_subsequence.tendsto_atTop,
        hX.2.comp d.approximation.strictMono_subsequence.tendsto_atTop⟩
    let P := L.map (symbolCoding fun x => (x 0, rootSection d.power (x 1)))
    let ν := liftLaw d.power (marginal 0 (processMarginal 2 L))
    obtain ⟨_, _, _, _, _, _, _, heq⟩ := hpos α hα hX.1 d t ht L hL
    obtain ⟨_, _, _, hprod⟩ := heq (hB f N hX.1 (.positive d))
    have hXP : X = P.map (symbolCoding (fun p : Circle × Circle => p.1)) := by
      have hroot : Measurable (fun x : Fin 3 → Circle =>
          (x 0, rootSection d.power (x 1))) :=
        (measurable_pi_apply 0).prodMk
          ((measurable_rootSection d.power).comp (measurable_pi_apply 1))
      calc
        X = processMarginal 0 L := hL0.symm
        _ = P.map (symbolCoding (fun p : Circle × Circle => p.1)) :=
          (map_probability_comp L (measurable_symbolCoding measurable_fst)
            (measurable_symbolCoding hroot)).symm
    have hrep : X = representedLaw
        (secondProcessMarginal (EqualityChainSpec.residualRootJoining P)) ν :=
      representedLaw_of_residualJoining hXP hprod
    have hdvd : ((d.power : ℕ) : ℤ) ∣ a i := by
      by_contra hn
      apply hm (processMoment_eq_zero_of_fourierMoment_eq_zero hrep hi ?_)
      simp [ν, fourierMoment_liftLaw, hn]
    exact ⟨d.approximation.subsequence, d.approximation.strictMono_subsequence,
      uniformPowerApproximation_of_dvd d (a i) hdvd⟩

theorem recoverI_conditional
    (hzero : EqualityChainSpec.noPowerEqualityChainStatement)
    (hpos : EqualityChainSpec.positiveEqualityChainStatement) :
    RecoverISpec.recoverIStatement := by
  intro α hα hB f N X hX H a ha hm i hi
  change UniformPowerApproximation f N (a i)
  classical
  by_contra h
  let good (C : ℝ) (j : ℕ) :=
    ∃ (χ : LocalUniformity.ModelCharacter) (t : ℝ),
      (χ.character.conductor : ℝ) ≤ C ∧ TwistBounds (f ^ a i) (N j) χ t C
  have hbad (k J : ℕ) : ∃ j ≥ J, ¬ good ((k : ℝ) + 1) j := by
    by_contra! hall
    apply h (uniformPowerApproximation_of_eventually f N (a i) ?_)
    exact ⟨(k : ℝ) + 1, J, by positivity, hall⟩
  choose b hb hbg using hbad
  let s : ℕ → ℕ := fun k => Nat.rec (b 0 0) (fun j p => b (j + 1) (p + 1)) k
  have hs : StrictMono s :=
    strictMono_nat_of_lt_succ fun j => hb (j + 1) (s j + 1)
  have hsg (k : ℕ) : ¬ good ((k : ℝ) + 1) (s k) := by
    cases k with
    | zero => exact hbg 0 0
    | succ k => exact hbg (k + 1) (s k + 1)
  have hsub : IsShiftLimitAlong (fun _ => f.circleExtend) (N ∘ s) X :=
    ⟨hX.1.comp hs.tendsto_atTop, hX.2.comp hs.tendsto_atTop⟩
  obtain ⟨t, ht, C, _, hC⟩ :=
    exists_uniformPowerApproximation_subsequence hzero hpos hα hB hsub hm hi (ha i hi)
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have hCt : C ≤ (t k : ℝ) + 1 := by
    have hkt : (k : ℝ) ≤ (t k : ℝ) := by exact_mod_cast ht.id_le k
    linarith
  obtain ⟨χ, u, hχ, hheight, hdist⟩ := hC k
  have hN : (1 : ℝ) ≤ (N (s (t k)) : ℝ) := by exact_mod_cast (N (s (t k))).pos
  exact hsg (t k) ⟨χ, u, hχ.trans hCt,
    hheight.trans (Real.rpow_le_rpow_of_exponent_le hN hCt), hdist.trans hCt⟩

end

end ShiftLimits

theorem _root_.«ShiftLimits».«recoverI» : _root_.«ShiftLimits».«RecoverISpec».«recoverIStatement» :=
  @_root_.«ShiftLimits».«recoverI_conditional» (@_root_.«ShiftLimits».«noPowerEqualityChain») (@_root_.«ShiftLimits».«positiveEqualityChain»)
