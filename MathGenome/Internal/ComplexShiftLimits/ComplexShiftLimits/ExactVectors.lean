import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactVectors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace ComplexShiftLimits

noncomputable section

abbrev phaseWord := ExactVectorSpec.phaseWord
abbrev ExactVectors.wordCharacter := @ExactVectorSpec.wordCharacter
abbrev exactResidueWord := ExactVectorSpec.exactResidueWord

open private primitiveCombination eval from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
open private trivialCharacter trivialCharacter_star
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
open private primesThroughTendsto memPrimesThrough from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

private theorem circle_exp_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    Circle.exp (∑ i ∈ s, a i) = ∏ i ∈ s, Circle.exp (a i) :=
  map_sum Circle.expHom a s

private theorem principal_exp (w : Phase) (p : Nat.Primes) :
    Circle.exp (principalAngle w p) = w p.val :=
  Circle.exp_arg _

private theorem squareSummableCombination {ι : Type} [Fintype ι]
    (w : ι → Phase) (m : ι → ℤ) (hw : ∀ i, AdmissiblePhase (w i)) :
    SquareSummablePrimeWeights (fun p => ∑ i, (m i : ℝ) * principalAngle (w i) p) := by
  let C : ℝ := ∑ i, (m i : ℝ) ^ 2
  have hs : Summable (fun p : Nat.Primes => ∑ i, principalAngle (w i) p ^ 2 / (p.val : ℝ)) :=
    summable_sum (fun i _ => hw i)
  apply (hs.mul_left C).of_nonneg_of_le (fun _ => by positivity)
  intro p
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  simp only [← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (sum_mul_sq_le_sq_mul_sq univ (fun i => (m i : ℝ)) (fun i => principalAngle (w i) p))
    hp.le

theorem centreCorrection : ExactVectorSpec.centreCorrectionStatement := by
  classical
  intro ι _ χ w m hw
  obtain ⟨q, ξ, hq, hξ⟩ := primitiveCombination χ m
  let F := ∏ i, (characterStar (χ i) * w i) ^ m i
  let u := F / characterStar ξ
  let a (p : Nat.Primes) : ℝ := ∑ i, (m i : ℝ) * principalAngle (w i) p
  let d (p : Nat.Primes) : ℝ := principalAngle u p - a p
  let e (p : Nat.Primes) : ℝ := a p ^ 2 / (p.val : ℝ)
  have he : Summable e := squareSummableCombination w m hw
  have hu : ∀ p : Nat.Primes, q < p.val → u p.val = Circle.exp (a p) := by
    intro p hp
    have hn : ¬ p.val ∣ q := fun h => (not_le_of_gt hp) (Nat.le_of_dvd hq h)
    change eval p.val (F / characterStar ξ) = _
    rw [map_div]
    simp only [F, map_prod, map_zpow, map_mul, mul_zpow, prod_mul_distrib]
    change (∏ i, characterStar (χ i) p.val ^ m i) * (∏ i, w i p.val ^ m i) /
      characterStar ξ p.val = _
    rw [hξ p.val p.property hn, mul_comm, mul_div_cancel_right]
    · simp only [a, circle_exp_sum, Circle.exp_intCast_mul, principal_exp]
  have hangle (p : Nat.Primes) : |principalAngle u p| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hsmall (p : Nat.Primes) (hp : q < p.val) (ha : |a p| < Real.pi) :
      principalAngle u p = a p := by
    change Complex.arg (u p.val : ℂ) = _
    rw [hu p hp]
    exact Circle.arg_exp (abs_lt.mp ha).1 (abs_lt.mp ha).2.le
  -- The finitely many primes up to the conductor product do not affect the tail bounds.
  have hlarge : ∀ᶠ p : Nat.Primes in cofinite, q < p.val := by
    have ht : ∀ᶠ p : Nat.Primes in cofinite, p ∉ primesThrough q :=
      eventually_cofinite.mpr (by
        convert (primesThrough q).finite_toSet using 1
        ext p
        simp)
    apply ht.mono
    intro p hp
    change p ∉ primesThrough q at hp
    exact lt_of_not_ge (fun h => hp ((memPrimesThrough p q).2 h))
  have hadm : AdmissiblePhase u := by
    apply he.of_norm_bounded_eventually
    filter_upwards [hlarge] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq_abs, ← sq_abs (a p)]
    apply sq_le_sq.mpr
    rw [abs_abs, abs_abs]
    change |principalAngle u p| ≤ |a p|
    by_cases ha : |a p| < Real.pi
    · rw [hsmall p hp ha]
    · exact (hangle p).trans (le_of_not_gt ha)
  have hsupport : Summable (({p | d p ≠ 0} : Set Nat.Primes).indicator
      (fun p => (p.val : ℝ)⁻¹)) := by
    apply (he.mul_left (1 / Real.pi ^ 2)).of_norm_bounded_eventually
    filter_upwards [hlarge] with p hp
    by_cases ha : |a p| < Real.pi
    · simp [Set.indicator_of_notMem, d, hsmall p hp ha, e]
      positivity
    · have hsq : Real.pi ^ 2 ≤ a p ^ 2 := sq_le_sq.mpr
        (by simpa only [abs_of_pos Real.pi_pos] using le_of_not_gt ha)
      have hp' : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
      by_cases hd : d p = 0
      · simp [hd, e]
        positivity
      · rw [Set.indicator_of_mem (show p ∈ {p | d p ≠ 0} from hd),
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp'.le)]
        change (p.val : ℝ)⁻¹ ≤ (1 / Real.pi ^ 2) * (a p ^ 2 / p.val)
        rw [← mul_div_assoc, ← one_div]
        apply div_le_div_of_nonneg_right _ hp'.le
        rwa [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos Real.pi_pos), one_mul]
  have hcorr : Summable (fun p => |d p * valuationMean p|) := by
    apply (he.mul_left (4 / Real.pi)).of_norm_bounded_eventually
    filter_upwards [hlarge] with p hp
    by_cases ha : |a p| < Real.pi
    · simp [d, hsmall p hp ha, e]
      positivity
    · have hp' : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      have hm : 0 ≤ valuationMean p := by
        change 0 ≤ 1 / ((p.val : ℝ) - 1)
        exact div_nonneg zero_le_one (by linarith)
      have hm' : valuationMean p ≤ 2 / (p.val : ℝ) := by
        change 1 / ((p.val : ℝ) - 1) ≤ _
        apply (div_le_div_iff₀ (by linarith) (by linarith)).2
        linarith
      have hda : |d p| ≤ 2 * |a p| := calc
        |d p| ≤ |principalAngle u p| + |a p| := abs_sub _ _
        _ ≤ 2 * |a p| := by linarith [hangle p, le_of_not_gt ha]
      have hwa : Real.pi * |a p| ≤ a p ^ 2 := by
        calc
          _ ≤ |a p| * |a p| :=
            mul_le_mul_of_nonneg_right (le_of_not_gt ha) (abs_nonneg _)
          _ = _ := by rw [← pow_two, sq_abs]
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hm]
      calc
        _ ≤ (2 * |a p|) * (2 / (p.val : ℝ)) :=
          mul_le_mul hda hm' hm (by positivity)
        _ = (4 / Real.pi) * ((Real.pi * |a p|) / (p.val : ℝ)) := by
          field_simp [Real.pi_ne_zero]
          ring
        _ ≤ (4 / Real.pi) * e p :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwa (by positivity))
            (by positivity)
  have hs : Summable (fun p => d p * valuationMean p) := hcorr.of_abs
  let κ := Circle.exp (∑' p, d p * valuationMean p)
  refine ⟨ξ, u, κ, ?_, hadm, ⟨hsupport, hcorr⟩, ?_⟩
  · change F = characterStar ξ * (F / characterStar ξ)
    rw [mul_comm, div_mul_cancel]
  have ht := Circle.exp.continuous.continuousAt.tendsto.comp
    (hs.hasSum.comp (primesThroughTendsto.comp tendsto_PNat_val_atTop_atTop))
  refine ht.congr fun N => ?_
  change Circle.exp (∑ p ∈ primesThrough N.val, d p * valuationMean p) = _
  unfold ResidueSpec.centreRotation
  rw [show (∑ p ∈ primesThrough N.val, d p * valuationMean p) =
      (∑ p ∈ primesThrough N.val, principalAngle u p * valuationMean p) -
      ∑ i, ((m i : ℝ) * ∑ p ∈ primesThrough N.val, principalAngle (w i) p * valuationMean p) by
    simp only [d, a, sub_mul, sum_sub_distrib, sum_mul]
    congr 1
    rw [sum_comm]
    simp only [mul_sum, mul_assoc],
    Circle.exp_sub]
  congr 1
  rw [circle_exp_sum]
  simp only [Circle.exp_intCast_mul]

private theorem phaseCharacter_sub {ι : Type*} [Fintype ι] (g : ι → Phase)
    (a b : ι → ℤ) : phaseCharacter g (a - b) = phaseCharacter g a / phaseCharacter g b := by
  simp only [JointTestSpec.phaseCharacter, Pi.sub_apply, zpow_sub, prod_mul_distrib, prod_inv_distrib, div_eq_mul_inv]

theorem exactVectorsSubgroup : ExactVectorSpec.exactVectorsSubgroupStatement := by
  classical
  intro ι _ g
  refine ⟨AddSubgroup.ofSub {v | HasExactCharacterCentre (phaseCharacter g v)} ?_ ?_,
    fun _ => Iff.rfl⟩
  · use 0
    change HasExactCharacterCentre (phaseCharacter g 0)
    refine ⟨trivialCharacter, 1, 1, ?_, ?_, ?_⟩
    · simp [JointTestSpec.phaseCharacter, trivialCharacter_star]
    · simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights,
        ResidueSpec.principalAngle]
    · simp [ResidueSpec.centreRotation, ResidueSpec.principalAngle]
  · intro a ha b hb
    change HasExactCharacterCentre (phaseCharacter g (a - b))
    obtain ⟨χ, w, η, ha, hw, hη⟩ := ha
    obtain ⟨ψ, u, θ, hb, hu, hθ⟩ := hb
    obtain ⟨ξ, z, κ, he, hz, _, hκ⟩ :=
      centreCorrection ![χ, ψ] ![w, u] ![1, -1] (by
        intro i
        fin_cases i
        · exact hw
        · exact hu)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_one, zpow_neg_one, ← div_eq_mul_inv] at he hκ
    refine ⟨ξ, z, κ * (η / θ), ?_, hz, ?_⟩
    · rw [phaseCharacter_sub, ha, hb, he]
    · exact (hκ.mul (hη.div' hθ)).congr (fun N => div_mul_cancel _ _)

open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private residue_prefix_unit remove_unit_observation from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal

private theorem probability_prod_dirac {P : Type} [MeasurableSpace P]
    (μ : ProbabilityMeasure P) (c : Circle) :
    μ.prod (diracProba c) = μ.map (fun x => (x, c)) := by
  apply Subtype.ext
  change (μ : Measure P).prod (Measure.dirac c) =
    (ProbabilityMeasure.map μ (fun x => (x, c))).toMeasure
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.prod_dirac c

private theorem measurableExactResidueWord (χ : ModelCharacter) (w : Phase) (η : Circle) :
    Measurable (exactResidueWord χ w η) :=
  Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp (measurableLocalFactorPath χ w)).mul measurable_const

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

theorem adjoinExactWord : ExactVectorSpec.adjoinExactWordStatement := by
  intro A _ _ _ _ N x μ F χ w η he hw hη hN hx
  let B := A × ProfiniteInt
  let P := B × Path Circle
  let localWord (j n : ℕ) : P :=
    ((x j n, (n : ProfiniteInt)), fun h =>
      CentredLocalSpec.integerLocalFactor χ w (N j).val ((n : ℤ) + h))
  let graph (y : B) : P := (y, localFactorPath χ w y.2)
  have hgraph : Measurable graph :=
    measurable_id.prodMk ((measurableLocalFactorPath χ w).comp measurable_snd)
  let c (j : ℕ) := centreRotation w (N j).val
  have hcuts : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (tendsto_atTop.mp hN k.val).mono (fun _ hj => hj)
  have hc : Tendsto c atTop (𝓝 η) := hη.comp hcuts
  have hloc : Tendsto (fun j => (uniformPrefix (N j)).map (localWord j)) atTop
      (𝓝 (μ.map graph)) := CentredLocal.adjoinLocalFactor N x μ χ w hw hN hx
  have hc' : Tendsto (fun j => diracProba (c j)) atTop (𝓝 (diracProba η)) :=
    continuous_diracProba.continuousAt.tendsto.comp hc
  have happ := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hloc.prodMk_nhds hc')
  simp_rw [Function.comp_def, probability_prod_dirac] at happ
  have hpair (j : ℕ) : Measurable (fun p : P => (p, c j)) :=
    measurable_id.prodMk measurable_const
  simp_rw [probability_map_comp _ (measurable_of_countable _) (hpair _)] at happ
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let project (y : P) : B × (H → Circle) := (y.1, fun h => y.2 h.val)
  have hproject : Continuous project :=
    continuous_fst.prodMk (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd)
  let prepare (j n : ℕ) : P × Circle := (localWord j n, c j)
  let combine (y : P × Circle) : B × (H → Circle) :=
    (y.1.1, fun h => y.1.2 h.val * y.2)
  have hcombine : Continuous combine :=
    continuous_fst.fst.prodMk (continuous_pi fun h =>
      ((continuous_apply h.val).comp continuous_fst.snd).mul continuous_snd)
  let output (j n : ℕ) : B × (H → Circle) :=
    ((x j n, (n : ProfiniteInt)), fun h => phaseWord F n h.val)
  -- On a fixed window, multiplying back the centre only misses the initial boundary sites.
  let bound := H.sup fun h => (-h).toNat
  have hweak := weak_map_with_boundary (fun j => uniformPrefix (N j)) _ prepare output combine
    hcombine.measurable (G := Set.univ) (fun _ _ => hcombine.continuousAt)
    (ae_of_all _ fun _ => Set.mem_univ _) happ bound (prefix_initial_tendsto N hN bound)
    (fun j n hn => by
      change ((x j n, (n : ProfiniteInt)), fun h : H => phaseWord F n h.val) =
        ((x j n, (n : ProfiniteInt)), fun h : H =>
          CentredLocalSpec.integerLocalFactor χ w (N j).val ((n : ℤ) + h.val) * c j)
      congr 1
      funext h
      have hh : (-h.val).toNat ≤ bound := Finset.le_sup (f := fun h : ℤ => (-h).toNat) h.property
      have hpos : 0 < (n : ℤ) + h.val := by omega
      simp [ExactVectorSpec.phaseWord, CentredLocalSpec.integerLocalFactor,
        ShiftSpec.extend, hpos, c, he])
  change Tendsto _ atTop (𝓝 (((μ.map graph).map (fun p : P => (p, η))).map combine)) at hweak
  have hattach : Measurable (fun p : P => (p, η)) := measurable_id.prodMk measurable_const
  rw [probability_map_comp _ hattach hcombine.measurable,
    probability_map_comp _ hgraph (hcombine.measurable.comp hattach)] at hweak
  change Tendsto (fun j => ((uniformPrefix (N j)).map
      (fun n : ℕ => ((x j n, (n : ProfiniteInt)), phaseWord F n))).map project)
    atTop (𝓝 ((μ.map fun y => (y, exactResidueWord χ w η y.2)).map project))
  simp_rw [probability_map_comp _ (measurable_of_countable _) hproject.measurable]
  have hout : Measurable (fun y : B => (y, exactResidueWord χ w η y.2)) :=
    measurable_id.prodMk ((measurableExactResidueWord χ w η).comp measurable_snd)
  rw [probability_map_comp _ hout hproject.measurable]
  exact hweak

theorem fullExactWord : ExactVectorSpec.fullExactWordStatement := by
  intro F χ w η he hw hη
  let N := Nat.succPNat
  have hN : Tendsto (fun j => (N j).val) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have hj := adjoinExactWord N (fun _ _ => ()) _ F χ w η he hw hη hN (residue_prefix_unit N hN)
  have h := remove_unit_observation N (fun _ n => phaseWord F n) (exactResidueWord χ w η)
    (measurableExactResidueWord χ w η) hj
  have hpred : Tendsto (fun n : Positive => n.val - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [tendsto_atTop.mp tendsto_PNat_val_atTop_atTop (k + 1)] with n hn
    omega
  have heq (n : Positive) : N (n.val - 1) = n := by
    apply Subtype.ext
    have hp := n.pos
    change n.val - 1 + 1 = n.val
    omega
  simpa only [Function.comp_def, heq] using h.comp hpred

private theorem wordCharacter_phaseWord {ι : Type} [Fintype ι]
    (g : ι → Phase) (v : ι → ℤ) (n : ℕ) :
    ExactVectors.wordCharacter v (fun h i => phaseWord (g i) n h) = phaseWord (phaseCharacter g v) n := by
  funext h
  by_cases hh : 0 < (n : ℤ) + h
  · simp only [ExactVectorSpec.wordCharacter, ExactVectorSpec.phaseWord, ShiftSpec.extend, dite_eq_left hh]
    exact (phaseCharacter_apply g v _).symm
  · simp [ExactVectorSpec.wordCharacter, ExactVectorSpec.phaseWord, ShiftSpec.extend, hh]

private theorem continuous_wordCharacter {ι : Type} [Fintype ι] (v : ι → ℤ) :
    Continuous (ExactVectors.wordCharacter v) := by
  apply continuous_pi
  intro h
  exact continuous_finsetProd univ fun i _ =>
    ((continuous_apply i).comp (continuous_apply h)).zpow (v i)

theorem exactWordInJointLimit : ExactVectorSpec.exactWordInJointLimitStatement := by
  intro ι _ g v N μ χ w η he hw hη hN hx
  let T := Path (ι → Circle) × ProfiniteInt
  let X (_ : ℕ) (n : ℕ) (h : ℤ) (i : ι) := phaseWord (g i) n h
  let f (y : T) := (y, ExactVectors.wordCharacter v y.1)
  let k (y : T) := (y, exactResidueWord χ w η y.2)
  have hf : Continuous f := continuous_id.prodMk ((continuous_wordCharacter v).comp continuous_fst)
  have hk : Measurable k := measurable_id.prodMk
    ((measurableExactResidueWord χ w η).comp measurable_snd)
  have hword := adjoinExactWord N X μ (phaseCharacter g v) χ w η he hw hη hN hx
  have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hf
  simp_rw [probability_map_comp _ (measurable_of_countable _) hf.measurable] at hproj
  have heq : ∀ j (n : ℕ),
      (f ∘ fun n => (X j n, (n : ProfiniteInt))) n =
        ((X j n, (n : ProfiniteInt)), phaseWord (phaseCharacter g v) n) := by
    intro j n
    exact congrArg (Prod.mk (X j n, (n : ProfiniteInt))) (wordCharacter_phaseWord g v n)
  have hproj' : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => ((X j n, (n : ProfiniteInt)), phaseWord (phaseCharacter g v) n)))
      atTop (𝓝 (μ.map f)) :=
    hproj.congr fun j => congrArg (ProbabilityMeasure.map (uniformPrefix (N j))) (funext (heq j))
  have hμ : μ.map f = μ.map k := tendsto_nhds_unique hproj' hword
  let s : Set (T × Path Circle) := {y | y.2 = exactResidueWord χ w η y.1.2}
  have hs : MeasurableSet s := measurableSet_eq_fun measurable_snd
    ((measurableExactResidueWord χ w η).comp (measurable_snd.comp measurable_fst))
  have hgraph : ∀ᵐ y ∂((μ.map k : ProbabilityMeasure (T × Path Circle)) : Measure _), y ∈ s := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hk.aemeasurable hs).mpr (ae_of_all _ fun _ => rfl)
  rw [← hμ, ProbabilityMeasure.toMeasure_map] at hgraph
  exact (ae_map_iff hf.measurable.aemeasurable hs).mp hgraph

end
end ComplexShiftLimits
