import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointErgodic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterOrbits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Roots

open MeasureTheory ProbabilityTheory Filter Function
open scoped BigOperators Polynomial

namespace ComplexShiftLimits.JointErgodic

noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open JointErgodicSpec JointModelSpec TopLawSpec CharacterOrbitsSpec
open private measurable_sampleTop angleExp_preserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw

local notation "Torus" => NoiseSpec.Torus
local notation "Path" => ShiftSpec.Path

variable {s b l : ℕ} (a : JointModelData s b l)

private theorem measurableSampleAt (i : Fin (b + l)) :
    Measurable (fun x : ℝ × Torus (b + l) => sampleTops a x i) := by
  let f : ℝ × Torus (b + l) → ℝ × Circle := fun x => (x.1, x.2 i)
  have hf : Measurable f := measurable_fst.prodMk
    ((measurable_pi_apply i).comp measurable_snd)
  change Measurable ((fun x : ℝ × Circle => (row a i).sampleTop x.1 x.2) ∘ f)
  exact (measurable_sampleTop (row a i)).comp hf

private theorem measurableTops : Measurable (sampleTops a) :=
  Measurable.of_eval (measurableSampleAt a)

private theorem countableAngleFiber (z : Circle) :
    (Circle.exp ⁻¹' {z}).Countable := by
  refine (Set.countable_range (fun n : ℤ => Complex.arg (z : ℂ) + n * (2 * Real.pi))).mono ?_
  intro u hu
  have h : Circle.exp u = Circle.exp (Complex.arg (z : ℂ)) :=
    (show Circle.exp u = z from hu).trans (Circle.exp_arg z).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h
  exact ⟨n, hn.symm⟩

private instance haar_nullSingleton : NullSingletonClass TopLawSpec.haar := by
  constructor
  intro z
  rw [← angleExp_preserving.map_eq, Measure.map_apply Circle.exp.continuous.measurable
    (measurableSet_singleton z)]
  change (_ • volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) _ = 0
  rw [Measure.smul_apply, (countableAngleFiber z).measure_zero, smul_zero]

private theorem countablePowerFiber (n : ℤ) (hn : n ≠ 0) (z : Circle) :
    ((fun w : Circle => w ^ n) ⁻¹' {z}).Countable := by
  have h := (countableAngleFiber z).preimage
    (mul_right_injective₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn))
  refine (h.image Circle.exp).mono ?_
  intro w hw
  refine ⟨Complex.arg (w : ℂ), ?_, Circle.exp_arg w⟩
  change Circle.exp ((n : ℝ) * Complex.arg (w : ℂ)) = z
  simpa only [Circle.exp_intCast_mul, Circle.exp_arg] using (show w ^ n = z from hw)

private theorem countablePolyFiber (p : ℝ[X]) (hp : p.natDegree ≠ 0) (z : Circle) :
    ((fun u : ℝ => Circle.exp (p.eval u⁻¹)) ⁻¹' {z}).Countable := by
  have h (v : ℝ) : (p.eval ⁻¹' {v}).Countable :=
    (((Filter.tendstoCofinite_iff_finite_preimage_singleton _).mp
      (p.tendstoCofinite_of_natDegree_ne_zero hp)) v).countable
  have hc : (p.eval ⁻¹' (Circle.exp ⁻¹' {z})).Countable := by
    rw [← Set.iUnion_of_singleton_coe (Circle.exp ⁻¹' {z}), Set.preimage_iUnion]
    let : Countable (Circle.exp ⁻¹' {z}) := countableAngleFiber z
    exact Set.countable_iUnion fun v => h v
  exact hc.preimage inv_injective

@[simp] private theorem row_fixed (i : Fin b) :
    row a (Fin.castAdd l i) = .fixed (a.t i) (a.η i) := by simp [row]

@[simp] private theorem row_moving (i : Fin l) :
    row a (Fin.natAdd b i) = .moving (a.degree i) (a.β i) := by simp [row]

private abbrev positionMeasure := (PolynomialSpec.unitIntervalUniform : Measure ℝ)
private abbrev seedMeasure (m : ℕ) : Measure (Torus m) :=
  Measure.pi fun _ => TopLawSpec.haar

private instance position_nullSingleton : NullSingletonClass positionMeasure :=
  inferInstanceAs (NullSingletonClass (volume.restrict (Set.Ioo (0 : ℝ) 1)))

private theorem ae_seed_eval_ne {m : ℕ} (i : Fin m) (z : Circle) :
    ∀ᵐ x ∂seedMeasure m, x i ≠ z := by
  have h : MeasurePreserving (fun x : Torus m => x i) (seedMeasure m) TopLawSpec.haar :=
    ⟨measurable_pi_apply i, by
      change Measure.map (Function.eval i) (Measure.pi fun _ => TopLawSpec.haar) = _
      rw [Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]⟩
  exact h.quasiMeasurePreserving.ae (Measure.ae_ne TopLawSpec.haar z)

private theorem measurableSet_ne_const {X : Type*} [MeasurableSpace X]
    {f : X → Circle} (hf : Measurable f) (z : Circle) : MeasurableSet {x | f x ≠ z} :=
  (hf (measurableSet_singleton z)).compl

private theorem top_null_from_coordinate (i : Fin (b + l))
    (h : ∀ z : Circle, ∀ᵐ x ∂topSeeds a, sampleTops a x i ≠ z) : NullSingletonClass (topLaw a) := by
  constructor
  intro T
  rw [topLaw, Measure.map_apply (measurableTops a) (measurableSet_singleton T)]
  apply measure_mono_null (t := {x | sampleTops a x i = T i}) _ (by simpa only [not_ne_iff] using ae_iff.mp (h (T i)))
  exact fun x hx => congrFun (show sampleTops a x = T from hx) i

private def drift (i : Fin l) : ℝ :=
  (-1 : ℝ) ^ ((a.degree i : ℕ) - 1) * (((a.degree i : ℕ) - 1).factorial : ℝ) * a.β i

private theorem drift_ne_zero (i : Fin l) (hi : a.β i ≠ 0) : drift a i ≠ 0 := by
  unfold drift
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by exact_mod_cast Nat.factorial_ne_zero _)) hi

private theorem movingTop (i : Fin l) (hi : a.β i ≠ 0) (x : ℝ × Torus (b + l)) :
    sampleTops a x (Fin.natAdd b i) =
      Circle.exp (drift a i * x.1⁻¹ ^ (a.degree i : ℕ)) := by
  simp [sampleTops, PhaseModel.sampleTop, hi, drift, div_eq_mul_inv, inv_pow]

private theorem ae_coordinate_ne_moving (i : Fin l) (z : Circle) :
    ∀ᵐ x ∂topSeeds a, sampleTops a x (Fin.natAdd b i) ≠ z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_ne_const (measurableSampleAt a (Fin.natAdd b i)) z)).2
  by_cases hi : a.β i = 0
  · exact Eventually.of_forall fun u => by
      simpa [sampleTops, PhaseModel.sampleTop, hi] using ae_seed_eval_ne (Fin.natAdd b i) z
  · let p : ℝ[X] := Polynomial.monomial (a.degree i : ℕ) (drift a i)
    have hp : p.natDegree ≠ 0 := by
      simp [p, Polynomial.natDegree_monomial, drift_ne_zero a i hi]
    have hu : ∀ᵐ u ∂positionMeasure, Circle.exp (p.eval u⁻¹) ≠ z :=
      (countablePolyFiber p hp z).ae_notMem positionMeasure
    filter_upwards [hu] with u hu
    exact Eventually.of_forall fun w => by
      simpa [movingTop a i hi, p, Polynomial.eval_monomial] using hu

private theorem ae_positive_position : ∀ᵐ u ∂positionMeasure, 0 < u := by
  exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu => hu.1

private theorem ae_coordinate_ne_fixed (i : Fin b) (hi : a.t i ≠ 0) (z : Circle) :
    ∀ᵐ x ∂topSeeds a, sampleTops a x (Fin.castAdd l i) ≠ z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_ne_const (measurableSampleAt a (Fin.castAdd l i)) z)).2
  have hc : ({u : ℝ | 0 < u ∧ Circle.exp (a.t i * Real.log u) = (a.η i)⁻¹ * z}).Countable :=
    (Set.MapsTo.countable_of_injOn
      (t := Circle.exp ⁻¹' {(a.η i)⁻¹ * z}) (f := fun u => a.t i * Real.log u)
      (fun _ hx => hx.2)
      (fun _ hx _ hy h => Real.log_injOn_pos hx.1 hy.1 (mul_left_cancel₀ hi h))
      (countableAngleFiber _))
  have havoid : ∀ᵐ u ∂positionMeasure, u ∉
      {u : ℝ | 0 < u ∧ Circle.exp (a.t i * Real.log u) = (a.η i)⁻¹ * z} :=
    hc.ae_notMem positionMeasure
  filter_upwards [ae_positive_position, havoid] with u hu h
  refine Eventually.of_forall fun w hEq => h ⟨hu, ?_⟩
  have hEq' : a.η i * Circle.exp (a.t i * Real.log u) = z := by
    simpa [sampleTops, PhaseModel.sampleTop] using hEq
  rw [← hEq', inv_mul_cancel_left]

theorem topDichotomy : topDichotomyStatement := by
  intro s b l a
  refine ⟨?_, ?_⟩
  · rintro ⟨hl, ht⟩
    let T : Torus (b + l) := Fin.append a.η (1 : Torus l)
    have hs : sampleTops a = fun _ => T := by
      funext x i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [sampleTops, T, PhaseModel.sampleTop, ht]
      · exact (Nat.not_lt_zero j.val (hl ▸ j.isLt)).elim
    have : IsProbabilityMeasure (topSeeds a) := by unfold topSeeds; infer_instance
    exact ⟨T, by simp [topLaw, hs, Measure.map_const]⟩
  · intro h
    by_cases hl : l = 0
    · obtain ⟨i, hi⟩ : ∃ i, a.t i ≠ 0 := by
        by_contra! H
        exact h ⟨hl, H⟩
      exact top_null_from_coordinate a (Fin.castAdd l i) (ae_coordinate_ne_fixed a i hi)
    · let i : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
      exact top_null_from_coordinate a (Fin.natAdd b i) (ae_coordinate_ne_moving a i)

private theorem measurableMonomial {m : ℕ} (v : Fin m → ℤ) :
    Measurable (fun T : Torus m => ∏ i, T i ^ v i) :=
  Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _

/-- A single Haar coordinate with a nonzero exponent gives null fibres,
even with all the other coordinates held fixed. -/
private theorem seedMonomialNull {m : ℕ} (f : Fin m → Circle → Circle)
    (hf : ∀ i, Measurable (f i)) (i : Fin m) (v : Fin m → ℤ) (hv : v i ≠ 0)
    (hi : ∀ x, f i x = x) :
    ∀ᵐ w ∂seedMeasure m, (∏ j, f j (w j) ^ v j) ≠ 1 := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Circle) i
    have hE := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => TopLawSpec.haar) i
    have hm : Measurable (fun w : Torus (m + 1) => ∏ j, f j (w j) ^ v j) :=
      Finset.measurable_prod _ fun j _ => ((hf j).comp (measurable_pi_apply j)).pow_const _
    have h : ∀ᵐ x ∂TopLawSpec.haar.prod (seedMeasure m),
        (∏ j, f j (E.symm x j) ^ v j) ≠ 1 := by
      have hmeas := measurableSet_ne_const (hm.comp E.symm.measurable) 1
      apply (Measure.ae_prod_iff_ae_ae hmeas).2
      apply (Measure.ae_ae_comm hmeas).2
      refine Eventually.of_forall fun x => ?_
      let c := ∏ j : Fin m, f (i.succAbove j) (x j) ^ v (i.succAbove j)
      have hc : ∀ᵐ y ∂TopLawSpec.haar, y ^ v i ≠ c⁻¹ :=
        (countablePowerFiber (v i) hv c⁻¹).ae_notMem TopLawSpec.haar
      filter_upwards [hc] with y hy
      change (∏ j, f j (E.symm (y, x) j) ^ v j) ≠ 1
      rw [Fin.prod_univ_succAbove _ i]
      simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, hi]
      intro h
      exact hy (eq_inv_of_mul_eq_one_left h)
    simpa [E] using hE.quasiMeasurePreserving.ae h

private def driftPolynomial (v : Fin (b + l) → ℤ) : ℝ[X] :=
  ∑ i : Fin l, Polynomial.monomial (a.degree i : ℕ)
    ((v (Fin.natAdd b i) : ℝ) * drift a i)

private theorem driftPolynomial_nonconstant
    (ha : IsUnnormalizedJointModel a) (v : Fin (b + l) → ℤ)
    (hf : ∀ i : Fin l, a.β i = 0 → v (Fin.natAdd b i) = 0)
    (i : Fin l) (hvi : v (Fin.natAdd b i) ≠ 0) :
    (driftPolynomial a v).natDegree ≠ 0 := by
  classical
  let d := a.degree i
  let J := {j : Fin l // a.degree j = d ∧ a.β j ≠ 0}
  let c (j : J) : ℚ := v (Fin.natAdd b j.val)
  have hi : a.β i ≠ 0 := fun h => hvi (hf i h)
  have hsum : ∑ j : J, c j • a.β j.val ≠ 0 := by
    intro h
    have hz : c (⟨i, rfl, hi⟩ : J) = (0 : ℚ) :=
      (Fintype.linearIndependent_iffₛ.mp (ha.2.2.1 d)) c (fun _ => 0)
        (by simpa using h) (⟨i, rfl, hi⟩ : J)
    change ((v (Fin.natAdd b i) : ℤ) : ℚ) = 0 at hz
    exact hvi (by exact_mod_cast hz)
  let K : ℝ := (-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ)
  have hK : K ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero _)
  have hc : (driftPolynomial a v).coeff (d : ℕ) = K * ∑ j : J, c j • a.β j.val := by
    rw [Finset.mul_sum]
    unfold driftPolynomial
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    have he : (∑ j : J, K * c j • a.β j.val) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin l => a.degree j = d ∧ a.β j ≠ 0),
          K * ((v (Fin.natAdd b j) : ℚ) • a.β j) := by
      symm
      exact Finset.sum_subtype _ (fun j => by simp) _
    rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hd : a.degree j = d
    · by_cases hb : a.β j = 0
      · simp [hb, drift]
      · simp [hb, hd, drift, K, Rat.smul_def, mul_left_comm, mul_assoc]
    · have hd' : (a.degree j : ℕ) ≠ (d : ℕ) := fun h => hd (Subtype.ext h)
      simp [hd, hd']
  intro hp
  have hh : (driftPolynomial a v).coeff (d : ℕ) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp]; exact d.property)
  exact (mul_ne_zero hK hsum) (hc.symm ▸ hh)

private theorem circle_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, Circle.exp_add, ih]

private theorem monomial_eq_drift
    (v : Fin (b + l) → ℤ) (hv : ∀ i : Fin b, v (Fin.castAdd l i) = 0)
    (hf : ∀ i : Fin l, a.β i = 0 → v (Fin.natAdd b i) = 0)
    (x : ℝ × Torus (b + l)) :
    (∏ i, sampleTops a x i ^ v i) = Circle.exp ((driftPolynomial a v).eval x.1⁻¹) := by
  rw [Fin.prod_univ_add, Fintype.prod_eq_one _ (fun i => by simp [hv i]), one_mul]
  simp only [driftPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [circle_exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : a.β i = 0
  · simp [hf i hi]
  · rw [movingTop a i hi, mul_assoc, Circle.exp_intCast_mul]

private theorem topMonomialNull (ha : IsUnnormalizedJointModel a)
    (v : Fin (b + l) → ℤ) (hv : ∀ i, degrees a i = 0 → v i = 0) (hv₀ : v ≠ 0) :
    ∀ᵐ x ∂topSeeds a, (∏ i, sampleTops a x i ^ v i) ≠ 1 := by
  have hmeas : Measurable (fun x : ℝ × Torus (b + l) => ∏ i, sampleTops a x i ^ v i) :=
    (measurableMonomial v).comp (measurableTops a)
  apply (Measure.ae_prod_iff_ae_ae (μ := positionMeasure) (ν := seedMeasure (b + l))
    (measurableSet_ne_const hmeas 1)).2
  by_cases hh : ∃ i : Fin l, a.β i = 0 ∧ v (Fin.natAdd b i) ≠ 0
  · obtain ⟨i, hi, hvi⟩ := hh
    refine Eventually.of_forall fun u => ?_
    dsimp only [sampleTops]
    let f : Circle → ℝ × Circle := fun z => (u, z)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    have hm (j : Fin (b + l)) : Measurable ((row a j).sampleTop u) := by
      change Measurable ((fun x : ℝ × Circle => (row a j).sampleTop x.1 x.2) ∘ f)
      exact (measurable_sampleTop (row a j)).comp hf
    exact seedMonomialNull _ hm (Fin.natAdd b i) v hvi (by simp [PhaseModel.sampleTop, hi])
  · push Not at hh
    have hfixed (i : Fin b) : v (Fin.castAdd l i) = 0 :=
      hv _ (by simp [degrees, PhaseModel.degree])
    obtain ⟨i, hi⟩ : ∃ i : Fin l, v (Fin.natAdd b i) ≠ 0 := by
      by_contra! H
      exact hv₀ (funext (Fin.addCases hfixed H))
    have hp := driftPolynomial_nonconstant a ha v hh i hi
    have hu : ∀ᵐ u ∂positionMeasure, Circle.exp ((driftPolynomial a v).eval u⁻¹) ≠ 1 :=
      (countablePolyFiber _ hp 1).ae_notMem positionMeasure
    filter_upwards [hu] with u hu
    exact Eventually.of_forall fun w => by
      rw [monomial_eq_drift a v hfixed hh (u, w)]
      exact hu

theorem topIndependence : topIndependenceStatement := by
  intro s b l a ha
  change ∀ᵐ T ∂topLaw a, ∀ v : Fin (b + l) → ℤ,
    (∀ i, degrees a i = 0 → v i = 0) → v ≠ 0 → ∀ n : ℕ, 0 < n → (∏ i, T i ^ v i) ^ n ≠ 1
  rw [ae_all_iff]
  intro v
  by_cases h : (∀ i, degrees a i = 0 → v i = 0) ∧ v ≠ 0
  · have hall : ∀ᵐ T ∂topLaw a, ∀ n : ℕ, 0 < n → (∏ i, T i ^ v i) ^ n ≠ 1 := by
      apply ae_all_iff.mpr
      intro n
      by_cases hn : 0 < n
      · have haen : ∀ᵐ T ∂topLaw a, (∏ i, T i ^ v i) ^ n ≠ 1 := by
          let w : Fin (b + l) → ℤ := fun i => v i * n
          have hw₀ : w ≠ 0 := by
            intro he
            apply h.2
            funext i
            have hh : v i * (n : ℤ) = 0 := congrFun he i
            exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.ne_of_gt hn)
          have hw (i : Fin (b + l)) (hi : degrees a i = 0) : w i = 0 := by simp [w, h.1 i hi]
          rw [topLaw, ae_map_iff (measurableTops a).aemeasurable
            (measurableSet_ne_const ((measurableMonomial v).pow_const n) 1)]
          simpa [w, ← Finset.prod_pow, zpow_mul] using topMonomialNull a ha w hw hw₀
        exact haen.mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hn h).elim
    exact hall.mono fun _ h _ _ => h
  · exact Eventually.of_forall fun T h₁ h₂ => (h ⟨h₁, h₂⟩).elim

private theorem measurableFrozenFamily
    {e : ResidueFourierSpec.Residues FullDepth → ResidueSpec.ProfiniteInt}
    (he : Measurable e) :
    Measurable (fun x : Torus (b + l) × Raw a => (x.1, frozenWord a e x.1 x.2)) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun h => Measurable.of_eval fun i => ?_)
  have hlocal : Measurable (fun x : Torus (b + l) × Raw a =>
      ResidueSpec.localFactorPath (a.χ i) (a.w i) (e x.2.1.1) h) := (measurable_pi_apply h).comp
    ((ComplexShiftLimits.measurableLocalFactorPath (a.χ i) (a.w i)).comp
      (he.comp measurable_snd.fst.fst))
  have hcoef (j : Fin (degrees a i + 1)) :
      Measurable (fun x : Torus (b + l) × Raw a => coefficients x.1 x.2.1.2 i j) := by
    classical
    unfold coefficients
    split
    · exact (measurable_pi_apply _).comp measurable_snd.fst.snd
    · exact (measurable_pi_apply i).comp measurable_fst
  unfold frozenWord TopCoordinatesSpec.binomialPhase
  exact (hlocal.mul (Finset.measurable_prod _ fun j _ => (hcoef j).pow_const _)).mul
    ((measurable_pi_apply i).comp ((measurable_pi_apply h).comp measurable_snd.snd))

private theorem measurableFrozenWord
    {e : ResidueFourierSpec.Residues FullDepth → ResidueSpec.ProfiniteInt}
    (he : Measurable e) (T : Torus (b + l)) : Measurable (frozenWord a e T) := by
  let f : Raw a → Torus (b + l) × Raw a := fun x => (T, x)
  let g : Torus (b + l) × Raw a → Path (Torus (b + l)) := fun x => frozenWord a e x.1 x.2
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have hg : Measurable g := (measurableFrozenFamily a he).snd
  change Measurable (g ∘ f)
  exact hg.comp hf

private instance rawProbability : IsProbabilityMeasure (rawLaw a) := by
  unfold rawLaw IidErgodicProduct.Specs.law backgroundMeasure
  infer_instance

private theorem frozenWord_shift
    (e : ResidueFourierSpec.Residues FullDepth ≃+ ResidueSpec.ProfiniteInt)
    (he : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z)
    (T : Torus (b + l)) (x : Raw a) :
    frozenWord a e T (rawShift a T x) = ShiftSpec.shift (frozenWord a e T x) := by
  funext h i
  change (ResidueSpec.localFactorPath (a.χ i) (a.w i)
    (e (x.1.1 + ResidueFourierSpec.allOnes FullDepth)) h *
      TopCoordinatesSpec.binomialPhase (coefficients T (backgroundShift T x.1).2 i) h) *
        x.2 (h + 1) i = _
  have ht : ResidueSpec.translate h (e (x.1.1 + ResidueFourierSpec.allOnes FullDepth)) =
      ResidueSpec.translate (h + 1) (e x.1.1) := by
    rw [map_add, ResidueFourierSpec.allOnes, he]
    unfold ResidueSpec.translate ResidueSpec.diagonal
    rw [Int.cast_add, add_assoc]
    exact congrArg (e x.1.1 + ·) (add_comm _ _)
  have hp := congrFun ((CharacterOrbits.shiftFormula FullDepth (b + l) (degrees a) T x.1).1 i) h
  change TopCoordinatesSpec.binomialPhase (coefficients T x.1.2 i) (h + 1) =
    TopCoordinatesSpec.binomialPhase (coefficients T (backgroundShift T x.1).2 i) h at hp
  rw [← hp]
  unfold ResidueSpec.localFactorPath
  rw [ht]
  rfl

private theorem ergodicLift {m n : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector n)}
    (basis : Module.Basis (Fin m) ℤ Λ) (W : ShiftSpec.ProcessLaw (Torus m))
    (hW : Ergodic ShiftSpec.shift (W : Measure (Path (Torus m)))) :
    Ergodic ShiftSpec.shift
      (LatticeKernelSpec.torusLiftLaw basis W : Measure (Path (Torus n))) := by
  let ν := (LatticeKernelSpec.torusKernelHaar basis : Measure (LatticeSpec.torusKernel basis))
  let sample (x : Path (Torus m) × Path (LatticeSpec.torusKernel basis)) : Path (Torus n) :=
    fun h => LatticeKernelSpec.torusSection basis (x.1 h) * (x.2 h : Torus n)
  have hs : Measurable sample := by
    apply Measurable.of_eval
    intro j
    exact ((LatticeKernelSpec.measurable_torusSection basis).comp
      ((measurable_pi_apply j).comp measurable_fst)).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))
  apply IidErgodicProduct.ergodicFactor (ν := ν) (observe := sample) hW
  · refine ⟨hs, ?_⟩
    ext S hS
    change (((W : Measure (Path (Torus m))).prod
      (ShiftLimits.ProcessSpec.iid (LatticeKernelSpec.torusKernelHaar basis) : Measure _)).map
        sample) S = ((LatticeKernelSpec.torusLiftKernel basis) ∘ₘ (W : Measure _)) S
    rw [Measure.map_apply hs hS, Measure.prod_apply (hs hS), Measure.bind_apply hS (LatticeKernelSpec.torusLiftKernel basis).aemeasurable]
    congr 1
    funext w
    change _ = (LatticeKernelSpec.torusLiftKernelWithSection basis
      (LatticeKernelSpec.torusSection basis) (LatticeKernelSpec.measurable_torusSection basis)) w S
    rw [ComplexShiftLimits.torusLiftKernelWithSection_apply]
    change _ = (Measure.map (sample ∘ Prod.mk w) _) S
    rw [Measure.map_apply (hs.comp measurable_prodMk_left) hS]
    rfl
  · exact Measurable.of_eval fun j => measurable_pi_apply (j + 1)
  · exact Filter.EventuallyEq.rfl

private theorem frozenErgodicityAt
    (e : ResidueFourierSpec.Residues FullDepth ≃+ ResidueSpec.ProfiniteInt)
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z)
    (T : Torus (b + l)) (hT : IndependentTops (degrees a) T) :
      Ergodic (backgroundShift (d := FullDepth) (k := degrees a) T)
        (backgroundMeasure FullDepth (degrees a)) ∧
      Ergodic (rawShift a T) (rawLaw a) ∧
      Ergodic (IidErgodicProduct.Specs.shift (A := Tag a) (rawShift a T)) (liftedRawLaw a) ∧
      Ergodic ShiftSpec.shift (frozenProjectedLaw a e T : Measure (Path (Torus (b + l)))) ∧
      Ergodic ShiftSpec.shift (frozenLiftedLaw a e T : Measure (Path (Torus s))) := by
  have hbase := CharacterOrbits.ergodic FullDepth (b + l) (degrees a) T hT
  let : IsProbabilityMeasure (backgroundMeasure FullDepth (degrees a)) := by
    unfold backgroundMeasure
    infer_instance
  have hraw : Ergodic (rawShift a T) (rawLaw a) :=
    IidErgodicProduct.ergodicProduct (ν := (jointNoiseLaw a : Measure (Torus (b + l)))) hbase
  have hlift : Ergodic (IidErgodicProduct.Specs.shift (A := Tag a) (rawShift a T))
      (liftedRawLaw a) :=
    IidErgodicProduct.ergodicProduct
      (ν := (LatticeKernelSpec.torusKernelHaar a.basis : Measure (Tag a))) hraw
  have hm := measurableFrozenWord a he.measurable T
  have hproj : Ergodic ShiftSpec.shift
      (frozenProjectedLaw a e T : Measure (Path (Torus (b + l)))) := by
    apply IidErgodicProduct.ergodicFactor
      (ν := (jointNoiseLaw a : Measure (Torus (b + l)))) (observe := frozenWord a e T) hbase
    · exact ⟨hm, rfl⟩
    · exact Measurable.of_eval fun j => measurable_pi_apply (j + 1)
    · exact Filter.Eventually.of_forall (frozenWord_shift a e hei T)
  exact ⟨hbase, hraw, hlift, hproj, ergodicLift a.basis _ hproj⟩

theorem frozenErgodicity : frozenErgodicityStatement := by
  intro s b l a ha e he hei
  filter_upwards [topIndependence a ha] with T hT
  exact frozenErgodicityAt a e he hei T hT

open private measurable_modelCoordinates from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw
open private continuous_project from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier

private abbrev Angles := (i : Fin (b + l)) → Fin (row a i).angleCount → ℝ
private abbrev Coords := (i : Fin (b + l)) → Circle × (Fin (degrees a i) → Circle)

private def anglesRight (i : Fin l) :
    (Fin (a.degree i : ℕ) → ℝ) ≃ᵐ (Fin (row a (Fin.natAdd b i)).angleCount → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr (by simp [PhaseModel.angleCount]))

private def anglesOf (θ : JointLowerAngles a) : Angles a :=
  Fin.addCases (fun i => cast (by simp [PhaseModel.angleCount]) (Fin.elim0 : Fin 0 → ℝ))
    (fun i => anglesRight a i (θ i))

private theorem anglesRight_preserves (i : Fin l) :
    MeasurePreserving (anglesRight a i)
      (PolynomialSpec.lowerAngleLaw (a.degree i) : Measure _) (row a (Fin.natAdd b i)).angleMeasure :=
  measurePreserving_piCongrLeft (fun _ => (PolynomialSpec.uniformAngle : Measure ℝ)) _

private theorem anglesOf_preserves :
    MeasurePreserving (anglesOf a) (jointLowerAngleLaw a : Measure (JointLowerAngles a))
      (Measure.pi fun i => (row a i).angleMeasure) := by
  classical
  have hm (i : Fin (b + l)) : Measurable (fun θ : JointLowerAngles a => anglesOf a θ i) := by
    induction i using Fin.addCases with
    | left i =>
      simpa only [anglesOf, Fin.addCases_left] using measurable_const
    | right i =>
      simp only [anglesOf, Fin.addCases_right]
      change Measurable (⇑(anglesRight a i) ∘ fun θ : JointLowerAngles a => θ i)
      exact (anglesRight a i).measurable.comp (measurable_pi_apply i)
  have (i : Fin (b + l)) : IsProbabilityMeasure (row a i).angleMeasure := by
    unfold PhaseModel.angleMeasure
    infer_instance
  refine ⟨Measurable.of_eval hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply (Measurable.of_eval hm) (MeasurableSet.pi Set.countable_univ fun i _ => hS i),
    Fin.prod_univ_add]
  let Sr (i : Fin l) : Set (Fin (a.degree i : ℕ) → ℝ) :=
    anglesRight a i ⁻¹' S (Fin.natAdd b i)
  let c (i : Fin b) : Fin (row a (Fin.castAdd l i)).angleCount → ℝ :=
    cast (by simp [PhaseModel.angleCount]) (Fin.elim0 : Fin 0 → ℝ)
  have hleft (i : Fin b) : (row a (Fin.castAdd l i)).angleMeasure (S (Fin.castAdd l i)) =
      if c i ∈ S (Fin.castAdd l i) then 1 else 0 := by
    have : Subsingleton (Fin (row a (Fin.castAdd l i)).angleCount → ℝ) := by
      simp only [row_fixed, PhaseModel.angleCount]
      infer_instance
    split_ifs with hi
    · rw [show S (Fin.castAdd l i) = Set.univ from Set.eq_univ_of_forall fun x =>
          Subsingleton.elim x (c i) ▸ hi, measure_univ]
    · rw [show S (Fin.castAdd l i) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x =>
          Subsingleton.elim x (c i) ▸ hi, measure_empty]
  have hright (i : Fin l) : (row a (Fin.natAdd b i)).angleMeasure (S (Fin.natAdd b i)) =
      (PolynomialSpec.lowerAngleLaw (a.degree i) : Measure _) (Sr i) := by
    rw [← (anglesRight_preserves a i).map_eq, Measure.map_apply (anglesRight a i).measurable (hS _)]
  simp_rw [hleft, hright]
  by_cases H : ∀ i, c i ∈ S (Fin.castAdd l i)
  · have hpre : anglesOf a ⁻¹' Set.univ.pi S = Set.univ.pi Sr := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun h i => ?_, fun h i => ?_⟩
      · simpa only [anglesOf, Fin.addCases_right, Sr, Set.mem_preimage] using h (Fin.natAdd b i)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [anglesOf, c] using H j
        · simpa only [anglesOf, Fin.addCases_right, Sr, Set.mem_preimage] using h j
    rw [hpre]
    rw [show (jointLowerAngleLaw a : Measure (JointLowerAngles a)) =
      Measure.pi (fun i => (PolynomialSpec.lowerAngleLaw (a.degree i) : Measure _)) from rfl,
      Measure.pi_pi]
    simp only [H, ite_true, Finset.prod_const_one, one_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp H
    have hpre : anglesOf a ⁻¹' Set.univ.pi S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro θ h
      exact hi (by simpa [anglesOf, c] using h (Fin.castAdd l i) (Set.mem_univ _))
    rw [hpre, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]

private theorem coefficients_eq_snoc (T : Torus (b + l)) (A : Lower (degrees a)) (i : Fin (b + l)) :
    coefficients T A i = Fin.snoc (fun j => A ⟨i, j⟩) (T i) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [coefficients, Fin.snoc_last]
  · simp [coefficients, Fin.snoc_castSucc, k.isLt]

private theorem fixedModel_path (m : PhaseModel) (t u : ℝ) (η : Circle)
    (h : m = .fixed t η) (θ : Fin m.angleCount → ℝ) :
    m.path u θ = PolynomialSpec.fixedPhasePath t η u := by subst m; rfl

private theorem movingModel_path (m : PhaseModel) (d : ShiftSpec.Positive) (β u : ℝ)
    (h : m = .moving d β) (θ : Fin (d : ℕ) → ℝ) :
    m.path u (MeasurableEquiv.piCongrLeft (fun _ : Fin m.angleCount => ℝ)
      (finCongr (congrArg PhaseModel.angleCount h).symm) θ) =
        PolynomialSpec.polynomialPhasePath d β u θ := by
  subst m
  rfl

private theorem frozenEmbedding
    (e : ResidueFourierSpec.Residues FullDepth ≃+ ResidueSpec.ProfiniteInt)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z)
    (x : JointModelSample a) :
    let A : Coords a := fun i => (row a i).coordinates x.2.1.1 (anglesOf a x.2.1.2 i)
    let T := fun i => (A i).1
    let L : Lower (degrees a) := fun j => (A j.1).2 j.2
    (inputTops a x, (jointProjectedSample a x).2.2) =
      (T, frozenWord a e T ((ResidueFourierSpec.project FullDepth x.1, L), x.2.2)) := by
  let u := x.2.1.1
  let θ := anglesOf a x.2.1.2
  have hp (i : Fin (b + l)) : (fun h => jointPhaseWord a u x.2.1.2 h i) = (row a i).path u (θ i) := by
    induction i using Fin.addCases with
    | left i =>
      rw [fixedModel_path _ (a.t i) u (a.η i) (row_fixed a i)]
      funext h
      exact Fin.append_left _ _ i
    | right i =>
      simp only [θ, anglesOf, Fin.addCases_right]
      have hh := movingModel_path (row a (Fin.natAdd b i)) (a.degree i) (a.β i) u
        (row_moving a i) (x.2.1.2 i)
      change (row a (Fin.natAdd b i)).path u (anglesRight a i (x.2.1.2 i)) = _ at hh
      rw [hh]
      funext h
      exact Fin.append_right _ _ i
  let A : Coords a := fun i => (row a i).coordinates u (θ i)
  let T : Torus (b + l) := fun i => (A i).1
  let L : Lower (degrees a) := fun j => (A j.1).2 j.2
  have htop : inputTops a x = T := by
    funext i
    change TopCoordinatesSpec.leadingDifference (degrees a i)
      (fun h => jointPhaseWord a u x.2.1.2 h i) =
      TopCoordinatesSpec.leadingDifference (degrees a i) ((row a i).path u (θ i))
    rw [hp i]
  have hphase (i : Fin (b + l)) :
      TopCoordinatesSpec.binomialPhase (coefficients T L i) = (row a i).path u (θ i) := by
    rw [coefficients_eq_snoc]
    exact (phaseModelDegree (row a i) u (θ i)).1.symm
  have hword : (jointProjectedSample a x).2.2 =
      frozenWord a e T ((ResidueFourierSpec.project FullDepth x.1, L), x.2.2) := by
    funext h i
    simp only [JointModelSpec.jointProjectedSample, JointModelSpec.jointSignalWord,
      Pi.mul_apply, frozenWord, hei, hphase i]
    exact congrArg (fun z => (ResidueSpec.localFactorPath (a.χ i) (a.w i) x.1 h * z) *
      x.2.2 h i) (congrFun (hp i) h)
  exact Prod.ext htop hword

private theorem prodInterchange {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B)
    (ξ : Measure C) (ζ : Measure D) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ξ] [IsFiniteMeasure ζ] :
    MeasurePreserving (fun x : (A × B) × (C × D) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μ.prod ν).prod (ξ.prod ζ)) ((μ.prod ξ).prod (ν.prod ζ)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ξ.prod ζ)
  have h₂ := (MeasurePreserving.id μ).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν ξ ζ))
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ξ)).prod (MeasurePreserving.id ζ))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ξ ν ζ)
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ξ (ν.prod ζ))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private abbrev NoisePath := Path (Torus (b + l))
private abbrev noisePathLaw : Measure (NoisePath (b := b) (l := l)) :=
  (ShiftLimits.ProcessSpec.iid (jointNoiseLaw a) : Measure _)

private abbrev Extras := ResidueSpec.ProfiniteInt × NoisePath (b := b) (l := l)
private def extrasLaw : ProbabilityMeasure (Extras (b := b) (l := l)) :=
  ⟨ResidueSpec.residueHaar.prod (noisePathLaw a), inferInstance⟩

private theorem originalRearrangement :
    MeasurePreserving
      (fun x : JointModelSample a => ((x.2.1.1, (x.1, x.2.2)), anglesOf a x.2.1.2))
      (jointModelInputLaw a : Measure _)
      ((positionMeasure.prod (extrasLaw a : Measure _)).prod
        (Measure.pi fun i => (row a i).angleMeasure)) := by
  let Z := ResidueSpec.residueHaar
  let U := positionMeasure
  let V := (jointLowerAngleLaw a : Measure (JointLowerAngles a))
  let G := noisePathLaw a
  have h₁ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc Z (U.prod V) G)
  have h₂ := (Measure.measurePreserving_swap (μ := Z) (ν := U.prod V)).prod (MeasurePreserving.id G)
  have h₃ := measurePreserving_prodAssoc U V (Z.prod G)
  have h₄ := (MeasurePreserving.id U).prod
    (Measure.measurePreserving_swap (μ := V) (ν := Z.prod G))
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc U (Z.prod G) V)
  have h₆ := (MeasurePreserving.id (U.prod (Z.prod G))).prod (anglesOf_preserves a)
  -- Associate after exchanging the two initial blocks.
  have h₇ := measurePreserving_prodAssoc (U.prod V) Z G
  exact h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₇.comp (h₂.comp h₁)))))

private theorem flattenLower :
    MeasurePreserving (fun z : (i : Fin (b + l)) → Fin (degrees a i) → Circle =>
      fun j : LowerIndex (degrees a) => z j.1 j.2)
      (Measure.pi fun i => (row a i).lowerMeasure)
      (Measure.pi fun _ : LowerIndex (degrees a) => TopLawSpec.haar) := by
  let f : ((i : Fin (b + l)) → Fin (degrees a i) → Circle) → Lower (degrees a) :=
    Sigma.uncurry
  have hf : Measurable f := measurable_sigmaUncurry
  have (i : Fin (b + l)) : IsProbabilityMeasure (row a i).lowerMeasure := by
    unfold PhaseModel.lowerMeasure
    infer_instance
  refine ⟨hf, (Measure.pi_eq fun S hS => ?_).symm⟩
  change ((Measure.pi fun i => (row a i).lowerMeasure).map f) (Set.univ.pi S) = _
  rw [Measure.map_apply hf (MeasurableSet.pi Set.countable_univ fun j _ => hS j)]
  rw [show f ⁻¹' Set.univ.pi S = Set.univ.pi fun i => Set.univ.pi fun j => S ⟨i, j⟩ by
    ext z
    simp only [f, Sigma.uncurry, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Sigma.forall]]
  change (Measure.pi fun i : Fin (b + l) =>
    Measure.pi fun _ : Fin (degrees a i) => TopLawSpec.haar)
      (Set.univ.pi fun i => Set.univ.pi fun j => S ⟨i, j⟩) = _
  rw [Measure.pi_pi, Fintype.prod_sigma]
  simp_rw [Measure.pi_pi]
private theorem productSplit {I : Type*} [Fintype I] {B : I → Type*}
    [∀ i, MeasurableSpace (B i)] (μ : Measure Circle) (ν : ∀ i, Measure (B i))
    [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun x : (∀ i, Circle × B i) => ((fun i => (x i).1), fun i => (x i).2))
      (Measure.pi fun i => μ.prod (ν i)) ((Measure.pi fun _ : I => μ).prod (Measure.pi ν)) := by
  classical
  let split (x : ∀ i, Circle × B i) := ((fun i => (x i).1), fun i => (x i).2)
  have hs : Measurable split :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  refine ⟨hs, ?_⟩
  refine (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi
    isPiSystem_pi isPiSystem_pi (Measure.FiniteSpanningSetsIn.pi fun _ : I => μ.toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn) ?_).symm
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    have hsS : MeasurableSet (Set.univ.pi S) :=
      MeasurableSet.pi Set.countable_univ fun i hi => hS i hi
    have htT : MeasurableSet (Set.univ.pi T) :=
      MeasurableSet.pi Set.countable_univ fun i hi => hT i hi
    rw [Measure.map_apply hs (hsS.prod htT)]
    rw [show split ⁻¹' (Set.univ.pi S ×ˢ Set.univ.pi T) =
        Set.univ.pi (fun i => S i ×ˢ T i) by
      ext x
      simp [split, Set.mem_pi, forall_and]]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Finset.prod_mul_distrib]

private theorem seedRearrangement :
    MeasurePreserving
      (fun x : (ℝ × Extras (b := b) (l := l)) × Coords a =>
        ((x.1.1, fun i => (x.2 i).1),
          ((ResidueFourierSpec.project FullDepth x.1.2.1, fun j => (x.2 j.1).2 j.2),
            x.1.2.2)))
      ((positionMeasure.prod (extrasLaw a : Measure _)).prod
        (Measure.pi fun i => TopLawSpec.haar.prod (row a i).lowerMeasure))
      ((topSeeds a).prod (rawLaw a)) := by
  let Z := ResidueSpec.residueHaar
  let Z' := ResidueFourierSpec.haar FullDepth
  let U := positionMeasure
  let H := seedMeasure (b + l)
  let G := noisePathLaw a
  let L := Measure.pi fun i => (row a i).lowerMeasure
  let L' := Measure.pi fun _ : LowerIndex (degrees a) => TopLawSpec.haar
  have (i : Fin (b + l)) : IsProbabilityMeasure (row a i).lowerMeasure := by
    unfold PhaseModel.lowerMeasure
    infer_instance
  have hsplit := productSplit TopLawSpec.haar (fun i : Fin (b + l) => (row a i).lowerMeasure)
  have hz : MeasurePreserving (ResidueFourierSpec.project FullDepth) Z Z' :=
    ⟨(continuous_project FullDepth).measurable, rfl⟩
  have h₁ := (MeasurePreserving.id (U.prod (Z.prod G))).prod hsplit
  have h₂ := prodInterchange U (Z.prod G) H L
  have h₃ := (MeasurePreserving.id (U.prod H)).prod
    ((MeasurePreserving.id (Z.prod G)).prod (flattenLower a))
  have h₄ := (MeasurePreserving.id (U.prod H)).prod (measurePreserving_prodAssoc Z G L')
  have h₅ := (MeasurePreserving.id (U.prod H)).prod
    (hz.prod (Measure.measurePreserving_swap (μ := G) (ν := L')))
  have h₆ := (MeasurePreserving.id (U.prod H)).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc Z' L' G))
  exact h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))

theorem frozenWordLaw : frozenWordLawStatement := by
  intro s b l a e he hei
  let R := Extras (b := b) (l := l)
  let base := positionMeasure.prod (extrasLaw a : Measure R)
  let out : (ℝ × R) × Coords a → Torus (b + l) × Raw a := fun x =>
    (fun i => (x.2 i).1,
      ((ResidueFourierSpec.project FullDepth x.1.2.1, fun j => (x.2 j.1).2 j.2), x.1.2.2))
  let observe : Torus (b + l) × Raw a → Torus (b + l) × Path (Torus (b + l)) :=
    fun x => (x.1, frozenWord a e x.1 x.2)
  let ins : (ℝ × R) × Angles a → (ℝ × R) × Coords a :=
    fun x => (x.1, fun i => (row a i).coordinates x.1.1 (x.2 i))
  let seeds : (ℝ × R) × Coords a → (ℝ × R) × Coords a :=
    fun x => (x.1, fun i => ((row a i).sampleTop x.1.1 (x.2 i).1, (x.2 i).2))
  have hmOut : Measurable out := by
    have hpair (i : Fin (b + l)) : Measurable (fun x : (ℝ × R) × Coords a => x.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hz : Measurable (fun x : (ℝ × R) × Coords a =>
        ResidueFourierSpec.project FullDepth x.1.2.1) :=
      (continuous_project FullDepth).measurable.comp measurable_fst.snd.fst
    have hlower : Measurable (fun x : (ℝ × R) × Coords a =>
        fun j : LowerIndex (degrees a) => (x.2 j.1).2 j.2) :=
      Measurable.of_eval fun j => (measurable_pi_apply j.2).comp (hpair j.1).snd
    exact (Measurable.of_eval fun i => (hpair i).fst).prodMk
      ((hz.prodMk hlower).prodMk measurable_fst.snd.snd)
  have hmObserve : Measurable observe := measurableFrozenFamily a he.measurable
  have hmIns : Measurable ins := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
    let X := (ℝ × R) × Angles a
    let f : X → ℝ × (Fin (row a i).angleCount → ℝ) := fun x => (x.1.1, x.2 i)
    let g : ℝ × (Fin (row a i).angleCount → ℝ) → Circle × (Fin (row a i).degree → Circle) :=
      fun x => (row a i).coordinates x.1 x.2
    have hf : Measurable f :=
      measurable_fst.fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hg : Measurable g := measurable_modelCoordinates (row a i)
    change Measurable (g ∘ f)
    exact hg.comp hf
  have hmSeeds : Measurable seeds := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
    let X := (ℝ × R) × Coords a
    let f : X → ℝ × Circle := fun x => (x.1.1, (x.2 i).1)
    let g : ℝ × Circle → Circle := fun x => (row a i).sampleTop x.1 x.2
    have hf : Measurable f := measurable_fst.fst.prodMk (((measurable_pi_apply i).comp measurable_snd).fst)
    have hg : Measurable g := measurable_sampleTop (row a i)
    have hbot : Measurable (fun x : X => (x.2 i).2) :=
      ((measurable_pi_apply i).comp measurable_snd).snd
    change Measurable (fun x : X => ((g ∘ f) x, (x.2 i).2))
    exact (hg.comp hf).prodMk hbot
  let rearrange : JointModelSample a → (ℝ × R) × Angles a :=
    fun x => ((x.2.1.1, (x.1, x.2.2)), anglesOf a x.2.1.2)
  let fromAngles := base.prod (Measure.pi fun i => (row a i).angleMeasure)
  let fromSeeds := base.prod (Measure.pi fun i => TopLawSpec.haar.prod (row a i).lowerMeasure)
  let groupSeeds : (ℝ × R) × Coords a → (ℝ × Torus (b + l)) × Raw a := fun x =>
    ((x.1.1, fun i => (x.2 i).1),
      ((ResidueFourierSpec.project FullDepth x.1.2.1, fun j => (x.2 j.1).2 j.2), x.1.2.2))
  let applyTops : (ℝ × Torus (b + l)) × Raw a → Torus (b + l) × Raw a :=
    Prod.map (sampleTops a) id
  have hre : MeasurePreserving rearrange (jointModelInputLaw a : Measure _) fromAngles :=
    originalRearrangement a
  have hr : MeasurePreserving groupSeeds fromSeeds ((topSeeds a).prod (rawLaw a)) :=
    seedRearrangement a
  have hins : fromAngles.map ins = fromSeeds.map seeds :=
    jointPhaseModelCoefficientLaw (b + l) (row a) R (extrasLaw a)
  have hfun : (fun x : JointModelSample a => (inputTops a x, (jointProjectedSample a x).2.2)) =
      (observe ∘ out) ∘ ins ∘ rearrange := funext (frozenEmbedding a e hei)
  have hmApply : Measurable applyTops := (measurableTops a).prodMap measurable_id
  have hseed : (observe ∘ out) ∘ seeds = observe ∘ applyTops ∘ groupSeeds := rfl
  have hp : ((topSeeds a).prod (rawLaw a)).map applyTops = (topLaw a).prod (rawLaw a) := by
    simpa only [topLaw, Measure.map_id] using
      (Measure.map_prod_map (topSeeds a) (rawLaw a) (measurableTops a)
        (measurable_id : Measurable (@id (Raw a)))).symm
  rw [hfun, ← Measure.map_map (hmObserve.comp hmOut) (hmIns.comp hre.measurable),
    ← Measure.map_map hmIns hre.measurable, hre.map_eq, hins,
    Measure.map_map (hmObserve.comp hmOut) hmSeeds, hseed,
    ← Measure.map_map hmObserve (hmApply.comp hr.measurable),
    ← Measure.map_map hmApply hr.measurable, hr.map_eq, hp]

end
end ComplexShiftLimits.JointErgodic
