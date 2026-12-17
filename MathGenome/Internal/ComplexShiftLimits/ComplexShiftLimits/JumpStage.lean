import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpStage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoissonPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.OldPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal

namespace ComplexShiftLimits

noncomputable section

open JumpStageSpec

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
open ShiftSpec (Positive Phase Path uniformPrefix)
open ResidueSpec (ProfiniteInt residueHaar ModelCharacter characterStar localFactorPath
  AdmissiblePhase centreRotation extendedValuation valuation translate)
open PoissonPrimesSpec (Separated firstHitCount countVector poissonVector)
open OldPrimesSpec (targetTime discrepancy)
open PolynomialSpec (polynomialPhasePositionLaw)

private def markedPhase {ι : Type} [Fintype ι] (u : ι → ℝ)
    (B : ι → Finset Nat.Primes) : Phase :=
  ShiftSpec.ofPrimeValues (primeMark u B)

private def idealPhase {ι : Type} [Fintype ι] (χ : ModelCharacter) (w : Phase)
    (t : ℝ) (u : ι → ℝ) (B : ι → Finset Nat.Primes) : Phase :=
  characterStar χ * w * ShiftSpec.twist t * markedPhase u B

private theorem idealPhase_prime {ι : Type} [Fintype ι] (χ : ModelCharacter) (w : Phase)
    (t : ℝ) (u : ι → ℝ) (B : ι → Finset Nat.Primes) (p : ℕ) (hp : p.Prime) :
    idealPhase χ w t u B p = characterStar χ p * w p * ShiftSpec.twist t p * primeMark u B p := by
  change _ * _ * _ * ShiftSpec.ofPrimeValues (primeMark u B) p = _
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]

private theorem primeMark_eq_one {ι : Type} [Fintype ι] (u : ι → ℝ)
    (B : ι → Finset Nat.Primes) {p : Nat.Primes} (h : ∀ i, p ∉ B i) :
    primeMark u B p.val = 1 := by
  classical
  unfold primeMark
  apply Finset.prod_eq_one
  intro i _
  rw [dite_eq_left p.property]
  exact ite_eq_right (h i)

private theorem oldDiscrepancy {ι : Type} [Fintype ι] (χ : ModelCharacter) (w : Phase)
    (t : ℝ) (u : ι → ℝ) (B : ι → Finset Nat.Primes) (B₀ : ℕ) (old : ℕ → Circle)
    (hB : ∀ i p, p ∈ B i → B₀ < p.val) :
    discrepancy B₀ old (idealPhase χ w t u B) =
      discrepancy B₀ old (fun p => characterStar χ p * w p * ShiftSpec.twist t p) := by
  unfold discrepancy
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have hpB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  rw [idealPhase_prime χ w t u B p hp', primeMark_eq_one u B
    (p := ⟨p, hp'⟩) (fun i hi => (not_lt_of_ge hpB) (hB i _ hi)), mul_one]

private def valuationWord {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) (z : ProfiniteInt) : H → Circle :=
  fun h => ∏ i, ∏ p ∈ B i, Circle.exp (u i) ^ valuation p (translate h.val z)

private theorem measurable_valuationWord {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) :
    Measurable (valuationWord H u B) := by
  apply Measurable.of_eval
  intro h
  apply Finset.measurable_prod
  intro i _
  apply Finset.measurable_prod
  intro p _
  exact (measurable_of_countable (fun k : ℕ => Circle.exp (u i) ^ k)).comp
    ((measurableValuation p).comp ((continuous_id.add continuous_const).measurable :
      Measurable (translate h.val)))

private def phaseEval (n : ℕ) : Phase →* Circle where
  toFun f := f n
  map_one' := rfl
  map_mul' _ _ := rfl

private def singleJump (p : Nat.Primes) (z : Circle) : Phase :=
  ShiftSpec.ofPrimeValues (fun q => if q = p.val then z else 1)

private theorem singleJump_apply (p : Nat.Primes) (z : Circle) (n : ℕ) :
    singleJump p z n = z ^ n.factorization p.val := by
  classical
  change (∏ q ∈ n.factorization.support,
    (if q = p.val then z else 1) ^ n.factorization q) = _
  rw [Finset.prod_eq_single p.val]
  · simp
  · intro q _ hq
    simp [hq]
  · intro hp
    have hz : n.factorization p.val = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]

private theorem markedPhase_apply {ι : Type} [Fintype ι] (u : ι → ℝ)
    (B : ι → Finset Nat.Primes) (n : ℕ) :
    markedPhase u B n =
      ∏ i, ∏ p ∈ B i, Circle.exp (u i) ^ n.factorization p.val := by
  classical
  let v : Phase := ∏ i, ∏ p ∈ B i, singleJump p (Circle.exp (u i))
  have hv (m : ℕ) : v m = ∏ i, ∏ p ∈ B i, singleJump p (Circle.exp (u i)) m := by
    change phaseEval m (∏ i, ∏ p ∈ B i, singleJump p (Circle.exp (u i))) = _
    simp only [map_prod]
    rfl
  have he : markedPhase u B = v := by
    apply ShiftLimits.Phase.ext_on_primes
    intro p hp
    rw [hv, markedPhase, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
    unfold primeMark
    simp only [dite_eq_left hp]
    apply Finset.prod_congr rfl
    intro i _
    simp only [singleJump, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
    by_cases hi : (⟨p, hp⟩ : Nat.Primes) ∈ B i
    · rw [ite_eq_left hi, Finset.prod_eq_single ⟨p, hp⟩]
      · simp
      · intro q _ hq
        exact ite_eq_right (fun h => hq (Subtype.ext h.symm))
      · exact fun h => (h hi).elim
    · rw [ite_eq_right hi]
      symm
      exact Finset.prod_eq_one fun q hq => ite_eq_right (fun h => hi ((Subtype.ext h :
        (⟨p, hp⟩ : Nat.Primes) = q).symm ▸ hq))
  rw [he, hv]
  simp_rw [singleJump_apply]

open private valuation_continuousAt weak_map_with_boundary prefix_initial_tendsto
  probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem valuationWord_continuousAt {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) (z : ProfiniteInt)
    (hz : ∀ p h, extendedValuation p (translate h z) ≠ ⊤) :
    ContinuousAt (valuationWord H u B) z := by
  apply continuousAt_pi.mpr
  intro h
  apply tendsto_finsetProd
  intro i _
  apply tendsto_finsetProd
  intro p _
  exact continuous_of_discreteTopology.continuousAt.comp
    ((valuation_continuousAt p _ (hz p h.val)).comp
      ((continuous_id.add continuous_const).continuousAt :
        ContinuousAt (translate h.val) z))

private theorem valuationWord_natCast {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) {n : ℕ}
    (hn : ∀ h : H, 0 ≤ (n : ℤ) + h.val) (h : H) :
    valuationWord H u B (n : ProfiniteInt) h =
      (markedPhase u B).circleExtend ((n : ℤ) + h.val) := by
  unfold valuationWord ShiftLimits.Phase.circleExtend
  rw [markedPhase_apply]
  have hz : translate h.val (n : ProfiniteInt) = (((n : ℤ) + h.val).toNat : ProfiniteInt) := by
    change (n : ProfiniteInt) + (h.val : ProfiniteInt) = _
    rw [← Int.cast_natCast (((n : ℤ) + h.val).toNat), Int.toNat_of_nonneg (hn h),
      Int.cast_add, Int.cast_natCast]
  rw [hz]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro q _
  exact congrArg (fun k : ℕ => Circle.exp (u i) ^ k)
    (ResidueSampling.valuationNatCast q _)

private def residueWindow {ι : Type} [Fintype ι] (H : Finset ℤ)
    (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) : ProbabilityMeasure (WindowSample H) :=
  let μ : ProbabilityMeasure ((ℝ × Path Circle) × ProfiniteInt) :=
    ⟨(polynomialPhasePositionLaw d β : Measure _).prod residueHaar, inferInstance⟩
  μ.map fun x => (x.2, x.1.1, fun h =>
    localFactorPath χ w x.2 h.val * x.1.2 h.val * valuationWord H u B x.2 h)

private theorem continuous_jumpWord {ι : Type} [Fintype ι] (H : Finset ℤ) (u : ι → ℝ) :
    Continuous (jumpWord H u) := by
  apply continuous_pi
  intro h
  exact Circle.exp.continuous.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (PiLp.continuous_apply 2 _ (i, h)))

/-- Exchange the marked coordinates of two independent Haar residues. -/
private def exchange (A : Finset Nat.Primes) : ProfiniteInt × ProfiniteInt →+
    ProfiniteInt × ProfiniteInt where
  toFun x := (fun p => if p ∈ A then x.2 p else x.1 p,
    fun p => if p ∈ A then x.1 p else x.2 p)
  map_zero' := by
    ext p <;> by_cases hp : p ∈ A <;> simp [hp]
  map_add' x y := by
    ext p <;> by_cases hp : p ∈ A <;> simp [hp]

private theorem exchange_continuous (A : Finset Nat.Primes) : Continuous (exchange A) := by
  refine (continuous_pi fun p => ?_).prodMk (continuous_pi fun p => ?_)
  · change Continuous (fun x : ProfiniteInt × ProfiniteInt =>
      if p ∈ A then x.2 p else x.1 p)
    split_ifs <;> fun_prop
  · change Continuous (fun x : ProfiniteInt × ProfiniteInt =>
      if p ∈ A then x.1 p else x.2 p)
    split_ifs <;> fun_prop

private theorem exchange_law (A : Finset Nat.Primes) :
    MeasurePreserving (exchange A) (residueHaar.prod residueHaar)
      (residueHaar.prod residueHaar) := by
  have he : Function.Involutive (exchange A) := by
    intro x
    apply Prod.ext
    · funext p
      change (if p ∈ A then (if p ∈ A then x.1 p else x.2 p) else
        (if p ∈ A then x.2 p else x.1 p)) = x.1 p
      split_ifs <;> rfl
    · funext p
      change (if p ∈ A then (if p ∈ A then x.2 p else x.1 p) else
        (if p ∈ A then x.1 p else x.2 p)) = x.2 p
      split_ifs <;> rfl
  exact AddMonoidHom.measurePreserving (exchange_continuous A) he.surjective rfl

private theorem valuationWord_exchange {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) (x : ProfiniteInt × ProfiniteInt) :
    valuationWord H u B (exchange (Finset.univ.biUnion B) x).2 =
      valuationWord H u B x.1 := by
  funext h
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : p ∈ Finset.univ.biUnion B := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
  change Circle.exp (u i) ^ ((exchange (Finset.univ.biUnion B) x).2 p +
    ResidueSpec.diagonal h.val p).valuation =
    Circle.exp (u i) ^ (x.1 p + ResidueSpec.diagonal h.val p).valuation
  rw [show (exchange (Finset.univ.biUnion B) x).2 p = x.1 p from ite_eq_left hp']

private theorem exchange_first_tendsto (A : ℕ → Finset Nat.Primes)
    (hA : ∀ p : Nat.Primes, ∀ᶠ n in atTop, p ∉ A n) (x : ProfiniteInt × ProfiniteInt) :
    Tendsto (fun n => (exchange (A n) x).1) atTop (𝓝 x.1) := by
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_const_nhds.congr'
  exact (hA p).mono fun n hn => (ite_eq_right hn).symm

private theorem integrable_bounded {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (g : Ω → E) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, ‖g x‖ ≤ M) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM)

/-- Approximate the measurable background before taking the blocks to large primes. -/
private theorem l1_approximate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : ProfiniteInt → E) (hg : Integrable g residueHaar) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : C(ProfiniteInt, E), (∫ z, ‖g z - F z‖ ∂residueHaar) < ε := by
  let f : Lp E 1 residueHaar := hg.toL1 g
  have hDense := ContinuousMap.toLp_denseRange (α := ProfiniteInt) E residueHaar ℝ
    (p := 1) (by norm_num)
  obtain ⟨F, hF⟩ := Metric.denseRange_iff.mp hDense f ε hε
  refine ⟨F, ?_⟩
  have hnorm : (∫ z, ‖g z - F z‖ ∂residueHaar) =
      ‖ContinuousMap.toLp 1 residueHaar ℝ F - f‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
    have hm : AEStronglyMeasurable (fun z => ‖g z - F z‖) residueHaar :=
      (hg.aestronglyMeasurable.sub F.continuous.measurable.aestronglyMeasurable).norm
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _) hm]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 residueHaar ℝ F) f,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) residueHaar F, Integrable.coeFn_toL1 hg] with z hsub hFz hgz
    change f z = g z at hgz
    rw [hsub, Pi.sub_apply, hFz, hgz, ← ofReal_norm, norm_sub_rev]
  rwa [hnorm, ← dist_eq_norm, dist_comm]

private theorem exchange_l1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : ProfiniteInt → E) (hg : Integrable g residueHaar) (A : ℕ → Finset Nat.Primes)
    (hA : ∀ p : Nat.Primes, ∀ᶠ n in atTop, p ∉ A n) :
    Tendsto (fun n => ∫ x, ‖g ((exchange (A n) x).1) - g x.1‖
      ∂(residueHaar.prod residueHaar)) atTop (𝓝 0) := by
  let R := residueHaar.prod residueHaar
  have hm₀ : MeasurePreserving (Prod.fst : ProfiniteInt × ProfiniteInt → ProfiniteInt)
      R residueHaar := ⟨measurable_fst, by simp [R]⟩
  have hm (n : ℕ) : MeasurePreserving (fun x => (exchange (A n) x).1) R residueHaar :=
    hm₀.comp (exchange_law (A n))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨F, hF⟩ := l1_approximate g hg (show 0 < ε / 4 by positivity)
  have hFc : Integrable (F : ProfiniteInt → E) residueHaar :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D (n : ℕ) (x : ProfiniteInt × ProfiniteInt) : ℝ :=
    ‖F ((exchange (A n) x).1) - F x.1‖
  have hD : Tendsto (fun n => ∫ x, D n x ∂R) atTop (𝓝 0) := by
    have hDm (n : ℕ) : AEStronglyMeasurable (D n) R :=
      ((F.continuous.comp ((exchange_continuous (A n)).fst)).sub
        (F.continuous.comp continuous_fst)).norm.measurable.aestronglyMeasurable
    have hD' := tendsto_integral_of_dominated_convergence (μ := R)
      (F := D) (f := fun _ => (0 : ℝ)) (fun _ => 2 * ‖F‖) hDm
      (integrable_const _)
      (fun n => Eventually.of_forall fun x =>
        by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by
          linarith [F.norm_coe_le_norm ((exchange (A n) x).1), F.norm_coe_le_norm x.1]))
      (Eventually.of_forall fun x => by
        have hx := F.continuous.continuousAt.tendsto.comp (exchange_first_tendsto A hA x)
        simpa [D, Function.comp_def] using (hx.sub (tendsto_const_nhds (x := F x.1))).norm)
    simpa using hD'
  filter_upwards [hD.eventually_lt_const (show 0 < ε / 2 by positivity)] with n hn
  have hIg := ((hm n).map_eq.symm ▸ hg : Integrable g (Measure.map _ R)).comp_measurable (hm n).measurable
  have hJg := (hm₀.map_eq.symm ▸ hg : Integrable g (Measure.map _ R)).comp_measurable hm₀.measurable
  have hIF := ((hm n).map_eq.symm ▸ hFc : Integrable (F : ProfiniteInt → E) (Measure.map _ R)).comp_measurable (hm n).measurable
  have hJF := (hm₀.map_eq.symm ▸ hFc : Integrable (F : ProfiniteInt → E) (Measure.map _ R)).comp_measurable hm₀.measurable
  have hmono := integral_mono ((hIg.sub hJg).norm)
    (((hIg.sub hIF).norm.add (hIF.sub hJF).norm).add (hJF.sub hJg).norm)
    (fun x => by
      simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
      exact (norm_sub_le_norm_sub_add_norm_sub (g ((exchange (A n) x).1))
        (F ((exchange (A n) x).1)) (g x.1)).trans
        (by linarith [norm_sub_le_norm_sub_add_norm_sub (F ((exchange (A n) x).1)) (F x.1) (g x.1)]))
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at hmono
  have hIgF : Integrable (fun x => ‖g ((exchange (A n) x).1) - F ((exchange (A n) x).1)‖) R :=
    (hIg.sub hIF).norm
  have hFF : Integrable (fun x => ‖F ((exchange (A n) x).1) - F x.1‖) R :=
    (hIF.sub hJF).norm
  have hFg : Integrable (fun x => ‖F x.1 - g x.1‖) R := (hJF.sub hJg).norm
  have hsplit : (∫ x, ‖g ((exchange (A n) x).1) - g x.1‖ ∂R) ≤
      (∫ x, ‖g ((exchange (A n) x).1) - F ((exchange (A n) x).1)‖ ∂R) +
      (∫ x, D n x ∂R) + (∫ x, ‖F x.1 - g x.1‖ ∂R) :=
    hmono.trans_eq ((integral_add (hIgF.add hFF) hFg).trans
      (congrArg (fun a : ℝ => a + ∫ x, ‖F x.1 - g x.1‖ ∂R) (integral_add hIgF hFF)))
  have hE₁ : (∫ x, ‖g ((exchange (A n) x).1) - F ((exchange (A n) x).1)‖ ∂R) =
      ∫ z, ‖g z - F z‖ ∂residueHaar :=
    by rw [← (hm n).map_eq, integral_map (hm n).measurable.aemeasurable (by
      rw [(hm n).map_eq]; exact (hg.sub hFc).norm.aestronglyMeasurable)]
  have hE₂ : (∫ x, ‖F x.1 - g x.1‖ ∂R) = ∫ z, ‖g z - F z‖ ∂residueHaar := by
    simp_rw [norm_sub_rev (F _) (g _)]
    rw [← hm₀.map_eq, integral_map hm₀.measurable.aemeasurable (by
      rw [hm₀.map_eq]; exact (hg.sub hFc).norm.aestronglyMeasurable)]
  rw [hE₁, hE₂] at hsplit
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  linarith

open private circle_exp_sum from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

private def repeatSet (H : Finset ℤ) (A : Finset Nat.Primes) : Set ProfiniteInt :=
  {z | ∃ p ∈ A, ∃ h ∈ H, (2 : WithTop ℤ) ≤ extendedValuation p (translate h z)}

private theorem repeatSet_measurable (H : Finset ℤ) (A : Finset Nat.Primes) :
    MeasurableSet (repeatSet H A) := by
  classical
  have he : repeatSet H A = ⋃ p : A, ⋃ h : H,
      {z | (2 : WithTop ℤ) ≤ extendedValuation p.val (translate h.val z)} := by
    ext z
    simp [repeatSet, Subtype.exists]
  rw [he]
  apply MeasurableSet.iUnion
  intro pp
  apply MeasurableSet.iUnion
  intro hh
  let p : Nat.Primes := pp.val
  let h : ℤ := hh.val
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  have he : {z | (2 : WithTop ℤ) ≤ extendedValuation p (translate h z)} =
      (fun z => ResidueSpec.residue (p.val ^ 2) (translate h z)) ⁻¹' {0} := by
    ext z
    exact leExtendedValuationIffResidueZero p _ 2
  rw [he]
  exact ((OrdinaryV89.ProfiniteInt.continuous_residue _).comp
    (continuous_id.add continuous_const)).measurable (measurableSet_singleton _)

private theorem valuationWord_eq_first {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) {z : ProfiniteInt}
    (hz : z ∉ repeatSet H (Finset.univ.biUnion B)) :
    valuationWord H u B z = jumpWord H u (countVector H B z) := by
  classical
  funext h
  have hterm (i : ι) (p : Nat.Primes) (hp : p ∈ B i) :
      valuation p (translate h.val z) =
        (letI : NeZero p.val := ⟨p.property.ne_zero⟩
        if ResidueSpec.residue p.val (translate h.val z) = 0 then 1 else 0) := by
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    have hp' : p ∈ Finset.univ.biUnion B := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
    have hv : ¬ (2 : WithTop ℤ) ≤ extendedValuation p (translate h.val z) :=
      fun hv => hz ⟨p, hp', h.val, h.property, hv⟩
    have hq : (translate h.val z) p ≠ 0 := fun he =>
      hv (show (2 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h.val z) by
        rw [extendedValuationAtZero p _ he]; exact le_top)
    have hcv := extendedValuationOfNonzero p (translate h.val z) hq
    have h1 : (1 : WithTop ℤ) ≤ extendedValuation p (translate h.val z) ↔
        ResidueSpec.residue p.val (translate h.val z) = 0 := by
      change (1 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h.val z) ↔ _
      have heq (a b : ℕ) (hab : a = b) [NeZero a] [NeZero b] :
          ResidueSpec.residue a (translate h.val z) = 0 ↔
            ResidueSpec.residue b (translate h.val z) = 0 := by
        subst b
        rfl
      exact (leExtendedValuationIffResidueZero p (translate h.val z) 1).trans
        (heq _ _ (pow_one (p.val)))
    have hlt : valuation p (translate h.val z) < 2 := by
      have hh : ¬ (2 : WithTop ℤ) ≤ ((valuation p (translate h.val z) : ℤ) : WithTop ℤ) :=
        fun hle => hv (show (2 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h.val z) from hcv.symm ▸ hle)
      exact lt_of_not_ge fun hle => hh (by
        change ((2 : ℤ) : WithTop ℤ) ≤ _
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hle))
    by_cases he : ResidueSpec.residue p.val (translate h.val z) = 0
    · rw [ite_eq_left he]
      have hle := h1.mpr he
      change (1 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h.val z) at hle
      rw [hcv] at hle
      have hl : 1 ≤ valuation p (translate h.val z) := by
        have hh : (1 : ℤ) ≤ (valuation p (translate h.val z) : ℤ) :=
          WithTop.coe_le_coe.mp hle
        exact_mod_cast hh
      omega
    · rw [ite_eq_right he]
      by_contra hh
      apply he
      apply h1.mp
      change (1 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h.val z)
      rw [hcv]
      have hl : 1 ≤ valuation p (translate h.val z) := by omega
      change ((1 : ℤ) : WithTop ℤ) ≤ _
      exact WithTop.coe_le_coe.mpr (by exact_mod_cast hl)
  change (∏ i, ∏ p ∈ B i, Circle.exp (u i) ^ valuation p (translate h.val z)) =
    Circle.exp (∑ i, u i * (firstHitCount (B i) h.val z : ℝ))
  rw [circle_exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, Circle.exp_natCast_mul]
  unfold firstHitCount
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact congrArg (fun n : ℕ => Circle.exp (u i) ^ n) (hterm i p hp)

private theorem repeatSet_mass_tendsto {ι : Type} [Fintype ι] (H : Finset ℤ)
    (B : ℕ → ι → Finset Nat.Primes) (b : ι → ℝ≥0)
    (hdis : ∀ n, Pairwise (fun i j => Disjoint (B n i) (B n j)))
    (hlarge : ∀ n i p, p ∈ B n i → n < p.val)
    (hrates : ∀ i, Tendsto (fun n => ∑ p ∈ B n i, (p.val : ℝ)⁻¹) atTop (𝓝 (b i : ℝ))) :
    Tendsto (fun n => residueHaar.real (repeatSet H (Finset.univ.biUnion (B n)))) atTop (𝓝 0) := by
  classical
  let M (n : ℕ) := ∑ i, ∑ p ∈ B n i, (p.val : ℝ)⁻¹
  have hm : Tendsto M atTop (𝓝 (∑ i, (b i : ℝ))) := tendsto_finsetSum _ fun i _ => hrates i
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => (H.card : ℝ) * (((n : ℝ) + 1)⁻¹ * M n))
    (by simpa using (hi.mul hm).const_mul (H.card : ℝ)) (fun n => ENNReal.toReal_nonneg) ?_
  intro n
  let A := Finset.univ.biUnion (B n)
  have hp₀ (p : Nat.Primes) : (p.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hp (p : Nat.Primes) : ((p.val : ℝ≥0∞) ^ 2)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (hp₀ p))
  have hfin : (H.card : ℝ≥0∞) * ∑ p ∈ A, ((p.val : ℝ≥0∞) ^ 2)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.mpr fun p _ => hp p)
  have hbound := ENNReal.toReal_mono hfin (PoissonPrimes.higherValuationBound H A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum (fun p _ => hp p)] at hbound
  simp_rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsum : (∑ p ∈ A, (p.val : ℝ)⁻¹) = M n := by
    exact Finset.sum_biUnion (fun i _ j _ hij => hdis n hij)
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hpA
  obtain ⟨i, _, hip⟩ := Finset.mem_biUnion.mp hpA
  have hp' : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hnp : (n : ℝ) + 1 ≤ p.val := by
    exact_mod_cast Nat.succ_le_of_lt (hlarge n i p hip)
  rw [pow_two, mul_inv]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) hnp) (inv_nonneg.mpr hp'.le)

private theorem integral_difference_on {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : Ω → ℂ} (hF : Integrable F μ) (hG : Integrable G μ)
    {s : Set Ω} (hs : MeasurableSet s) {C : ℝ}
    (hbound : ∀ x, ‖F x - G x‖ ≤ C) (he : ∀ x ∉ s, F x = G x) :
    ‖(∫ x, F x ∂μ) - ∫ x, G x ∂μ‖ ≤ C * μ.real s := by
  rw [← integral_sub hF hG]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := (integrable_const C : Integrable (fun _ : Ω => C) μ).indicator hs
  calc
    _ ≤ ∫ x, s.indicator (fun _ : Ω => C) x ∂μ := integral_mono (hF.sub hG).norm hI fun x => by
      by_cases hx : x ∈ s
      · simpa [Set.indicator_of_mem hx] using hbound x
      · simp [Set.indicator_of_notMem hx, he x hx]
    _ = _ := by rw [integral_indicator_const C hs, smul_eq_mul, mul_comm]

private def wordLaw (H : Finset ℤ) (G : ProfiniteInt → (H → Circle)) :
    ProbabilityMeasure (H → Circle) :=
  ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) G

open private measurableCountVector from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoissonPrimes

set_option maxHeartbeats 1000000 in
private theorem valuationLaw_tendsto {ι : Type} [Fintype ι] (H : Finset ℤ) (u : ι → ℝ)
    (B : ℕ → ι → Finset Nat.Primes) (b : ι → ℝ≥0)
    (hdis : ∀ n, Pairwise (fun i j => Disjoint (B n i) (B n j)))
    (hlarge : ∀ n i p, p ∈ B n i → n < p.val)
    (hrates : ∀ i, Tendsto (fun n => ∑ p ∈ B n i, (p.val : ℝ)⁻¹) atTop (𝓝 (b i : ℝ)))
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (ι × H)))
    (hμ : ∀ n, (μ n : Measure _) = residueHaar.map (countVector H (B n)))
    (hlim : Tendsto μ atTop (𝓝 (poissonVector H b))) :
    Tendsto (fun n => wordLaw H (valuationWord H u (B n))) atTop
      (𝓝 ((poissonVector H b).map (jumpWord H u))) := by
  have hfirst := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hlim (continuous_jumpWord H u)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hfirst ⊢
  intro F
  let I (n : ℕ) := ∫ z, F (valuationWord H u (B n) z) ∂residueHaar
  let J (n : ℕ) := ∫ z, F (jumpWord H u (countVector H (B n) z)) ∂residueHaar
  have hfirst' : Tendsto J atTop (𝓝 (∫ x, F x ∂((poissonVector H b).map (jumpWord H u) : Measure (H → Circle)))) := by
    convert hfirst F using 1
    funext n
    rw [ProbabilityMeasure.toMeasure_map, hμ,
      Measure.map_map (continuous_jumpWord H u).measurable (measurableCountVector H (B n)),
      integral_map (((continuous_jumpWord H u).measurable.comp
        (measurableCountVector H (B n))).aemeasurable) F.continuous.measurable.aestronglyMeasurable]
    rfl
  have hbound (n : ℕ) : ‖I n - J n‖ ≤ 2 * ‖F‖ *
      residueHaar.real (repeatSet H (Finset.univ.biUnion (B n))) := by
    apply integral_difference_on
    · exact integrable_bounded _ (F.continuous.measurable.comp
        (measurable_valuationWord H u (B n))) ‖F‖ (fun _ => F.norm_coe_le_norm _)
    · exact integrable_bounded _ (F.continuous.measurable.comp
        ((continuous_jumpWord H u).measurable.comp (measurableCountVector H (B n))))
        ‖F‖ (fun _ => F.norm_coe_le_norm _)
    · exact repeatSet_measurable H _
    · intro z
      rw [← dist_eq_norm]
      exact F.dist_le_two_norm _ _
    · intro z hz
      rw [valuationWord_eq_first H u (B n) hz]
  have hd : Tendsto (fun n => dist (I n) (J n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (repeatSet_mass_tendsto H B b hdis hlarge hrates).const_mul (2 * ‖F‖))
      (fun _ => dist_nonneg) (fun n => ?_)
    simpa only [dist_eq_norm] using hbound n
  have hi := hfirst'.congr_dist (by simpa only [dist_comm] using hd)
  have he (n : ℕ) : (∫ x, F x ∂(wordLaw H (valuationWord H u (B n)) : Measure (H → Circle))) = I n := by
    have hmap : (wordLaw H (valuationWord H u (B n)) : Measure (H → Circle)) =
        residueHaar.map (valuationWord H u (B n)) :=
      ProbabilityMeasure.toMeasure_map (f := valuationWord H u (B n))
        (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)
    rw [hmap, integral_map (measurable_valuationWord H u (B n)).aemeasurable
        F.continuous.measurable.aestronglyMeasurable]
  simpa only [he] using hi

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private probabilityMap_id probability_map_prodAssoc from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

private theorem map_close {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure Ω) (f g : ℕ → Ω → X)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hI : ∀ n, Integrable (fun x => dist (f n x) (g n x)) (μ : Measure Ω))
    (hclose : Tendsto (fun n => ∫ x, dist (f n x) (g n x) ∂(μ : Measure Ω)) atTop (𝓝 0))
    (ν : ProbabilityMeasure X) (hlim : Tendsto (fun n => μ.map (g n)) atTop (𝓝 ν)) :
    Tendsto (fun n => μ.map (f n)) atTop (𝓝 ν) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hlim ⊢
  intro F hF hLF
  obtain ⟨M, hM⟩ := hF
  obtain ⟨L, hL⟩ := hLF
  let x₀ := f 0 (Classical.choice (nonempty_of_isProbabilityMeasure (μ : Measure Ω)))
  have hbound (x : X) : ‖F x‖ ≤ ‖F x₀‖ + M := by
    have h' := norm_sub_le_norm_sub_add_norm_sub (F x) (F x₀) 0
    rw [sub_zero, sub_zero, ← dist_eq_norm] at h'
    linarith [hM x x₀]
  have hdiff (n : ℕ) :
      dist (∫ x, F x ∂(μ.map (f n) : Measure X))
        (∫ x, F x ∂(μ.map (g n) : Measure X)) ≤
        (L : ℝ) * ∫ x, dist (f n x) (g n x) ∂(μ : Measure Ω) := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map (hf n).aemeasurable hL.continuous.measurable.aestronglyMeasurable,
      integral_map (hg n).aemeasurable hL.continuous.measurable.aestronglyMeasurable, dist_eq_norm]
    have hIF : Integrable (fun x => F (f n x)) (μ : Measure Ω) :=
      integrable_bounded _ (hL.continuous.measurable.comp (hf n)) _ (fun x => hbound (f n x))
    have hIG : Integrable (fun x => F (g n x)) (μ : Measure Ω) :=
      integrable_bounded _ (hL.continuous.measurable.comp (hg n)) _ (fun x => hbound (g n x))
    rw [← integral_sub hIF hIG, ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono (hIF.sub hIG).norm
      ((hI n).const_mul _) fun x => by rw [← dist_eq_norm]; exact hL.dist_le_mul _ _)
  refine (hlim F ⟨M, hM⟩ ⟨L, hL⟩).congr_dist ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hclose.const_mul (L : ℝ)) (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm]; exact hdiff n)

private abbrev Background (H : Finset ℤ) := ProfiniteInt × (H → Circle)

private def localWindow (H : Finset ℤ) (χ : ModelCharacter) (w : Phase) (z : ProfiniteInt) :
    Background H := (z, fun h => localFactorPath χ w z h.val)

private theorem measurable_localWindow (H : Finset ℤ) (χ : ModelCharacter) (w : Phase) :
    Measurable (localWindow H χ w) :=
  measurable_id.prodMk (Measurable.of_eval fun h =>
    (measurable_pi_apply h.val).comp (measurableLocalFactorPath χ w))

section MetricResidues

local instance : MetricSpace ProfiniteInt := TopologicalSpace.metrizableSpaceMetric _

private theorem exchange_localWindow (H : Finset ℤ) (χ : ModelCharacter) (w : Phase)
    (A : ℕ → Finset Nat.Primes) (hA : ∀ p : Nat.Primes, ∀ᶠ n in atTop, p ∉ A n) :
    Tendsto (fun n => ∫ x, dist (localWindow H χ w ((exchange (A n) x).1))
      (localWindow H χ w x.1) ∂(residueHaar.prod residueHaar)) atTop (𝓝 0) := by
  let R := residueHaar.prod residueHaar
  let Z (n : ℕ) (x : ProfiniteInt × ProfiniteInt) := dist (exchange (A n) x).1 x.1
  let D (h : H) (z : ProfiniteInt) := (localFactorPath χ w z h.val : ℂ)
  have hcoe : Measurable (fun c : Circle => (c : ℂ)) := measurable_subtype_coe
  have hDm (h : H) : Measurable (D h) := hcoe.comp
    ((measurable_pi_apply h.val).comp (measurableLocalFactorPath χ w))
  have hD (h : H) : Integrable (D h) residueHaar :=
    integrable_bounded _ (hDm h) 1
      (fun z => le_of_eq (Circle.norm_coe (localFactorPath χ w z h.val)))
  let E (n : ℕ) (h : H) (x : ProfiniteInt × ProfiniteInt) :=
    ‖D h ((exchange (A n) x).1) - D h x.1‖
  let K := Metric.diam (univ : Set ProfiniteInt)
  have hb (z z' : ProfiniteInt) : dist z z' ≤ K :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have hZ : Tendsto (fun n => ∫ x, Z n x ∂R) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := R) (F := Z)
      (f := fun _ => (0 : ℝ)) (fun _ => K)
      (fun n => ((exchange_continuous (A n)).fst.dist continuous_fst).measurable.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg dist_nonneg]
        exact hb _ _)
      (Eventually.of_forall fun x => tendsto_iff_dist_tendsto_zero.mp
        (exchange_first_tendsto A hA x))
    simpa using ht
  have hE : Tendsto (fun n => ∑ h : H, ∫ x, E n h x ∂R) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset H) (fun h _ => exchange_l1 (D h) (hD h) A hA)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => (∫ x, Z n x ∂R) + ∑ h : H, ∫ x, E n h x ∂R)
    (by simpa using hZ.add hE) (fun n => integral_nonneg fun _ => dist_nonneg) ?_
  intro n
  have iZ : Integrable (Z n) R :=
    integrable_bounded _ ((exchange_continuous (A n)).fst.dist continuous_fst).measurable K
      (fun x => by rw [Real.norm_of_nonneg dist_nonneg]; exact hb _ _)
  have iE (h : H) : Integrable (E n h) R := by
    have hm : Measurable (D h) := hDm h
    apply integrable_bounded _ ((hm.comp (exchange_continuous (A n)).fst.measurable).sub
      (hm.comp measurable_fst)).norm 2
    intro x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by norm_num [D])
  have hpoint (x : ProfiniteInt × ProfiniteInt) :
      dist (localWindow H χ w ((exchange (A n) x).1)) (localWindow H χ w x.1) ≤
        Z n x + ∑ h, E n h x := by
    rw [Prod.dist_eq, max_le_iff]
    have hnon : 0 ≤ ∑ h, E n h x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨le_add_of_nonneg_right hnon, (dist_pi_le_iff hnon).2
      (fun h => ?_) |>.trans (le_add_of_nonneg_left dist_nonneg)⟩
    change dist ((D h ((exchange (A n) x).1))) (D h x.1) ≤ _
    rw [dist_eq_norm]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (D i ((exchange (A n) x).1) - D i x.1))
      (Finset.mem_univ h)
  change (∫ x, dist (localWindow H χ w ((exchange (A n) x).1)) (localWindow H χ w x.1) ∂R) ≤
    (∫ x, Z n x ∂R) + ∑ h : H, ∫ x, E n h x ∂R
  have hsum : Integrable (fun x => ∑ h : H, E n h x) R :=
    integrable_finsetSum _ (fun h _ => iE h)
  have he : (∫ x, (Z n x + ∑ h : H, E n h x) ∂R) =
      (∫ x, Z n x ∂R) + ∑ h : H, ∫ x, E n h x ∂R :=
    (integral_add iZ hsum).trans (congrArg (fun a : ℝ => (∫ x, Z n x ∂R) + a)
      (integral_finsetSum _ (fun h _ => iE h)))
  refine (integral_mono ?_ (iZ.add hsum) hpoint).trans_eq he
  exact integrable_bounded _ (((measurable_localWindow H χ w).comp
    (exchange_continuous (A n)).fst.measurable).dist
      ((measurable_localWindow H χ w).comp measurable_fst))
    (Metric.diam (univ : Set (Background H))) (fun x => by
      rw [Real.norm_of_nonneg dist_nonneg]
      exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))

private abbrev PositionWord (H : Finset ℤ) := ℝ × (H → Circle)
private abbrev WindowInput (H : Finset ℤ) := (Background H × (H → Circle)) × PositionWord H

private def positionWord (H : Finset ℤ) (x : ℝ × Path Circle) : PositionWord H :=
  (x.1, fun h => x.2 h.val)

private theorem continuous_positionWord (H : Finset ℤ) : Continuous (positionWord H) :=
  continuous_fst.prodMk (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd)

private def windowRead (H : Finset ℤ) (x : WindowInput H) : WindowSample H :=
  (x.1.1.1, x.2.1, fun h => x.1.1.2 h * x.2.2 h * x.1.2 h)

private theorem continuous_windowRead (H : Finset ℤ) : Continuous (windowRead H) := by
  refine continuous_fst.fst.fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun h => ?_))
  exact (((continuous_apply h).comp continuous_fst.fst.snd).mul
    ((continuous_apply h).comp continuous_snd.snd)).mul
      ((continuous_apply h).comp continuous_fst.snd)

set_option maxHeartbeats 1400000 in
private theorem residueWindows_tendsto {ι : Type} [Fintype ι] (H : Finset ℤ)
    (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (u : ι → ℝ) (B : ℕ → ι → Finset Nat.Primes) (b : ι → ℝ≥0)
    (hA : ∀ p : Nat.Primes, ∀ᶠ n in atTop, p ∉ Finset.univ.biUnion (B n))
    (hnoise : Tendsto (fun n => wordLaw H (valuationWord H u (B n))) atTop
      (𝓝 ((poissonVector H b).map (jumpWord H u)))) :
    Tendsto (fun n => residueWindow H χ w d β u (B n)) atTop
      (𝓝 (modelWindow H χ w d β u b)) := by
  classical
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let ν := polynomialPhasePositionLaw d β
  let Q := ν.map (positionWord H)
  let μ := (R.prod R).prod Q
  let G := localWindow H χ w
  let W (n : ℕ) := valuationWord H u (B n)
  let A (n : ℕ) := Finset.univ.biUnion (B n)
  let F (n : ℕ) (x : (ProfiniteInt × ProfiniteInt) × PositionWord H) : WindowInput H :=
    ((G x.1.1, W n x.1.1), x.2)
  let F' (n : ℕ) (x : (ProfiniteInt × ProfiniteInt) × PositionWord H) : WindowInput H :=
    ((G (exchange (A n) x.1).1, W n x.1.1), x.2)
  have hG := measurable_localWindow H χ w
  have hW (n : ℕ) := measurable_valuationWord H u (B n)
  have hF (n : ℕ) : Measurable (F n) :=
    ((hG.comp measurable_fst.fst).prodMk ((hW n).comp measurable_fst.fst)).prodMk measurable_snd
  have hF' (n : ℕ) : Measurable (F' n) :=
    ((hG.comp ((exchange_continuous (A n)).fst.measurable.comp measurable_fst)).prodMk
      ((hW n).comp measurable_fst.fst)).prodMk measurable_snd
  -- In the exchanged pair, the background reads the first residue and the
  -- same marks read the second residue. The two residues remain independent.
  have hind (n : ℕ) : μ.map (F' n) = ((R.map G).prod (wordLaw H (W n))).prod Q := by
    rw [wordLaw]
    change μ.map (F' n) = ((R.map G).prod (R.map (W n))).prod Q
    rw [ProbabilityMeasure.map_prod_map _ _ hG (hW n)]
    have hm := ProbabilityMeasure.map_prod_map (R.prod R) Q (hG.prodMap (hW n))
      (measurable_id (α := PositionWord H))
    rw [probabilityMap_id] at hm
    rw [hm]
    let J := Prod.map (Prod.map G (W n)) (id : PositionWord H → PositionWord H)
    let E := Prod.map (exchange (A n)) (id : PositionWord H → PositionWord H)
    have hJ : Measurable J := (hG.prodMap (hW n)).prodMap measurable_id
    have hE : Measurable E := (exchange_continuous (A n)).measurable.prodMap measurable_id
    have heμ : μ.map E = μ := by
      have hswap : (R.prod R).map (exchange (A n)) = R.prod R :=
        Subtype.ext ((ProbabilityMeasure.toMeasure_map _).trans (exchange_law (A n)).map_eq)
      rw [← ProbabilityMeasure.map_prod_map _ _ (exchange_continuous (A n)).measurable
        (measurable_id (α := PositionWord H)), probabilityMap_id, hswap]
    change μ.map (F' n) = μ.map J
    rw [← heμ, probability_map_comp _ hE hJ]
    congr 1
    funext x
    change ((G (exchange (A n) x.1).1, W n x.1.1), x.2) =
      ((G (exchange (A n) x.1).1, W n (exchange (A n) x.1).2), x.2)
    have he := valuationWord_exchange H u (B n) x.1
    change W n (exchange (A n) x.1).2 = W n x.1.1 at he
    rw [he]
  let V := (poissonVector H b).map (jumpWord H u)
  have hprod : Tendsto (fun n => μ.map (F' n)) atTop (𝓝 (((R.map G).prod V).prod Q)) := by
    simp_rw [hind]
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hnoise)).prodMk_nhds tendsto_const_nhds)
  have hd (n : ℕ) (x : (ProfiniteInt × ProfiniteInt) × PositionWord H) :
      dist (F n x) (F' n x) = dist (G (exchange (A n) x.1).1) (G x.1.1) := by
    simp [F, F', Prod.dist_eq, dist_comm, dist_nonneg]
  have hI (n : ℕ) : Integrable (fun x => dist (F n x) (F' n x)) (μ : Measure _) := by
    simp_rw [hd]
    apply integrable_bounded _ ((((hG.comp (exchange_continuous (A n)).fst.measurable).dist
      (hG.comp measurable_fst))).comp measurable_fst)
      (Metric.diam (univ : Set (Background H)))
    intro x
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg dist_nonneg]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have hclose : Tendsto (fun n => ∫ x, dist (F n x) (F' n x) ∂(μ : Measure _)) atTop (𝓝 0) := by
    simp_rw [hd]
    change Tendsto (fun n => ∫ x, dist (G (exchange (A n) x.1).1) (G x.1.1)
      ∂((residueHaar.prod residueHaar).prod (Q : Measure (PositionWord H)))) atTop (𝓝 0)
    have he (n : ℕ) : (∫ x, dist (G (exchange (A n) x.1).1) (G x.1.1)
        ∂((residueHaar.prod residueHaar).prod (Q : Measure (PositionWord H)))) =
        ∫ x, dist (G (exchange (A n) x).1) (G x.1) ∂(residueHaar.prod residueHaar) := by
      have hh := integral_fun_fst (μ := residueHaar.prod residueHaar)
        (ν := (Q : Measure (PositionWord H))) (fun x => dist (G (exchange (A n) x).1) (G x.1))
      simpa using hh
    simpa only [he] using exchange_localWindow H χ w A hA
  have hlim := map_close μ F F' hF hF' hI hclose _ hprod
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (continuous_windowRead H)
  have ha (n : ℕ) : (μ.map (F n)).map (windowRead H) =
      residueWindow H χ w d β u (B n) := by
    let P : ProfiniteInt × PositionWord H → WindowInput H :=
      fun x => ((G x.1, W n x.1), x.2)
    have hP : Measurable P := ((hG.comp measurable_fst).prodMk
      ((hW n).comp measurable_fst)).prodMk measurable_snd
    have hproj : μ.map (Prod.map Prod.fst (id : PositionWord H → PositionWord H)) = R.prod Q := by
      rw [← ProbabilityMeasure.map_prod_map _ _ measurable_fst measurable_id,
        ProbabilityMeasure.map_fst_prod, probabilityMap_id]
    have hfirst : μ.map (F n) = (R.prod Q).map P := by
      rw [← hproj, probability_map_comp _ (measurable_fst.prodMap measurable_id) hP]
      rfl
    rw [hfirst, probability_map_comp _ hP (continuous_windowRead H).measurable]
    change (R.prod (ν.map (positionWord H))).map _ = (ν.prod R).map _
    have hh := ProbabilityMeasure.map_prod_map R ν measurable_id (continuous_positionWord H).measurable
    rw [probabilityMap_id] at hh
    rw [hh, probability_map_comp _ (measurable_id.prodMap (continuous_positionWord H).measurable)
      ((continuous_windowRead H).measurable.comp hP)]
    rw [← ProbabilityMeasure.prod_swap ν R, probability_map_comp _ measurable_swap
      (((continuous_windowRead H).measurable.comp hP).comp
        (measurable_id.prodMap (continuous_positionWord H).measurable))]
    rfl
  have hb : (((R.map G).prod V).prod Q).map (windowRead H) =
      modelWindow H χ w d β u b := by
    let C := poissonVector H b
    let readModel : ProfiniteInt × ((ℝ × Path Circle) × EuclideanSpace ℝ (ι × H)) →
        WindowSample H := fun x => (x.1, x.2.1.1, fun h =>
          localFactorPath χ w x.1 h.val * x.2.1.2 h.val * jumpWord H u x.2.2 h)
    have hread : Measurable readModel := measurable_fst.prodMk (measurable_snd.fst.fst.prodMk
      (Measurable.of_eval fun h =>
        (((measurable_pi_apply h.val).comp ((measurableLocalFactorPath χ w).comp measurable_fst)).mul
          ((measurable_pi_apply h.val).comp measurable_snd.fst.snd)).mul
          ((measurable_pi_apply h).comp ((continuous_jumpWord H u).measurable.comp measurable_snd.snd))))
    have hT := ProbabilityMeasure.map_prod_map (R.prod C) ν
      (hG.prodMap (continuous_jumpWord H u).measurable) (continuous_positionWord H).measurable
    rw [← ProbabilityMeasure.map_prod_map _ _ hG (continuous_jumpWord H u).measurable] at hT
    change (((R.map G).prod (C.map (jumpWord H u))).prod (ν.map (positionWord H))).map
      (windowRead H) = (R.prod (ν.prod C)).map readModel
    rw [hT, probability_map_comp _ ((hG.prodMap (continuous_jumpWord H u).measurable).prodMap
      (continuous_positionWord H).measurable) (continuous_windowRead H).measurable]
    have hs : ((R.prod C).prod ν).map
        (MeasurableEquiv.prodAssoc : (ProfiniteInt × EuclideanSpace ℝ (ι × H)) ×
          (ℝ × Path Circle) ≃ᵐ _) = R.prod (C.prod ν) := probability_map_prodAssoc R C ν
    have hswap := ProbabilityMeasure.map_prod_map R (C.prod ν) measurable_id measurable_swap
    rw [probabilityMap_id, ProbabilityMeasure.prod_swap] at hswap
    rw [hswap, ← hs, probability_map_comp _ MeasurableEquiv.prodAssoc.measurable
      (measurable_id.prodMap measurable_swap), probability_map_comp _
      ((measurable_id.prodMap measurable_swap).comp MeasurableEquiv.prodAssoc.measurable) hread]
    rfl
  simpa only [ha, hb] using hmap

end MetricResidues

private theorem exists_blocks {ι : Type} [Fintype ι] (H : Finset ℤ) (B₀ K : ℕ)
    (u : ι → ℝ) (b : ι → ℝ≥0) (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) (s : ℕ)
    (test : Fin s → BoundedContinuousFunction (WindowSample H) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ι → Finset Nat.Primes,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i p, p ∈ B i → max B₀ K < p.val ∧ Separated H p) ∧
      (∀ i, |(∑ p ∈ B i, (p.val : ℝ)⁻¹) - (b i : ℝ)| < ε) ∧
      ∀ j, ‖(∫ x, test j x ∂(residueWindow H χ w d β u B : Measure (WindowSample H))) -
        ∫ x, test j x ∂(modelWindow H χ w d β u b : Measure (WindowSample H))‖ < ε := by
  classical
  obtain ⟨B, hdis, hlarge, hrates⟩ := PoissonPrimes.primeBlock H (max B₀ K) b
  have hescape (k : ℕ) : ∀ᶠ n in atTop, ∀ i p, p ∈ B n i → k < p.val := by
    filter_upwards [eventually_ge_atTop k] with n hn i p hp
    exact (hn.trans (le_max_right _ _)).trans_lt (hlarge n i p hp).1
  obtain ⟨μ, hμ, hlim⟩ := PoissonPrimes.poissonLimit H B b hdis
    (fun n i p hp => (hlarge n i p hp).2) hescape hrates
  have hrate : ∀ᶠ n in atTop, ∀ i, |(∑ p ∈ B n i, (p.val : ℝ)⁻¹) - (b i : ℝ)| < ε := by
    rw [Filter.eventually_all]
    intro i
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hrates i) ε hε)
  have htests : ∀ᶠ n in atTop, ∀ j,
      ‖(∫ x, test j x ∂(residueWindow H χ w d β u (B n) : Measure (WindowSample H))) -
        ∫ x, test j x ∂(modelWindow H χ w d β u b : Measure (WindowSample H))‖ < ε := by
    have hA (p : Nat.Primes) : ∀ᶠ n in atTop, p ∉ Finset.univ.biUnion (B n) :=
      (hescape p.val).mono fun n hn hp => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
        exact (lt_irrefl p.val) (hn i p hi)
    have hword := valuationLaw_tendsto H u B b hdis
      (fun n i p hp => (le_max_right _ _).trans_lt (hlarge n i p hp).1) hrates μ hμ hlim
    have hwhole := residueWindows_tendsto H χ w d β u B b hA hword
    rw [Filter.eventually_all]
    intro j
    have hj := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hwhole (test j)
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hj ε hε
  obtain ⟨n, hn, ht⟩ := (hrate.and htests).exists
  exact ⟨B n, hdis n, fun i p hp =>
    ⟨(le_max_left _ _).trans_lt (hlarge n i p hp).1, (hlarge n i p hp).2⟩, hn, ht⟩

open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private def rotateBackground (c : Circle) (x : ℝ × Path Circle) : ℝ × Path Circle :=
  (x.1, fun h => c * x.2 h)

private theorem measurable_rotateBackground (c : Circle) : Measurable (rotateBackground c) :=
  measurable_fst.prodMk (Measurable.of_eval fun h =>
    measurable_const.mul ((measurable_pi_apply h).comp measurable_snd))

open private circleCoefficientLaw circleCoefficientLaw_moment angleProjection
  continuous_angleProjection circle_exp_sum probabilityMap_id from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

private theorem polynomial_rotation (d : Positive) (β : ℝ) (c : Circle) :
    (polynomialPhasePositionLaw d β).map (rotateBackground c) =
      polynomialPhasePositionLaw d β := by
  classical
  let I := Fin (d : ℕ)
  let k : I := ⟨0, d.pos⟩
  let v : I → Circle := fun i => if i = k then c else 1
  let A := circleCoefficientLaw d
  let V : (I → Circle) → (I → Circle) := fun x i => v i * x i
  have hV : Measurable V := Measurable.of_eval fun i =>
    measurable_const.mul (measurable_pi_apply i)
  have hAv : A.map V = A := by
    apply (FourierTests.torusLaw_eq_iff_moments _ _).mpr
    intro H m
    unfold ShiftLimits.TorusTestsSpec.moment
    have hmon : Continuous (ShiftLimits.MomentsSpec.circleMonomial H m) :=
      (FourierTests.cylinderMonomial H m).continuous
    rw [ProbabilityMeasure.toMeasure_map, integral_map hV.aemeasurable hmon.measurable.aestronglyMeasurable]
    have he (x : I → Circle) : ShiftLimits.MomentsSpec.circleMonomial H m (V x) =
        ShiftLimits.MomentsSpec.circleMonomial H m v *
          ShiftLimits.MomentsSpec.circleMonomial H m x := by
      unfold ShiftLimits.MomentsSpec.circleMonomial V
      simp_rw [Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]
    simp_rw [he]
    rw [integral_const_mul]
    change ShiftLimits.MomentsSpec.circleMonomial H m v *
      ShiftLimits.TorusTestsSpec.moment (circleCoefficientLaw d) H m =
      ShiftLimits.TorusTestsSpec.moment (circleCoefficientLaw d) H m
    rw [circleCoefficientLaw_moment]
    by_cases hm : ∀ i ∈ H, m i = 0
    · rw [ite_eq_left hm, mul_one]
      exact Finset.prod_eq_one fun i hi => by simp [hm i hi]
    · rw [ite_eq_right hm, mul_zero]
  let U := PolynomialSpec.unitIntervalUniform
  let F : ℝ × (I → Circle) → ℝ × Path Circle := fun x =>
    (x.1, fun h => (∏ i : I, x.2 i ^ (h ^ (i : ℕ))) *
      Circle.exp (PolynomialSpec.leadingPhaseCoefficient d β x.1 * (h : ℝ) ^ (d : ℕ)))
  have hF : Measurable F := by
    refine measurable_fst.prodMk (Measurable.of_eval fun h => ?_)
    apply Measurable.mul
    · exact Finset.measurable_prod _ fun i _ => ((continuous_zpow (h ^ (i : ℕ))).measurable.comp
      ((measurable_pi_apply i).comp measurable_snd))
    · exact Circle.exp.continuous.measurable.comp
        ((measurable_const.div (measurable_const.mul (measurable_fst.pow_const _))).mul_const _)
  have hmodel : (U.prod A).map F = polynomialPhasePositionLaw d β := by
    change (U.prod ((PolynomialSpec.lowerAngleLaw d).map (angleProjection d))).map F = _
    have hp := ProbabilityMeasure.map_prod_map U (PolynomialSpec.lowerAngleLaw d)
      measurable_id (continuous_angleProjection d).measurable
    rw [probabilityMap_id] at hp
    rw [hp, probability_map_comp _ (measurable_id.prodMap (continuous_angleProjection d).measurable) hF]
    congr 1
    funext x
    change (_, _) = (_, _)
    congr 1
    funext h
    simp only [Prod.map, id_eq, angleProjection, PolynomialSpec.polynomialPhasePath]
    rw [Circle.exp_add, circle_exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Circle.exp_intCast_mul, Int.cast_pow, mul_comm]
  have he : rotateBackground c ∘ F = F ∘ Prod.map id V := by
    funext x
    simp only [Function.comp_def, rotateBackground, F, Prod.map, id_eq]
    congr 1
    funext h
    simp only [V, mul_zpow, Finset.prod_mul_distrib]
    have hv : (∏ i : I, v i ^ (h ^ (i : ℕ))) = c := by
      rw [Finset.prod_eq_single k]
      · simp [v, k]
      · intro i _ hi
        simp [v, hi]
      · simp
    rw [hv, mul_assoc]
  rw [← hmodel, probability_map_comp _ hF (measurable_rotateBackground c), he,
    ← probability_map_comp _ (measurable_id.prodMap hV) hF,
    ← ProbabilityMeasure.map_prod_map _ _ measurable_id hV, probabilityMap_id, hAv]

private abbrev ReadingInput := (TwistLimitsSpec.Observation × Path Circle) × Circle

private def idealReading {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) (x : ReadingInput) : WindowSample H :=
  (x.1.1.2, x.1.1.1.1, fun h =>
    x.1.2 h.val * (x.2 * x.1.1.1.2 h.val) * valuationWord H u B x.1.1.2 h)

private theorem measurable_idealReading {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) :
    Measurable (idealReading H u B) := by
  refine measurable_fst.fst.snd.prodMk (measurable_fst.fst.fst.fst.prodMk ?_)
  apply Measurable.of_eval
  intro h
  exact (((measurable_pi_apply h.val).comp measurable_fst.snd).mul
    (measurable_snd.mul ((measurable_pi_apply h.val).comp measurable_fst.fst.fst.snd))).mul
      ((measurable_pi_apply h).comp
      ((measurable_valuationWord H u B).comp measurable_fst.fst.snd))

private theorem idealReading_continuousAt {ι : Type} [Fintype ι] (H : Finset ℤ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) (x : ReadingInput)
    (hx : ∀ p h, extendedValuation p (translate h x.1.1.2) ≠ ⊤) :
    ContinuousAt (idealReading H u B) x := by
  refine continuous_fst.fst.snd.continuousAt.prodMk
    (continuous_fst.fst.fst.fst.continuousAt.prodMk (continuousAt_pi.mpr fun h => ?_))
  have hproj : Continuous (fun x : ReadingInput => x.1.1.2) := continuous_fst.fst.snd
  let V : ReadingInput → (H → Circle) := valuationWord H u B ∘ (fun x => x.1.1.2)
  have hV : ContinuousAt V x := by
    have hv := valuationWord_continuousAt H u B x.1.1.2 hx
    exact Filter.Tendsto.comp hv (hproj.continuousAt (x := x))
  exact ((((continuous_apply h.val).comp continuous_fst.snd).continuousAt).mul
    (continuous_snd.continuousAt.mul
      (((continuous_apply h.val).comp continuous_fst.fst.fst.snd).continuousAt))).mul
        ((continuous_apply h).continuousAt.comp hV)

open private map_prod_dirac map_sample_with_constant map_with_constant from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

private theorem idealReading_limitLaw {ι : Type} [Fintype ι] (H : Finset ℤ)
    (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (u : ι → ℝ) (B : ι → Finset Nat.Primes) (c : Circle) :
    ((TwistLimitsSpec.withLocalFactor
      (TwistLimitsSpec.withResidues (polynomialPhasePositionLaw d β)) χ w).prod
      (diracProba c)).map (idealReading H u B) = residueWindow H χ w d β u B := by
  let ν := polynomialPhasePositionLaw d β
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let G : TwistLimitsSpec.Observation → WindowSample H := fun x =>
    (x.2, x.1.1, fun h =>
      localFactorPath χ w x.2 h.val * x.1.2 h.val * valuationWord H u B x.2 h)
  let attach : TwistLimitsSpec.Observation → TwistLimitsSpec.Observation × Path Circle :=
    fun y => (y, localFactorPath χ w y.2)
  have ha : Measurable attach :=
    measurable_id.prodMk ((measurableLocalFactorPath χ w).comp measurable_snd)
  have hF := measurable_idealReading H u B
  have hGe : G = idealReading H u B ∘ (fun x => (attach x, (1 : Circle))) := by
    funext x
    simp [G, attach, idealReading]
  have hG : Measurable G := hGe ▸ hF.comp (ha.prodMk measurable_const)
  change (((ν.prod R).map attach).prod (diracProba c)).map (idealReading H u B) =
    (ν.prod R).map G
  rw [map_prod_dirac, map_with_constant _ _ hF]
  have hpart : Measurable (fun x => idealReading H u B (x, c)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  rw [probability_map_comp _ ha hpart]
  change (ν.prod R).map (G ∘ Prod.map (rotateBackground c) id) = _
  rw [← probability_map_comp _ ((measurable_rotateBackground c).prodMap measurable_id) hG,
    ← ProbabilityMeasure.map_prod_map _ _ (measurable_rotateBackground c) measurable_id,
    polynomial_rotation]
  congr 2
  exact Subtype.ext Measure.map_id

set_option maxHeartbeats 1200000 in
private theorem ideal_sequence_limit {ι : Type} [Fintype ι] (H : Finset ℤ)
    (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (u : ι → ℝ) (B : ι → Finset Nat.Primes)
    (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (hN : TwistLimitsSpec.CutoffsDiverge N) (ht : TwistLimitsSpec.HasPolynomialHeight N t C)
    (hs : PolynomialSpec.HasPolynomialScale d β N t)
    (c : Circle) (hc : Tendsto (fun j => centreRotation w (N j : ℕ)) atTop (𝓝 c)) :
    Tendsto (fun j => (uniformPrefix (N j)).map
      (windowSample H (N j) (idealPhase χ w (t j) u B))) atTop
      (𝓝 (residueWindow H χ w d β u B)) := by
  classical
  let ν := TwistLimitsSpec.withResidues (polynomialPhasePositionLaw d β)
  let S := TwistLimitsSpec.withLocalFactor ν χ w
  let μ := S.prod (diracProba c)
  let localObs (j n : ℕ) : TwistLimitsSpec.Observation × Path Circle :=
    (TwistLimitsSpec.observation (N j) (t j) n,
      fun h => CentredLocalSpec.integerLocalFactor χ w (N j : ℕ) ((n : ℤ) + h))
  let X (j n : ℕ) : ReadingInput := (localObs j n, centreRotation w (N j : ℕ))
  have htw := polynomialTwistLocalLimit N t C d β χ w hN ht hs hw
  have hseq := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (htw.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hc))
  have hX : Tendsto (fun j => (uniformPrefix (N j)).map (X j)) atTop (𝓝 μ) := by
    simpa only [Function.comp_def, map_prod_dirac, map_sample_with_constant,
      μ, S, ν, X, localObs, TwistLimitsSpec.localSampleLaw] using hseq
  let G : Set ReadingInput := {x | ∀ p h, extendedValuation p (translate h x.1.1.2) ≠ ⊤}
  have hmeasGood : MeasurableSet {z : ProfiniteInt |
      ∀ p h, extendedValuation p (translate h z) ≠ ⊤} := by
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro p
    apply MeasurableSet.iInter
    intro h
    have he : {z : ProfiniteInt | extendedValuation p (translate h z) ≠ ⊤} =
      {z | (translate h z) p ≠ 0} := by
      ext z
      exact ⟨fun hz he => hz (extendedValuationAtZero p _ he), fun hz =>
        by
          change extendedValuation p (translate h z) ≠ ⊤
          have hEq := extendedValuationOfNonzero p (translate h z) hz
          exact fun he => WithTop.coe_ne_top (hEq.symm.trans he)⟩
    rw [he]
    exact (measurableSet_singleton (0 : OrdinaryV89.PrimeIntegers p)).compl.preimage
      ((measurable_pi_apply p).comp
        ((continuous_id.add continuous_const).measurable : Measurable (translate h)))
  have hfull : ∀ᵐ x ∂(μ : Measure ReadingInput), x ∈ G := by
    change ∀ᵐ x ∂(S.prod (diracProba c) : ProbabilityMeasure ReadingInput).toMeasure, x ∈ G
    have hg : MeasurableSet G :=
      (measurable_fst.fst.snd : Measurable (fun x : ReadingInput => x.1.1.2)) hmeasGood
    have hattach : Measurable (fun a : TwistLimitsSpec.Observation × Path Circle => (a, c)) :=
      measurable_id.prodMk measurable_const
    rw [map_prod_dirac, ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hattach.aemeasurable hg).2
    change ∀ᵐ x ∂(S : Measure (TwistLimitsSpec.Observation × Path Circle)), x.1.2 ∈ {z : ProfiniteInt |
      ∀ p h, extendedValuation p (translate h z) ≠ ⊤}
    unfold S TwistLimitsSpec.withLocalFactor
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (measurable_id.prodMk ((measurableLocalFactorPath χ w).comp
      measurable_snd)).aemeasurable (measurable_fst.snd hmeasGood)).2
    change ∀ᵐ x ∂((polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle)).prod residueHaar),
      x.2 ∈ {z : ProfiniteInt | ∀ p h, extendedValuation p (translate h z) ≠ ⊤}
    exact (Measure.ae_prod_iff_ae_ae (measurable_snd hmeasGood)).2
      (Eventually.of_forall fun _ => ResidueBasics.valuationsFinite)
  let cutoff := H.sup Int.natAbs
  have hY (j n : ℕ) (hn : cutoff < n) :
      windowSample H (N j) (idealPhase χ w (t j) u B) n = idealReading H u B (X j n) := by
    have hbound (h : H) : 0 < (n : ℤ) + h.val := by
      have hh : h.val.natAbs ≤ cutoff := Finset.le_sup h.property
      have hn' : (h.val.natAbs : ℤ) < (n : ℤ) := by exact_mod_cast hh.trans_lt hn
      have hl : -h.val ≤ ((-h.val).natAbs : ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at hl
      omega
    unfold windowSample idealReading X localObs TwistLimitsSpec.observation
    congr 2
    funext h
    rw [valuationWord_natCast H u B (fun k => (hbound k).le) h]
    simp only [CentredLocalSpec.integerLocalFactor, ShiftSpec.extend, dite_eq_left (hbound h)]
    change (characterStar χ ((n : ℤ) + h.val).toNat * w ((n : ℤ) + h.val).toNat *
      ShiftSpec.twist (t j) ((n : ℤ) + h.val).toNat *
      (markedPhase u B).circleExtend ((n : ℤ) + h.val)) = _
    simp [div_eq_mul_inv, mul_assoc]
  have hf := weak_map_with_boundary (fun j => uniformPrefix (N j)) μ X
    (fun j => windowSample H (N j) (idealPhase χ w (t j) u B)) (idealReading H u B)
    (measurable_idealReading H u B) (G := G) (fun x hx =>
      idealReading_continuousAt H u B x hx) hfull hX cutoff (prefix_initial_tendsto N hN cutoff) hY
  simpa only [μ, S, ν, idealReading_limitLaw] using hf

private theorem eventually_ideal {ι : Type} [Fintype ι] (H : Finset ℤ)
    (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (u : ι → ℝ) (B : ι → Finset Nat.Primes)
    (L : ℝ) (s : ℕ) (test : Fin s → BoundedContinuousFunction (WindowSample H) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ N : Positive, N₁ ≤ (N : ℕ) → ∀ t : ℝ,
      |t - targetTime d β (1 / 2) N| ≤ L → ∀ j,
      ‖(∫ n, test j (windowSample H N (idealPhase χ w t u B) n)
          ∂(uniformPrefix N : Measure ℕ)) -
        ∫ x, test j x ∂(residueWindow H χ w d β u B : Measure (WindowSample H))‖ < ε := by
  classical
  by_contra! hn
  choose N hN t ht j hj using hn
  have hdiv : TwistLimitsSpec.CutoffsDiverge N := by
    exact tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono
      (fun n hkn => hkn.trans (hN n))
  have hscale := OldPrimes.boundedAdjustmentScale d β (1 / 2) (by norm_num)
    (by norm_num) N t hdiv ⟨L, ht⟩
  have hr := (Metric.tendsto_nhds.mp hscale.2 1 zero_lt_one)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hr.and
      (hdiv.eventually_ge_atTop (Nat.ceil (|β| + 1))))
  let N' (a : ℕ) := N (a + k)
  let t' (a : ℕ) := t (a + k)
  have hshift : Tendsto (fun a : ℕ => a + k) atTop atTop :=
    tendsto_atTop.mpr fun m => (eventually_ge_atTop m).mono (fun a ha => by omega)
  have hheight : TwistLimitsSpec.HasPolynomialHeight N' t' ((d : ℕ) + 1 : ℝ) := by
    intro a
    have hka : k ≤ a + k := by omega
    have hxa : 0 < ((N' a : ℕ) : ℝ) := by exact_mod_cast (N' a).pos
    have hR : |t' a / ((N' a : ℕ) : ℝ) ^ (d : ℕ) - β| < 1 := (hk _ hka).1
    have hβ : |t' a / ((N' a : ℕ) : ℝ) ^ (d : ℕ)| ≤ |β| + 1 := by
      calc
        _ ≤ |t' a / ((N' a : ℕ) : ℝ) ^ (d : ℕ) - β| + |β| := by
          simpa only [sub_add_cancel] using abs_add_le
            (t' a / ((N' a : ℕ) : ℝ) ^ (d : ℕ) - β) β
        _ ≤ _ := by linarith
    have hCa : |β| + 1 ≤ ((N' a : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (hk _ hka).2)
    rw [abs_div, abs_of_pos (pow_pos hxa _), div_le_iff₀ (pow_pos hxa _)] at hβ
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast, pow_succ, mul_comm]
    exact hβ.trans (mul_le_mul_of_nonneg_right hCa (pow_nonneg hxa.le _))
  obtain ⟨c, σ, hσ, hc⟩ := CompactSpace.tendsto_subseq
    (fun a => centreRotation w (N' a : ℕ))
  have hsub : Tendsto (fun a => σ a + k) atTop atTop := hshift.comp hσ.tendsto_atTop
  have hlim := ideal_sequence_limit H χ w hw d β u B (N' ∘ σ) (t' ∘ σ) _
    (hdiv.comp hsub) (fun a => hheight (σ a)) ⟨hscale.1.comp hsub, hscale.2.comp hsub⟩ c hc
  have hall : ∀ᶠ a in atTop, ∀ i : Fin s,
      ‖(∫ n, test i (windowSample H (N' (σ a)) (idealPhase χ w (t' (σ a)) u B) n)
        ∂(uniformPrefix (N' (σ a)) : Measure ℕ)) -
        ∫ x, test i x ∂(residueWindow H χ w d β u B : Measure (WindowSample H))‖ < ε := by
    rw [Filter.eventually_all]
    intro i
    have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim (test i)
    have hh := Metric.tendsto_nhds.mp hint ε hε
    simpa only [Real.dist_eq, dist_eq_norm, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable (test i).continuous.measurable.aestronglyMeasurable,
      Function.comp_def] using hh
  obtain ⟨a, ha⟩ := hall.exists
  exact (ha (j (σ a + k))).not_ge (hj (σ a + k))

open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private theorem test_window_bound (H : Finset ℤ)
    (F : BoundedContinuousFunction (WindowSample H) ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ProfiniteInt) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∀ v w : H → Circle, ‖F (z, r, v) - F (z, r, w)‖ ≤
        a + C * ∑ h : H, ‖(v h : ℂ) - (w h : ℂ)‖ := by
  classical
  let X := ProfiniteInt × Icc (0 : ℝ) 1 × (H → Circle) × (H → Circle)
  let loss : X → ℝ := fun x =>
    ‖F (x.1, x.2.1, x.2.2.1) - F (x.1, x.2.1, x.2.2.2)‖
  let cost : X → ℝ := fun x => ∑ h : H, ‖(x.2.2.1 h : ℂ) - (x.2.2.2 h : ℂ)‖
  have hp : Continuous (fun x : X => (x.1, (x.2.1 : ℝ), x.2.2.1)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      continuous_snd.snd.fst)
  have hq : Continuous (fun x : X => (x.1, (x.2.1 : ℝ), x.2.2.2)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      continuous_snd.snd.snd)
  have hbad : IsCompact {x : X | a ≤ loss x} :=
    (isClosed_le continuous_const
      (((F.continuous.comp hp).sub (F.continuous.comp hq)).norm)).isCompact
  have hc : Continuous cost := by
    apply continuous_finsetSum
    intro h _
    exact ((continuous_subtype_val.comp ((continuous_apply h).comp
      continuous_snd.snd.fst)).sub (continuous_subtype_val.comp
        ((continuous_apply h).comp continuous_snd.snd.snd))).norm
  have hpos (x : X) (hx : a ≤ loss x) : 0 < cost x := by
    by_contra! hh
    have hv : x.2.2.1 = x.2.2.2 := by
      funext h
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have hle := Finset.single_le_sum (f := fun h =>
        ‖(x.2.2.1 h : ℂ) - (x.2.2.2 h : ℂ)‖)
        (fun i (_ : i ∈ Finset.univ) => norm_nonneg _) (Finset.mem_univ h)
      exact le_antisymm (hle.trans hh) (norm_nonneg _)
    have hl : loss x = 0 := by simp [loss, hv]
    linarith
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, a ≤ loss x → δ ≤ cost x := by
    by_cases hn : {x : X | a ≤ loss x}.Nonempty
    · obtain ⟨x, hx, hm⟩ := hbad.exists_isMinOn hn hc.continuousOn
      exact ⟨cost x, hpos x hx, fun y hy => hm hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (hn ⟨x, hx⟩)⟩
  obtain ⟨δ, hδ, hmin⟩ := hδ
  let C := (2 * ‖F‖ + 1) / δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z r hr v w => ?_⟩
  let x : X := (z, ⟨r, hr⟩, v, w)
  change loss x ≤ a + C * cost x
  by_cases hx : a ≤ loss x
  · have hb : loss x ≤ 2 * ‖F‖ := by
      unfold loss
      rw [← dist_eq_norm]
      exact F.dist_le_two_norm _ _
    have he : C * δ = 2 * ‖F‖ + 1 := div_mul_cancel₀ _ hδ.ne'
    have hm := mul_le_mul_of_nonneg_left (hmin x hx) hC.le
    linarith
  · have hn : 0 ≤ cost x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith [mul_nonneg hC.le hn]

private theorem restoration_tests (H : Finset ℤ) (s : ℕ)
    (test : Fin s → BoundedContinuousFunction (WindowSample H) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ N₂ : ℕ,
      ∀ (B₀ : ℕ) (N : Positive) (f g : Phase), N₂ ≤ (N : ℕ) →
        (∀ p : ℕ, p.Prime → B₀ < p → p ≤ (N : ℕ) → f p = g p) →
        discrepancy B₀ f g < τ →
        ∀ j, ‖(∫ n, test j (windowSample H N f n) ∂(uniformPrefix N : Measure ℕ)) -
          ∫ n, test j (windowSample H N g n) ∂(uniformPrefix N : Measure ℕ)‖ < ε := by
  classical
  obtain ⟨C, hC⟩ := Classical.skolem.mp (fun j : Fin s =>
    test_window_bound H (test j) (a := ε / 2) (by positivity))
  let A : ℝ := 1 + ∑ j, C j
  have hA : 0 < A := by
    dsimp [A]
    have : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC j).1.le
    linarith
  have hCA (j : Fin s) : C j ≤ A := by
    have := Finset.single_le_sum (f := C) (fun i _ => (hC i).1.le) (Finset.mem_univ j)
    dsimp [A]
    linarith
  let τ := ε / (8 * A * ((H.card : ℝ) + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let S : ℝ := ∑ h : H, (h.val.natAbs : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (16 * A * S / ε)
  refine ⟨τ, hτ, K, fun B₀ N f g hN hagree hdisc j => ?_⟩
  let x : ℝ := (N : ℕ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast N.pos
  have hxK : (K : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hN
  have hend : A * (2 * S / x) < ε / 8 := by
    have hx' := hK.trans_le hxK
    rw [div_lt_iff₀ hε] at hx'
    rw [show A * (2 * S / x) = (2 * A * S) / x by ring, div_lt_iff₀ hx]
    nlinarith
  have horig : A * ((H.card : ℝ) * τ) ≤ ε / 8 := by
    have he : A * (((H.card : ℝ) + 1) * τ) = ε / 8 := by
      dsimp [τ]
      field_simp [hA.ne', show (H.card : ℝ) + 1 ≠ 0 by positivity]
  
    rw [← he]
    gcongr
    linarith
  let Sₙ := Finset.Icc 1 (N : ℕ)
  let e : ℕ → H → ℝ := fun n h =>
    ‖(f.circleExtend ((n : ℤ) + h.val) : ℂ) - (g.circleExtend ((n : ℤ) + h.val) : ℂ)‖
  have hmean (h : H) : (∑ n ∈ Sₙ, e n h) / x ≤ τ + 2 * (h.val.natAbs : ℝ) / x :=
    (OldPrimes.restorationCost B₀ N f g hagree h.val).trans (add_le_add_left hdisc.le _)
  have htot : (∑ n ∈ Sₙ, ∑ h, e n h) / x ≤ (H.card : ℝ) * τ + 2 * S / x := by
    rw [Finset.sum_comm, Finset.sum_div]
    calc
      _ ≤ ∑ h : H, (τ + 2 * (h.val.natAbs : ℝ) / x) := Finset.sum_le_sum fun h _ => hmean h
      _ = _ := by simp [S, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hpt (n : ℕ) (hn : n ∈ Sₙ) :
      ‖test j (windowSample H N f n) - test j (windowSample H N g n)‖ ≤
        ε / 2 + A * ∑ h, e n h := by
    have hr : (n : ℝ) / (N : ℕ) ∈ Icc (0 : ℝ) 1 := by
      exact ⟨by positivity, (div_le_one hx).2 (by dsimp [x]; exact_mod_cast (Finset.mem_Icc.mp hn).2)⟩
    exact ((hC j).2 (n : ProfiniteInt) ((n : ℝ) / (N : ℕ)) hr _ _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (hCA j)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)) _)
  have hcard : Sₙ.card = (N : ℕ) := by simp [Sₙ, Nat.card_Icc]
  rw [integral_uniformPrefix, integral_uniformPrefix, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hx.le), ← Finset.sum_sub_distrib]
  change x⁻¹ * ‖∑ n ∈ Sₙ, (test j (windowSample H N f n) -
    test j (windowSample H N g n))‖ < ε
  calc
    _ ≤ x⁻¹ * ∑ n ∈ Sₙ, (ε / 2 + A * ∑ h, e n h) := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    _ = ε / 2 + A * ((∑ n ∈ Sₙ, ∑ h, e n h) / x) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
      change x⁻¹ * (x * (ε / 2) + _) = _
      field_simp [hx.ne']
  
    _ ≤ ε / 2 + A * ((H.card : ℝ) * τ + 2 * S / x) :=
      add_le_add_right (mul_le_mul_of_nonneg_left htot hA.le) _
    _ < ε := by linarith [hend, horig, mul_add A ((H.card : ℝ) * τ) (2 * S / x)]

theorem jumpStage : stageStatement := by
  classical
  intro ι _ u b χ w hw d β B₀ K old H s test ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨B, hdis, hlarge, hrates, hmodel⟩ :=
    exists_blocks H B₀ K u b χ w d β s test hε'
  obtain ⟨τ, hτ, N₂, hrestore⟩ := restoration_tests H s test hε'
  obtain ⟨L, hL, hfit⟩ := OldPrimes.fitOldValues B₀ τ hτ
  obtain ⟨N₁, hideal⟩ := eventually_ideal H χ w hw d β u B L s test hε'
  let maxPrime := (Finset.univ.biUnion B).sup (fun p => p.val)
  let M := max (max B₀ maxPrime) (max N₁ N₂) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM₀ : B₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_succ _))
  have hM₁ : N₁ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_succ _))
  have hM₂ : N₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_succ _))
  have hMprime (i : ι) {p : Nat.Primes} (hp : p ∈ B i) : p.val ≤ M := by
    have hm : p.val ≤ maxPrime := Finset.le_sup (f := fun p : Nat.Primes => p.val)
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)
    exact hm.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_succ _)))
  refine ⟨B, L, ⟨M, hM⟩, hL, hM₀, hdis,
    fun i p hp => ⟨(hlarge i p hp).1, hMprime i hp, (hlarge i p hp).2⟩,
    fun i => (hrates i).trans (by linarith), ?_⟩
  intro N hN
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := hfit old χ w (targetTime d β (1 / 2) N)
  have ht : |t - targetTime d β (1 / 2) N| ≤ L := by
    rw [abs_le]
    constructor <;> linarith
  refine ⟨t, ht₁, ht₂, fun future => ?_⟩
  let g := idealPhase χ w t u B
  obtain ⟨f, hf₀, hf₁, hfFuture⟩ := OldPrimes.restorePrimeValues B₀ (N : ℕ)
    (hM₀.trans hN) old future g
  have hdisc : discrepancy B₀ f g < τ := by
    have he : discrepancy B₀ f g = discrepancy B₀ old g := by
      unfold discrepancy
      apply Finset.sum_congr rfl
      intro p hp
      rw [hf₀ p (Finset.mem_filter.mp hp).2
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2]
    rw [he, oldDiscrepancy χ w t u B B₀ old (fun i p hp =>
      (le_max_left _ _).trans_lt (hlarge i p hp).1)]
    exact ht₃
  refine ⟨f, hf₀, fun p hp h₀ h₁ => (hf₁ p hp h₀ h₁).trans
    (idealPhase_prime χ w t u B p hp), hfFuture, fun j => ?_⟩
  have h₁ := hrestore B₀ N f g (hM₂.trans hN) hf₁ hdisc j
  have h₂ := hideal N (hM₁.trans hN) t ht j
  have h₃ := hmodel j
  let A := ∫ n, test j (windowSample H N f n) ∂(uniformPrefix N : Measure ℕ)
  let G := ∫ n, test j (windowSample H N g n) ∂(uniformPrefix N : Measure ℕ)
  let R := ∫ x, test j x ∂(residueWindow H χ w d β u B : Measure (WindowSample H))
  let P := ∫ x, test j x ∂(modelWindow H χ w d β u b : Measure (WindowSample H))
  change ‖A - P‖ < ε
  calc
    ‖A - P‖ ≤ ‖A - G‖ + (‖G - R‖ + ‖R - P‖) := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact (dist_triangle A G P).trans (add_le_add_right (dist_triangle G R P) _)
    _ < ε := by
      change ‖A - G‖ < _ at h₁
      change ‖G - R‖ < _ at h₂
      change ‖R - P‖ < _ at h₃
      linarith

end

end ComplexShiftLimits
