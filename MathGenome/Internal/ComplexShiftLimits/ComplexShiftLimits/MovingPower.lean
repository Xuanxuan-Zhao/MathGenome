import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MovingPower
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingStage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace ComplexShiftLimits.MovingPower

open ShiftSpec ResidueSpec PolynomialSpec NoiseSpec LargeFactorsSpec MovingPowerSpec
open TwistLimitsSpec (Observation withResidues)
open ShiftLimits.ProcessSpec (iid)
open MovingStage (idealPhase)

noncomputable section

abbrev stepEnergy := MovingPowerSpec.stepEnergy

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

open private probabilityMap_id from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private modelRead measurable_modelRead rotateWord continuous_rotateWord rotateMarked
  continuous_rotateMarked tendsto_marked_of_windows restoration_test_bound
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingStage
open private cutoff_tendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LargeFactors
open private eventually_stepPhase_prime_eq_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPartitions

private def model (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) : MarkedLaw Circle :=
  ((iid ρ).prod (withResidues (polynomialPhasePositionLaw d β))).map (modelRead χ w)

private theorem model_eq (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) :
    model χ w d β ρ = movingLaw χ w d β ρ := by
  let P := (polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle))
  let R := residueHaar
  let G := (iid ρ : Measure (Path Circle))
  let rearrange : Path Circle × ((ℝ × Path Circle) × ProfiniteInt) →
      ProfiniteInt × ((ℝ × Path Circle) × Path Circle) :=
    fun x => (x.2.2, x.2.1, x.1)
  have h₁ : Measurable rearrange :=
    measurable_snd.snd.prodMk (measurable_snd.fst.prodMk measurable_fst)
  have h₂ : (G.prod (P.prod R)).map rearrange = R.prod (P.prod G) := by
    have ha : R.prod (P.prod G) = ((R.prod P).prod G).map MeasurableEquiv.prodAssoc :=
      (Measure.prodAssoc_prod (μ := R) (ν := P) (τ := G)).symm
    have hb := Measure.prod_swap (μ := G) (ν := R.prod P)
    have hc := Measure.map_prod_map G (P.prod R) measurable_id (measurable_swap :
      Measurable (Prod.swap : (ℝ × Path Circle) × ProfiniteInt → _))
    have hswap : (G.prod (P.prod R)).map (Prod.map id Prod.swap) = G.prod (R.prod P) := by
      rw [← hc, Measure.map_id, Measure.prod_swap]
    calc
      _ = ((((G.prod (P.prod R)).map (Prod.map id Prod.swap)).map Prod.swap).map
          MeasurableEquiv.prodAssoc) := by
        rw [Measure.map_map measurable_swap (measurable_id.prodMap measurable_swap),
          Measure.map_map MeasurableEquiv.prodAssoc.measurable
            (measurable_swap.comp (measurable_id.prodMap measurable_swap))]
        rfl
      _ = _ := by rw [hswap, hb, ← ha]
  apply Subtype.ext
  change (G.prod (P.prod R)).map (modelRead χ w) =
    (R.prod (P.prod G)).map _
  rw [← h₂, Measure.map_map (measurablePoweredPhaseSample χ w) h₁]
  rfl

private theorem iid_converges {ρ : ProbabilityMeasure Circle} {ρj : ℕ → ProbabilityMeasure Circle}
    (hρ : Tendsto ρj atTop (𝓝 ρ)) :
    Tendsto (fun j => iid (ρj j)) atTop (𝓝 (iid ρ)) := by
  apply (WindowConvergence.weakConverges_product_iff (E := fun _ : ℤ => Circle) _ _).mpr
  intro H
  let finiteLaw (σ : ProbabilityMeasure Circle) : ProbabilityMeasure (H → Circle) :=
    ⟨Measure.pi (fun _ => (σ : Measure Circle)), inferInstance⟩
  have he (σ : ProbabilityMeasure Circle) : (iid σ).map H.restrict = finiteLaw σ :=
    Subtype.ext (Measure.infinitePi_map_restrict _)
  simp only [he]
  exact ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun _ : H => hρ)

private theorem model_converges (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    {ρ : ProbabilityMeasure Circle} {ρj : ℕ → ProbabilityMeasure Circle}
    (hρ : Tendsto ρj atTop (𝓝 ρ)) :
    Tendsto (fun j => model χ w d β (ρj j)) atTop (𝓝 (model χ w d β ρ)) := by
  -- Form the measurable local background before taking the varying product.
  let bg := (withResidues (polynomialPhasePositionLaw d β)).map
    (fun x => (x.2, x.1.1, fun h => localFactorPath χ w x.2 h * x.1.2 h))
  let obs (x : Path Circle × (ProfiniteInt × ℝ × Path Circle)) :=
    (x.2.1, x.2.2.1, fun h => x.2.2.2 h * x.1 h)
  have hc : Continuous obs := by
    exact continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
      (continuous_pi fun h =>
        ((continuous_apply h).comp continuous_snd.snd.snd).mul
          ((continuous_apply h).comp continuous_fst)))
  have hm : Measurable (fun x : Observation =>
      (x.2, x.1.1, fun h => localFactorPath χ w x.2 h * x.1.2 h)) :=
    measurable_snd.prodMk (measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun h =>
      ((measurable_pi_apply h).comp ((measurableLocalFactorPath χ w).comp measurable_snd)).mul
        ((measurable_pi_apply h).comp measurable_fst.snd)))
  have he (σ : ProbabilityMeasure Circle) :
      ((iid σ).prod bg).map obs = model χ w d β σ := by
    change ((iid σ).prod ((withResidues _).map _)).map obs = _
    have hp := ProbabilityMeasure.map_prod_map (iid σ) (withResidues
      (polynomialPhasePositionLaw d β)) (measurable_id : Measurable (id : Path Circle → _)) hm
    rw [probabilityMap_id] at hp
    rw [hp,
      probability_map_comp _ (measurable_id.prodMap hm) hc.measurable]
    rfl
  have hh : Tendsto (fun j => (iid (ρj j)).prod bg) atTop (𝓝 ((iid ρ).prod bg)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((iid_converges hρ).prodMk_nhds
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => bg) atTop (𝓝 bg)))
  simpa only [he] using
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hc)

private theorem model_step_rotated (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (K : PartSize → Circle) (c : Circle) :
    model χ w d β (rotateLaw c (stepNoiseLaw K)) = MovingStage.modelLaw K χ w d β := by
  have hci : Measurable (fun z : Circle => c * z) := measurable_const.mul measurable_id
  have hi : iid (rotateLaw c (stepNoiseLaw K)) =
      (iid (stepNoiseLaw K)).map (rotateWord c) := by
    apply Subtype.ext
    exact (Measure.infinitePi_map_pi _ (fun _ => hci)).symm
  change _ = MovingStageSpec.modelLaw K χ w d β
  rw [← MovingStage.rotation K χ w d β c, model, hi]
  let bg := withResidues (polynomialPhasePositionLaw d β)
  change ((((iid (stepNoiseLaw K)).map (rotateWord c)).prod bg).map (modelRead χ w)) =
    (((iid (stepNoiseLaw K)).prod bg).map (modelRead χ w)).map (rotateMarked c)
  have hp := ProbabilityMeasure.map_prod_map (iid (stepNoiseLaw K)) bg
    (continuous_rotateWord c).measurable (measurable_id : Measurable (id : Observation → _))
  rw [probabilityMap_id] at hp
  rw [hp,
    probability_map_comp _ ((continuous_rotateWord c).measurable.prodMap measurable_id)
      (measurable_modelRead χ w),
    probability_map_comp _ (measurable_modelRead χ w) (continuous_rotateMarked c).measurable]
  congr 1
  funext x
  refine Prod.ext rfl (Prod.ext rfl (funext fun h => ?_))
  change _ * _ * (c * _) = c * (_ * _ * _)
  ac_rfl

private abbrev basePhase (χ : ModelCharacter) (w : Phase) (t : ℝ) : Phase :=
  characterStar χ * w * twist t

private abbrev law (F : Phase) (N : Positive) := markedEmpiricalLaw F.circleExtend N

private def budget (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem budget_pos (j : ℕ) : 0 < budget j := by unfold budget; positivity

private theorem budget_tendsto : Tendsto budget atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem discrepancy_congr {B : ℕ} {a b c d : ℕ → Circle}
    (ha : ∀ p, p.Prime → p ≤ B → a p = b p)
    (hc : ∀ p, p.Prime → p ≤ B → c p = d p) :
    OldPrimesSpec.discrepancy B a c = OldPrimesSpec.discrepancy B b d := by
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  rw [ha p hp'.2 (Finset.mem_Icc.mp hp'.1).2, hc p hp'.2 (Finset.mem_Icc.mp hp'.1).2]

private theorem convergence_of_restored (B : ℕ → ℕ) (N : ℕ → Positive) (F : Phase)
    (I : ℕ → Phase) (μ : MarkedLaw Circle) (hN : TwistLimitsSpec.CutoffsDiverge N)
    (hag : ∀ j p, p.Prime → B j < p → p ≤ (N j : ℕ) → F p = I j p)
    (herr : ∀ j, OldPrimesSpec.discrepancy (B j) F (I j) < budget j)
    (hI : Tendsto (fun j => law (I j) (N j)) atTop (𝓝 μ)) :
    Tendsto (fun j => law F (N j)) atTop (𝓝 μ) := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric ProfiniteInt
  apply tendsto_marked_of_windows
  intro H
  let win : (ProfiniteInt × ℝ × Path Circle) → (ProfiniteInt × ℝ) × (H → Circle) :=
    fun x => ((x.1, x.2.1), fun h : H => x.2.2 h)
  have hwin : Continuous win :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk
      (continuous_pi fun h : H => (continuous_apply (h : ℤ)).comp continuous_snd.snd)
  change Tendsto (fun j => (law F (N j)).map win) atTop (𝓝 (μ.map win))
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb ⟨A, hA⟩
  let g : BoundedContinuousFunction ((ProfiniteInt × ℝ) × (H → Circle)) ℝ :=
    ⟨⟨f, hA.continuous⟩, hb⟩
  let test := g.compContinuous ⟨win, hwin⟩
  have hg (z : ProfiniteInt) (u : ℝ) (x y : Path Circle) :
      |test (z, u, x) - test (z, u, y)| ≤
        (A : ℝ) * ∑ h ∈ H, ‖(x h : ℂ) - (y h : ℂ)‖ := by
    rw [← Real.dist_eq]
    apply (hA.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ A.coe_nonneg
    change dist ((z, u), fun h : H => x h) ((z, u), fun h : H => y h) ≤ _
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    apply (dist_pi_le_iff (by positivity)).mpr
    intro h
    change dist (x (h : ℤ) : ℂ) (y (h : ℤ) : ℂ) ≤ _
    rw [dist_eq_norm]
    exact Finset.single_le_sum (fun i _ => norm_nonneg ((x i : ℂ) - (y i : ℂ))) h.property
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hI) test
  have he (ν : MarkedLaw Circle) :
      (∫ x, f x ∂(ν.map win : Measure _)) = ∫ x, test x ∂(ν : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hwin.measurable.aemeasurable hA.continuous.measurable.aestronglyMeasurable]
    rfl
  simp only [he]
  have hsmall (h : ℤ) :
      Tendsto (fun j => budget j + 2 * (h.natAbs : ℝ) / ((N j : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using budget_tendsto.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN) :
        Tendsto (fun j => 2 * (h.natAbs : ℝ) / ((N j : ℕ) : ℝ)) atTop (𝓝 0))
  have hbound : Tendsto (fun j => (A : ℝ) * ∑ h ∈ H,
      (budget j + 2 * (h.natAbs : ℝ) / ((N j : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum H (fun h _ => hsmall h)).const_mul (A : ℝ)
  have hdist : Tendsto (fun j => (∫ x, test x ∂(law F (N j) : Measure _)) -
      ∫ x, test x ∂(law (I j) (N j) : Measure _)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hbound
    apply (restoration_test_bound (B j) (N j) F (I j) (hag j) H test A A.coe_nonneg hg).trans
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ => add_le_add_left (herr j).le _) A.coe_nonneg
  simpa using hdist.add hlim

private theorem block (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    (B j : ℕ) (old : Phase) (S : Set Positive) (hS : ∀ D, ∃ N ∈ S, D < N)
    (U : Set (MarkedLaw Circle)) (hU : U ∈ 𝓝 (MovingStage.modelLaw K χ w d β))
    (P : Positive → Prop) (hP : ∀ᶠ N in atTop, P N) :
    ∃ (N : Positive) (t : ℝ) (F : Phase),
      B < (N : ℕ) ∧ N ∈ S ∧ P N ∧
      (∀ p : ℕ, p.Prime → p ≤ B → F p = old p) ∧
      (∀ p : ℕ, p.Prime → B < p → p ≤ (N : ℕ) → F p = idealPhase K χ w N t p) ∧
      OldPrimesSpec.discrepancy B old (basePhase χ w t) < budget j ∧
      (∀ p ∈ (Finset.Icc 1 B).filter Nat.Prime, stepPhase K N p = 1) ∧
      law (idealPhase K χ w N t) N ∈ U ∧
      (j : ℝ) ≤ |t| / ((N : ℕ) : ℝ) ^ ((d : ℕ) - 1) ∧
      dist (t / ((N : ℕ) : ℝ) ^ (d : ℕ)) β < budget j ∧
      t ≤ OldPrimesSpec.targetTime d β (1 / 2) N := by
  let T := OldPrimesSpec.targetTime d β (1 / 2)
  obtain ⟨L, hL, hfit⟩ := OldPrimes.fitOldValues B (budget j) (budget_pos j)
  choose t ht ht' herr using fun n : Positive => hfit old χ w (T n)
  let n (k : ℕ) : Positive := ⟨k + 1, Nat.succ_pos k⟩
  have hn : TwistLimitsSpec.CutoffsDiverge n := by
    exact tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have hs := OldPrimes.boundedAdjustmentScale d β (1 / 2) (by norm_num) (by norm_num)
    n (t ∘ n) hn ⟨L, fun k => abs_le.mpr ⟨by dsimp; linarith [ht (n k)],
      by dsimp; linarith [ht' (n k)]⟩⟩
  have hconv := (MovingStage.convergence K hK χ w hw d β n (t ∘ n) hn hs).2
  have hsmall : ∀ᶠ N : Positive in atTop,
      ∀ p ∈ (Finset.Icc 1 B).filter Nat.Prime, stepPhase K N p = 1 :=
    (Finset.eventually_all _).mpr fun p hp =>
      eventually_stepPhase_prime_eq_one hK p (Finset.mem_filter.mp hp).2
  have h : ∀ᶠ k in atTop,
      B + 1 ≤ (n k : ℕ) ∧ P (n k) ∧
      (∀ p ∈ (Finset.Icc 1 B).filter Nat.Prime, stepPhase K (n k) p = 1) ∧
      law (idealPhase K χ w (n k) (t (n k))) (n k) ∈ U ∧
      (j : ℝ) ≤ |t (n k)| / ((n k : ℕ) : ℝ) ^ ((d : ℕ) - 1) ∧
      dist (t (n k) / ((n k : ℕ) : ℝ) ^ (d : ℕ)) β < budget j := by
    have hnat : Tendsto n atTop atTop := tendsto_atTop.mpr fun D =>
      (tendsto_atTop.mp hn (D : ℕ)).mono fun _ hk => hk
    filter_upwards [tendsto_atTop.mp hn (B + 1), hnat.eventually hP,
      hnat.eventually hsmall, hconv.eventually hU, tendsto_atTop.mp hs.1 (j : ℝ),
      Metric.tendsto_nhds.mp hs.2 (budget j) (budget_pos j)] with k hB hPN hstep htest hk₁ hk₂
    exact ⟨hB, hPN, hstep, htest, hk₁, hk₂⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  obtain ⟨N, hNS, hN⟩ := hS (n k)
  have he : n ((N : ℕ) - 1) = N := by
    apply Subtype.ext
    change (N : ℕ) - 1 + 1 = (N : ℕ)
    have := N.pos
    omega
  have hle : k ≤ (N : ℕ) - 1 := by
    change k + 1 < (N : ℕ) at hN
    omega
  obtain ⟨hB, hPN, hstep, htest, ht₁, ht₂⟩ := by simpa only [he] using hk _ hle
  obtain ⟨F, hF, hFi, _⟩ := OldPrimes.restorePrimeValues B (N : ℕ) (by omega)
    old (fun _ => 1) (idealPhase K χ w N (t N))
  exact ⟨N, t N, F, by omega, hNS, hPN, hF, hFi, herr N, hstep, htest, ht₁, ht₂, ht' N⟩

private def sampledEnergy (K : PartSize → Circle) (N : Positive) : ℝ :=
  delta (N : ℕ) (stepPhase K N) 1

private theorem norm_circle_sub_le_two (a b : Circle) : ‖(a : ℂ) - (b : ℂ)‖ ≤ 2 := by
  simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (a : ℂ) (b : ℂ)

private theorem delta_bound (χ : ModelCharacter) (w : Phase) (t : ℝ)
    (K : PartSize → Circle) (N : Positive) (F : Phase) (B : ℕ)
    (hB : B ≤ (N : ℕ))
    (hF : ∀ p : ℕ, p.Prime → B < p → p ≤ (N : ℕ) → F p = idealPhase K χ w N t p) :
    delta (N : ℕ) F (basePhase χ w t) ≤
      2 * OldPrimesSpec.discrepancy B F (basePhase χ w t) + sampledEnergy K N := by
  classical
  let s := (Finset.Icc 1 (N : ℕ)).filter Nat.Prime
  let q := (Finset.Icc 1 B).filter Nat.Prime
  have hq : q ⊆ s := by
    intro p hp
    simp only [q, s, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hB⟩, hp.2⟩
  let val (p : ℕ) := ‖(F p : ℂ) - (basePhase χ w t p : ℂ)‖
  let en (p : ℕ) := ‖(stepPhase K N p : ℂ) - 1‖ ^ 2 / (p : ℝ)
  change (∑ p ∈ s, val p ^ 2 / (p : ℝ)) ≤
    2 * (∑ p ∈ q, val p / ((p : ℝ) - 1)) + ∑ p ∈ s, en p
  rw [← Finset.sum_sdiff hq, Finset.mul_sum]
  rw [add_comm (∑ p ∈ q, 2 * (val p / ((p : ℝ) - 1)))]
  apply add_le_add
  · exact (Finset.sum_le_sum fun p hp => by
      have hm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1)
      have hpB : B < p := by
        by_contra! hle
        exact (Finset.mem_sdiff.mp hp).2
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.1).1, hle⟩, hm.2⟩)
      have he : val p = ‖(stepPhase K N p : ℂ) - 1‖ := by
        dsimp [val]
        rw [hF p hm.2 hpB (Finset.mem_Icc.mp hm.1).2]
        change ‖↑(basePhase χ w t p * stepPhase K N p) - (basePhase χ w t p : ℂ)‖ = _
        rw [Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
      rw [he]).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun p _ _ => by dsimp [en]; positivity)
  · apply Finset.sum_le_sum
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hv : val p ≤ 2 := norm_circle_sub_le_two _ _
    have h0 : 0 ≤ val p := norm_nonneg _
    calc
      val p ^ 2 / (p : ℝ) ≤ (2 * val p) / (p : ℝ) := by gcongr; nlinarith
      _ ≤ (2 * val p) / ((p : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = _ := by ring

private structure Stage where
  N : Positive
  t : ℝ
  phase : Phase

private theorem diagonal (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (K : ℕ → PartSize → Circle)
    (hK : ∀ j, IsIntervalStepMark (K j)) (μ : MarkedLaw Circle)
    (hμ : Tendsto (fun j => MovingStage.modelLaw (K j) χ w d β) atTop (𝓝 μ))
    (S : Set Positive) (hS : ∀ D, ∃ N ∈ S, D < N) (B : ℕ) (old : ℕ → Circle)
    (P : ℕ → Positive → Prop) (hP : ∀ j, ∀ᶠ N in atTop, P j N) :
    ∃ (F : Phase) (N : ℕ → Positive) (t : ℕ → ℝ),
      (∀ p : ℕ, p.Prime → p ≤ B → F p = old p) ∧
      StrictMono N ∧ (∀ j, N j ∈ S) ∧
      IsMarkedShiftLimitAlong (fun _ => F.circleExtend) N μ ∧
      HasPolynomialScale d β N t ∧
      (∀ j, t j ≤ OldPrimesSpec.targetTime d β (1 / 2) (N j)) ∧
      ∀ j, P j (N j) ∧ delta (N j : ℕ) F (basePhase χ w (t j)) ≤
        2 * budget j + sampledEnergy (K j) (N j) := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric (MarkedLaw Circle)
  let M j := MovingStage.modelLaw (K j) χ w d β
  choose N t F hlt hNS hPN hF hFi hcost hmark hnear hlow hhigh htime using
    fun (j : ℕ) (s : Stage) => block χ w hw d β (K j) (hK j) s.N.val j s.phase
      S hS (Metric.ball (M j) (budget j)) (Metric.ball_mem_nhds _ (budget_pos j)) (P j) (hP j)
  let s : ℕ → Stage := Nat.rec
    ⟨⟨B + 1, Nat.succ_pos B⟩, 0, ofPrimeValues old⟩
    (fun j a => ⟨N j a, t j a, F j a⟩)
  have hs (j : ℕ) : s (j + 1) = ⟨N j (s j), t j (s j), F j (s j)⟩ := rfl
  have hm : StrictMono (fun j => (s j).N) :=
    strictMono_nat_of_lt_succ fun j => hlt j (s j)
  have hmn : StrictMono (fun j => (s j).N.val) :=
    strictMono_nat_of_lt_succ fun j => hlt j (s j)
  have htop := hmn.tendsto_atTop
  have hp (p : ℕ) : ∃ j, p ≤ (s j).N.val :=
    (tendsto_atTop.mp htop p).exists
  -- Every later stage preserves the prime value at the first cutoff covering it.
  let permanent := ofPrimeValues fun p => (s (Nat.find (hp p))).phase p
  have hag (j p : ℕ) (hprime : p.Prime) (hle : p ≤ (s j).N.val) :
      permanent p = (s j).phase p := by
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ p hprime]
    have stable (k : ℕ) : (s (Nat.find (hp p) + k)).phase p =
        (s (Nat.find (hp p))).phase p := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ, hs, hF _ _ _ hprime
          ((Nat.find_spec (hp p)).trans (hmn.monotone (Nat.le_add_right _ _))), ih]
    simpa only [Nat.add_sub_of_le (Nat.find_min' (hp p) hle)] using
      (stable (j - Nat.find (hp p))).symm
  let n j := (s (j + 1)).N
  let time j := (s (j + 1)).t
  let I j := idealPhase (K j) χ w (n j) (time j)
  have hdiv : TwistLimitsSpec.CutoffsDiverge n := htop.comp (tendsto_add_atTop_nat 1)
  have hagnew (j p : ℕ) (hpp : p.Prime) (hpo : (s j).N.val < p) (hpn : p ≤ (n j : ℕ)) :
      permanent p = I j p :=
    (hag (j + 1) p hpp hpn).trans (hFi j (s j) p hpp hpo hpn)
  have hbase (j : ℕ) : OldPrimesSpec.discrepancy (s j).N.val permanent (basePhase χ w (time j))
      < budget j := by
    rw [discrepancy_congr (hag j) (fun _ _ _ => rfl)]
    exact hcost j (s j)
  have herr (j : ℕ) : OldPrimesSpec.discrepancy (s j).N.val permanent (I j) < budget j := by
    rw [discrepancy_congr (fun _ _ _ => rfl) (fun p hpp hle => ?_)]
    · exact hbase j
    · have hpone := hmark j (s j) p
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, hle⟩, hpp⟩)
      change basePhase χ w (time j) p * stepPhase (K j) (n j) p = basePhase χ w (time j) p
      rw [show stepPhase (K j) (n j) p = 1 from hpone, mul_one]
  have hI : Tendsto (fun j => law (I j) (n j)) atTop (𝓝 μ) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun j => budget j + dist (M j) μ) (fun _ => dist_nonneg) (fun j => ?_) ?_
    · exact (dist_triangle _ (M j) _).trans
        (add_le_add_left (hnear j (s j)).le _)
    · simpa using budget_tendsto.add (tendsto_iff_dist_tendsto_zero.mp hμ)
  refine ⟨permanent, n, time, ?_, fun i j hij => hm (Nat.succ_lt_succ hij),
    fun j => hNS j (s j), ⟨hdiv, convergence_of_restored _ _ _ _ _ hdiv hagnew herr hI⟩,
    ⟨?_, ?_⟩, fun j => htime j (s j), fun j => ⟨hPN j (s j), ?_⟩⟩
  · intro p hpp hpB
    rw [hag 0 p hpp (hpB.trans (Nat.le_succ _))]
    exact ShiftLimits.Phase.ofPrimeValues_apply_prime _ p hpp
  · exact tendsto_atTop_mono (fun j => hlow j (s j)) tendsto_natCast_atTop_atTop
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hhigh j (s j)).le) budget_tendsto)
  · exact (delta_bound χ w _ (K j) (n j) permanent _ (hlt j (s j)).le (hagnew j)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hbase j).le (show (0 : ℝ) ≤ 2 by norm_num)) _)

theorem realization : realizationStatement := by
  intro χ w hw d β ρ hρ S hS B old
  obtain ⟨σ, hσ, hlim⟩ := mem_closure_iff_seq_limit.mp hρ
  choose K hK hstep using hσ
  have hmodel : Tendsto (fun j => MovingStage.modelLaw (K j) χ w d β) atTop
      (𝓝 (movingLaw χ w d β ρ)) := by
    have he (j : ℕ) : model χ w d β (σ j) = MovingStage.modelLaw (K j) χ w d β := by
      rw [← hstep j]
      rfl
    simpa only [he, model_eq χ w d β ρ] using model_converges χ w d β hlim
  obtain ⟨F, N, _, hF, hN, hNS, hlimF, _⟩ :=
    diagonal χ w hw d β K hK _ hmodel S hS B old (fun _ _ => True) (fun _ => eventually_true _)
  exact ⟨F, N, hF, hN, hNS, hlimF⟩

open ShiftLimits.BinIntensitySpec (piece primePieceMeasure pieceDensity largePrimes)
open private primeFinite densityFinite primeFinite_limit finiteMeasure_open_lower
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

private def energyWeight (K : PartSize → Circle) (x : ℝ) : ℝ :=
  ‖(1 : ℂ) - (NoiseSpec.extendMark (E := Circle) K x : ℂ)‖ ^ 2

private theorem extendMark_finiteRange {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    (range (extendMark K)).Finite := by
  classical
  obtain ⟨cuts, hcuts⟩ := hK.1
  let pattern (x : PartSize) (a : cuts) : Bool × Bool :=
    (decide ((x : ℝ) < a.val), decide (a.val < (x : ℝ)))
  have hf : K.FactorsThrough pattern := by
    intro x y hxy
    apply hcuts x y
    intro a ha
    have he := congrFun hxy (⟨a, ha⟩ : cuts)
    exact ⟨by simpa [pattern] using congrArg Prod.fst he,
      by simpa [pattern] using congrArg Prod.snd he⟩
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff K).mp hf
  refine ((finite_range f).insert 1).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · exact Or.inr ⟨pattern ⟨x, hx⟩, by simp [NoiseSpec.extendMark, hx, hf, Function.comp_def]⟩
  · exact Or.inl (by simp [NoiseSpec.extendMark, hx])

private theorem energy_simple (K : PartSize → Circle) (hK : IsIntervalStepMark K) :
    ∃ f : SimpleFunc ℝ ℝ, (f : ℝ → ℝ) = energyWeight K := by
  have hm : Measurable (energyWeight K) := by
    unfold energyWeight
    exact (measurable_const.sub (continuous_subtype_val.measurable.comp
      (measurableExtendMark hK))).norm.pow_const _
  refine ⟨⟨energyWeight K, fun y => hm (measurableSet_singleton y), ?_⟩, rfl⟩
  let weight (z : Circle) := ‖(1 : ℂ) - (z : ℂ)‖ ^ 2
  change (range (weight ∘ NoiseSpec.extendMark K)).Finite
  rw [Set.range_comp]
  exact (extendMark_finiteRange hK).image weight

private theorem energy_locally_constant (K : PartSize → Circle) (hK : IsIntervalStepMark K) :
    ∃ exceptional : Finset ℝ, ∀ x ∉ exceptional,
      ∀ᶠ y in 𝓝 x, energyWeight K y = energyWeight K x := by
  classical
  obtain ⟨cuts, hcuts⟩ := hK.1
  let exceptional := insert 0 (insert 1 cuts)
  refine ⟨exceptional, fun x hx => ?_⟩
  have hc : ∀ a ∈ exceptional, ∀ᶠ y in 𝓝 x,
      (x < a ↔ y < a) ∧ (a < x ↔ a < y) := by
    intro a ha
    have hne : x ≠ a := fun e => hx (e ▸ ha)
    rcases lt_or_gt_of_ne hne with hl | hl
    · filter_upwards [Iio_mem_nhds hl] with y hy
      exact ⟨iff_of_true hl hy, iff_of_false (not_lt_of_ge hl.le) (not_lt_of_ge hy.le)⟩
    · filter_upwards [Ioi_mem_nhds hl] with y hy
      exact ⟨iff_of_false (not_lt_of_ge hl.le) (not_lt_of_ge hy.le), iff_of_true hl hy⟩
  filter_upwards [(Finset.eventually_all _).mpr hc] with y hy
  have hxy : x ∈ Ioc (0 : ℝ) 1 ↔ y ∈ Ioc (0 : ℝ) 1 :=
    and_congr (hy 0 (by simp [exceptional])).2
      (by simpa only [not_lt] using not_congr (hy 1 (by simp [exceptional])).2)
  by_cases hx' : x ∈ Ioc (0 : ℝ) 1
  · have hy' := hxy.mp hx'
    unfold energyWeight NoiseSpec.extendMark
    rw [dite_eq_left hx', dite_eq_left hy']
    rw [hcuts ⟨y, hy'⟩ ⟨x, hx'⟩ fun a ha =>
      ⟨(hy a (by simp [exceptional, ha])).1.symm, (hy a (by simp [exceptional, ha])).2.symm⟩]
  · simp [energyWeight, NoiseSpec.extendMark, hx', mt hxy.mpr hx']

private theorem energy_limit (K : PartSize → Circle) (hK : IsIntervalStepMark K) :
    Tendsto (sampledEnergy K) atTop (𝓝 (stepEnergy K)) := by
  classical
  obtain ⟨δ₀, hδ₀, hzero⟩ := hK.2
  let δ := min δ₀ (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  have hzeroweight {x : ℝ} (hx : x ≤ δ) : energyWeight K x = 0 := by
    by_cases hmem : x ∈ Ioc (0 : ℝ) 1
    · have h := hzero ⟨x, hmem⟩ (hx.trans (min_le_left _ _))
      simp [energyWeight, NoiseSpec.extendMark, hmem, h]
    · simp [energyWeight, NoiseSpec.extendMark, hmem]
  obtain ⟨f, hf⟩ := energy_simple K hK
  obtain ⟨cuts, hcuts⟩ := energy_locally_constant K hK
  have hfront (k : ℝ) : frontier (f ⁻¹' {k}) ⊆ (cuts : Set ℝ) := by
    intro x hx
    by_contra hxc
    have he : ∀ᶠ y in 𝓝 x, f y = f x := by simpa only [hf] using hcuts x hxc
    have hmem : f ⁻¹' {f x} ∈ 𝓝 x := he
    by_cases h : f x = k
    · exact hx.2 (mem_interior_iff_mem_nhds.mpr (h ▸ hmem))
    · have hcompl : (f ⁻¹' {k})ᶜ ∈ 𝓝 x := mem_of_superset hmem fun y hy => by
        change f y = f x at hy
        simpa only [mem_compl_iff, mem_preimage, mem_singleton_iff, hy] using h
      have hi := mem_interior_iff_mem_nhds.mpr hcompl
      rw [interior_compl] at hi
      exact hi hx.1
  -- Fibers of the weight are continuity sets for the logarithmic density.
  have hmass (k : ℝ) : Tendsto (fun n : ℕ => (primePieceMeasure δ n).real (f ⁻¹' {k}))
      atTop (𝓝 ((pieceDensity δ).real (f ⁻¹' {k}))) := by
    have hnull : pieceDensity δ (frontier (f ⁻¹' {k})) = 0 := measure_mono_null (hfront k)
      (withDensity_absolutelyContinuous _ _ (Measure.restrict_le_self.absolutelyContinuous
        (cuts.finite_toSet.countable.measure_zero volume)))
    have hlim := primeFinite_limit δ
    have h := tendsto_measure_of_le_liminf_measure_of_limsup_measure_le
      interior_subset subset_closure hnull (finiteMeasure_open_lower hlim isOpen_interior)
      (FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_closure)
    exact ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp h
  have hint : Tendsto (fun n : ℕ => ∫ x, energyWeight K x ∂primePieceMeasure δ n)
      atTop (𝓝 (∫ x, energyWeight K x ∂pieceDensity δ)) := by
    simp only [← hf, f.integral_eq_sum f.integrable_of_isFiniteMeasure]
    simp only [smul_eq_mul]
    exact tendsto_finsetSum _ (fun k _ => (hmass k).mul_const k)
  have htarget : (∫ x, energyWeight K x ∂pieceDensity δ) = stepEnergy K := by
    rw [pieceDensity, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    symm
    unfold stepEnergy MovingPowerSpec.stepEnergy
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left hδ.le) (fun x hx => ?_)]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change energyWeight K x / x = (ENNReal.ofReal x⁻¹).toReal * energyWeight K x
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hδ.trans hx.1).le)]
      unfold energyWeight
      ring
    · change energyWeight K x / x = 0
      rw [hzeroweight (by by_contra! hh; exact hx.2 ⟨hh, hx.1.2⟩), zero_div]
  rw [← htarget]
  apply (hint.comp cutoff_tendsto).congr'
  refine Eventually.of_forall fun N => ?_
  change (∫ x, energyWeight K x ∂(∑ p ∈ largePrimes δ (N : ℕ),
    ENNReal.ofReal ((p : ℝ)⁻¹) • Measure.dirac (piece (N : ℕ) p))) = _
  rw [integral_finsetSum_measure (fun p _ => ?_)]
  · simp_rw [integral_smul_measure, integral_dirac' _ _ (hf ▸ f.measurable.stronglyMeasurable),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul]
    let s := (Finset.Icc 1 (N : ℕ)).filter Nat.Prime
    let q := largePrimes δ (N : ℕ)
    have hq : q = s.filter (fun p => δ < piece (N : ℕ) p) := by
      ext p
      simp only [q, s, largePrimes, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hle, hp, hh⟩
        exact ⟨⟨⟨hp.pos, by omega⟩, hp⟩, hh⟩
      · rintro ⟨⟨⟨_, hle⟩, hp⟩, hh⟩
        exact ⟨by omega, hp, hh⟩
    change (∑ p ∈ q, (p : ℝ)⁻¹ * energyWeight K (piece (N : ℕ) p)) =
      ∑ p ∈ s, ‖(stepPhase K N p : ℂ) - (1 : Circle)‖ ^ 2 / (p : ℝ)
    rw [hq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpN, hprime⟩ := Finset.mem_filter.mp hp
    rw [show stepPhase K N p = extendMark K (piece (N : ℕ) p) by
      unfold stepPhase; rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hprime,
        ite_eq_left (Finset.mem_Icc.mp hpN).2]]
    rw [Circle.coe_one, norm_sub_rev, div_eq_mul_inv, mul_comm]
    split_ifs with h
    · rfl
    · change 0 = energyWeight K (piece (N : ℕ) p) * (p : ℝ)⁻¹
      rw [hzeroweight (le_of_not_gt h), zero_mul]
  · apply Integrable.smul_measure
    · exact integrable_dirac (by simp)
    · exact ENNReal.ofReal_ne_top

theorem boundedEnergyRealization : boundedEnergyRealizationStatement := by
  intro χ w hw d β ρ K c hK hρ henergy S hS B old
  obtain ⟨C, hC⟩ := henergy
  have hmodel : Tendsto (fun j => MovingStage.modelLaw (K j) χ w d β) atTop
      (𝓝 (movingLaw χ w d β ρ)) := by
    simpa only [model_step_rotated, model_eq χ w d β ρ] using model_converges χ w d β hρ
  have hP (j : ℕ) : ∀ᶠ N in atTop, sampledEnergy (K j) N < stepEnergy (K j) + 1 :=
    (energy_limit (K j) (hK j)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨F, N, t, hF, hmono, hNS, hlim, hs, ht, hbound⟩ :=
    diagonal χ w hw d β K hK _ hmodel S hS B old _ hP
  refine ⟨F, N, t, hF, hmono, hNS, hlim, hs, ht, C + 3, fun j => ?_⟩
  have hb : budget j ≤ 1 := by
    simpa only [budget, div_one] using one_div_le_one_div_of_le zero_lt_one
      (show (1 : ℝ) ≤ (j : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) j])
  linarith [(hbound j).1, (hbound j).2, hC j]

end
end ComplexShiftLimits.MovingPower
