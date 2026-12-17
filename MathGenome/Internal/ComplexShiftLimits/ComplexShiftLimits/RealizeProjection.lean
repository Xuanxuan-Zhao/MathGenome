import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RealizeProjection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SimultaneousStage
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.Normed.Group.Tannery
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace ComplexShiftLimits

open ShiftSpec ResidueSpec NoiseSpec JointModelSpec SimultaneousStageSpec

noncomputable section

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

private theorem map_comp_probability {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : ProbabilityMeasure A)
    {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem iid_tendsto {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {ν : ℕ → ProbabilityMeasure E}
    {ρ : ProbabilityMeasure E} (h : Tendsto ν atTop (𝓝 ρ)) :
    Tendsto (fun j => ShiftLimits.ProcessSpec.iid (ν j)) atTop
      (𝓝 (ShiftLimits.ProcessSpec.iid ρ)) := by
  apply (ShiftLimits.weakConverges_iff_finiteMarginals _ _).2
  intro H
  have he (μ : ProbabilityMeasure E) :
      ShiftLimits.ProcessSpec.finiteMarginal H (ShiftLimits.ProcessSpec.iid μ) =
        ProbabilityMeasure.pi (fun _ : H => μ) := by
    exact Subtype.ext ((ShiftLimits.eq_iid_iff_finiteMarginals _ _).1 rfl H)
  simp only [he]
  exact ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun _ => h)

private abbrev replaceNoise {s b l : ℕ} (a : JointModelData s b l)
    (ρ : ProbabilityMeasure (Torus l)) : JointModelData s b l :=
  { a with ρ := ρ }

/-- The marked signal has a fixed law. Only the independent noise law varies. -/
private theorem projectedNoise_tendsto {s b l : ℕ} (a : JointModelData s b l)
    {ν : ℕ → ProbabilityMeasure (Torus l)} (h : Tendsto ν atTop (𝓝 a.ρ)) :
    Tendsto (fun j => jointProjectedMarkedLaw (replaceNoise a (ν j))) atTop
      (𝓝 (jointProjectedMarkedLaw a)) := by
  let Base := ProfiniteInt × (ℝ × JointLowerAngles a)
  let Word := Path (Torus (b + l))
  let base : ProbabilityMeasure Base := ⟨residueHaar.prod
    ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (jointLowerAngleLaw a : Measure _)), inferInstance⟩
  let signal (x : Base) : ProfiniteInt × ℝ × Word :=
    (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2)
  let attach (x : (ProfiniteInt × ℝ × Word) × Word) : ProfiniteInt × ℝ × Word :=
    (x.1.1, x.1.2.1, x.1.2.2 * x.2)
  let assoc : Base × Word ≃ᵐ JointModelSample a := MeasurableEquiv.prodAssoc
  have hsig : Measurable signal := by
    have hi : Measurable (fun x : Base => assoc (x, (1 : Word))) :=
      assoc.measurable.comp (measurable_id.prodMk measurable_const)
    have heq : signal = (fun x : Base => jointProjectedSample a (assoc (x, (1 : Word)))) := by
      funext x
      change (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2) =
        (x.1, x.2.1, jointSignalWord a x.1 x.2.1 x.2.2 * 1)
      rw [mul_one]
    rw [heq]
    exact (measurableJointProjectedSample a).comp hi
  have hatt : Continuous attach :=
    continuous_fst.fst.prodMk
      (continuous_fst.snd.fst.prodMk (continuous_fst.snd.snd.mul continuous_snd))
  let noise (ρ : ProbabilityMeasure (Torus l)) :=
    ShiftLimits.ProcessSpec.iid (ρ.map (jointNoiseEmbedding b))
  have hnoise : Tendsto (fun j => noise (ν j)) atTop (𝓝 (noise a.ρ)) := by
    apply iid_tendsto
    apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    exact continuous_pi fun i => Fin.addCases
      (fun k => by simpa [JointModelSpec.jointNoiseEmbedding, Fin.append_left, Fin.append_right] using
        (continuous_const : Continuous (fun _ : Torus l => (1 : Circle))))
      (fun k => by simpa [JointModelSpec.jointNoiseEmbedding, Fin.append_left, Fin.append_right] using
        (continuous_apply k : Continuous (fun x : Torus l => x k))) i
  have he (ρ : ProbabilityMeasure (Torus l)) :
      jointProjectedMarkedLaw (replaceNoise a ρ) =
        ((base.map signal).prod (noise ρ)).map attach := by
    let μ := base.prod (noise ρ)
    have hm : μ.map (Prod.map signal id) = (base.map signal).prod (noise ρ) := by
      apply Subtype.ext
      change Measure.map (Prod.map signal id) ((base : Measure Base).prod (noise ρ : Measure Word)) =
        (Measure.map signal (base : Measure Base)).prod (noise ρ : Measure Word)
      simpa only [Measure.map_id] using
        (Measure.map_prod_map (base : Measure Base) (noise ρ : Measure Word) hsig measurable_id).symm
    have hassoc : μ.map assoc = jointModelInputLaw (replaceNoise a ρ) := by
      apply Subtype.ext
      exact Measure.prodAssoc_prod
    have heq : attach ∘ Prod.map signal id =
        JointModelSpec.jointProjectedSample a ∘ assoc := rfl
    change (jointModelInputLaw (replaceNoise a ρ)).map (JointModelSpec.jointProjectedSample a) = _
    calc
      _ = (μ.map assoc).map (JointModelSpec.jointProjectedSample a) :=
        congrArg (fun P : ProbabilityMeasure (JointModelSample a) =>
          P.map (JointModelSpec.jointProjectedSample a)) hassoc.symm
      _ = μ.map (JointModelSpec.jointProjectedSample a ∘ assoc) :=
        map_comp_probability μ assoc.measurable (measurableJointProjectedSample a)
      _ = _ := by
        rw [← heq, ← map_comp_probability μ (hsig.prodMap measurable_id) hatt.measurable, hm]
  have ha : replaceNoise a a.ρ = a := by cases a; rfl
  suffices hh : Tendsto (fun j => jointProjectedMarkedLaw (replaceNoise a (ν j))) atTop
      (𝓝 (jointProjectedMarkedLaw (replaceNoise a a.ρ))) by simpa only [ha] using hh
  simp only [he]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hnoise)) hatt


private def meanSiteError (N : Positive) (f g : Phase) (h : ℤ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ),
    ‖(f.circleExtend ((n : ℤ) + h) : ℂ) - (g.circleExtend ((n : ℤ) + h) : ℂ)‖) /
    ((N : ℕ) : ℝ)

private def tolerance (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

private theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) := by
  unfold tolerance
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop)

/-- Select an ideal row within the stage tolerance in the weak topology,
and retain the restored row through a growing window beyond its cutoff. -/
private theorem diagonalStages {s b l : ℕ} (a : JointModelData s b l) (N : ℕ → Positive)
    (K : ℕ → PartSize → Torus l) (hK : ∀ k, IsIntervalStepMark (K k))
    (hw : ∀ i, AdmissiblePhase (a.w i)) (hind : independentLeading a.degree a.β)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hη : Tendsto (fun j => jointFixedCentre a (N j)) atTop (𝓝 a.η)) :
    ∃ (φ : ℕ → ℕ) (actual ideal : ℕ → Fin l → Phase), StrictMono φ ∧
      StrictMono (fun k => (N (φ k) : ℕ)) ∧
      (∀ k i p, p.Prime → p ≤ (N (φ k) : ℕ) + k + 1 →
        actual (k + 1) i p = actual k i p) ∧
      (∀ k i h, meanSiteError (N (φ k)) (actual k i) (ideal k i) h ≤
        tolerance k + 2 * (h.natAbs : ℝ) / ((N (φ k) : ℕ) : ℝ)) ∧
      (Tendsto (fun k => jointProjectedMarkedLaw (replaceNoise a (stepNoiseLaw (K k))))
        atTop (𝓝 (jointProjectedMarkedLaw a)) →
       Tendsto (fun k => ShiftSpec.markedEmpiricalLaw (phaseRow (fixedPhase a) (ideal k))
         (N (φ k))) atTop (𝓝 (jointProjectedMarkedLaw a))) := by
  let E := ProfiniteInt × ℝ × Path (Torus (b + l))
  let : BorelSpace (Path (Torus (b + l))) := Pi.borelSpace
  let : BorelSpace (ℝ × Path (Torus (b + l))) := Prod.borelSpace
  let : BorelSpace (ProfiniteInt × ℝ × Path (Torus (b + l))) := Prod.borelSpace
  let : MetricSpace (ProbabilityMeasure E) := TopologicalSpace.metrizableSpaceMetric _
  let model k := jointProjectedMarkedLaw (replaceNoise a (stepNoiseLaw (K k)))
  have step (k J B : ℕ) (old : Fin l → Phase) :
      ∃ (j : ℕ) (actual ideal : Fin l → Phase), J < j ∧ B < (N j : ℕ) ∧
        (∀ i p, p.Prime → p ≤ B → actual i p = old i p) ∧
        (∀ i h, meanSiteError (N j) (actual i) (ideal i) h ≤
          tolerance k + 2 * (h.natAbs : ℝ) / ((N j : ℕ) : ℝ)) ∧
        dist (ShiftSpec.markedEmpiricalLaw (phaseRow (fixedPhase a) ideal) (N j))
          (model k) < tolerance k := by
    obtain ⟨α, t, row, L, _, _, _, _, hlim, hrow⟩ :=
      simultaneousStage a N (K k) B (tolerance k) (fun i p => old i p)
        (fun _ _ => 1) hw hind (hK k) (tolerance_pos k) hN hη
    have hclose := (Metric.tendsto_nhds.mp hlim.2) (tolerance k) (tolerance_pos k)
    obtain ⟨j, hj, hBj, hrowj, hdist⟩ :=
      ((eventually_gt_atTop J).and ((hN.eventually_gt_atTop B).and (hrow.and hclose))).exists
    exact ⟨j, row j, fun i => idealPhase a (K k) (N j) (t j i) i, hj, hBj,
      fun i => (hrowj i).1, fun i => (hrowj i).2.2.2, hdist⟩
  choose index act idl hindex hcut hfreeze herror hdist using step
  let state : ℕ → ℕ × (Fin l → Phase) :=
    Nat.rec (0, fun _ => 1) (fun k prev =>
      let B := (N prev.1 : ℕ) + k
      (index k prev.1 B prev.2, act k prev.1 B prev.2))
  let B k := (N (state k).1 : ℕ) + k
  let φ k := (state (k + 1)).1
  let actual k := (state (k + 1)).2
  let ideal k := idl k (state k).1 (B k) (state k).2
  have hd k := hdist k (state k).1 (B k) (state k).2
  refine ⟨φ, actual, ideal, strictMono_nat_of_lt_succ ?_, strictMono_nat_of_lt_succ ?_,
    ?_, ?_, ?_⟩
  · intro k
    exact hindex (k + 1) (state (k + 1)).1 (B (k + 1)) (state (k + 1)).2
  · intro k
    exact (Nat.le_add_right _ _).trans_lt
      (hcut (k + 1) (state (k + 1)).1 (B (k + 1)) (state (k + 1)).2)
  · intro k i p hp hpk
    exact hfreeze (k + 1) (state (k + 1)).1 (B (k + 1)) (state (k + 1)).2 i p hp
      (by simpa [B, φ, Nat.add_assoc] using hpk)
  · intro k
    exact herror k (state k).1 (B k) (state k).2
  · intro hm
    apply hm.congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_comm _ _).trans_le (hd k).le)
      tolerance_tendsto

private theorem phaseAgreeBelow {f g : Phase} {n : ℕ}
    (h : ∀ p, p.Prime → p ≤ n → f p = g p) : f n = g n := by
  have hv (v : Phase) : ofPrimeValues (fun p => v p) = v :=
    ShiftLimits.Phase.ext_on_primes (fun p hp => ShiftLimits.Phase.ofPrimeValues_apply_prime _ p hp)
  rw [← hv f, ← hv g]
  change n.factorization.prod (fun p k => f p ^ k) =
    n.factorization.prod (fun p k => g p ^ k)
  apply Finset.prod_congr rfl
  intro p hp
  simp only [h p (Nat.prime_of_mem_primeFactors hp) (Nat.le_of_mem_primeFactors hp)]

private theorem freezePhases {l : ℕ} (N : ℕ → Positive) (actual : ℕ → Fin l → Phase)
    (hN : Monotone (fun k => (N k : ℕ)))
    (hf : ∀ k i p, p.Prime → p ≤ (N k : ℕ) + k + 1 →
      actual (k + 1) i p = actual k i p) :
    ∃ g : Fin l → Phase, ∀ k i n, n ≤ (N k : ℕ) + k + 1 → g i n = actual k i n := by
  let B k := (N k : ℕ) + k + 1
  have hB : Monotone B := fun _ _ hjk => Nat.add_le_add_right (Nat.add_le_add (hN hjk) hjk) 1
  have stay {k m p : ℕ} (hkm : k ≤ m) (hpk : p ≤ B k) (hp : p.Prime) (i : Fin l) :
      actual m i p = actual k i p := by
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (hf j i p hp (hpk.trans (hB hj))).trans ih
  refine ⟨fun i => ofPrimeValues (fun p => actual p i p), ?_⟩
  intro k i n hn
  apply phaseAgreeBelow
  intro p hp hpn
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
  have h₁ := stay (le_max_left p k) (show p ≤ B p by dsimp [B]; omega) hp i
  have h₂ := stay (le_max_right p k) (hpn.trans hn) hp i
  exact h₁.symm.trans h₂


private def prefixAvg (N : Positive) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ), f n) / ((N : ℕ) : ℝ)

private theorem prefixAvg_const (N : Positive) (r : ℝ) : prefixAvg N (fun _ => r) = r := by
  simp [prefixAvg, Nat.card_Icc, mul_div_cancel_left₀, show (N : ℕ) ≠ 0 from N.ne_zero]

open private integral_uniformPrefix_eq_sum
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

private theorem integral_marked_prefix {E : Type*} [MeasurableSpace E] (row : Path E)
    (N : Positive) (f : ProfiniteInt × ℝ × Path E → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂(ShiftSpec.markedEmpiricalLaw row N : Measure _)) =
      prefixAvg N (fun n => f (n, (n : ℝ) / ((N : ℕ) : ℝ),
        ShiftLimits.ProcessSpec.shiftedRow row n)) := by
  unfold ShiftSpec.markedEmpiricalLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    integral_uniformPrefix_eq_sum]
  unfold prefixAvg
  rw [← show Finset.Ico 1 ((N : ℕ) + 1) = Finset.Icc 1 (N : ℕ) by ext n; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

private theorem phaseRow_dist_le {b l : ℕ} (f : Fin b → Phase) (g q : Fin l → Phase)
    (x : ℤ) :
    dist (phaseRow f g x) (phaseRow f q x) ≤
      ∑ i, ‖((g i).circleExtend x : ℂ) - ((q i).circleExtend x : ℂ)‖ := by
  apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [phaseRow, Fin.append_left, dist_self]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · simp only [phaseRow, Fin.append_right]
    rw [show dist ((g j).circleExtend x) ((q j).circleExtend x) =
      dist ((g j).circleExtend x : ℂ) ((q j).circleExtend x : ℂ) from rfl, dist_eq_norm]
    exact Finset.single_le_sum
      (f := fun i : Fin l => ‖((g i).circleExtend x : ℂ) - ((q i).circleExtend x : ℂ)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

/-- The two rows are coupled by the same prefix draw. The summable truncations
in the path metric turn every one-site estimate into a bound on this coupling. -/
private theorem markedLimit_of_meanError {b l : ℕ} (f : Fin b → Phase)
    (g q : ℕ → Fin l → Phase) (N : ℕ → Positive) (μ : MarkedLaw (Torus (b + l)))
    (hlim : Tendsto (fun j => ShiftSpec.markedEmpiricalLaw (phaseRow f (q j)) (N j))
      atTop (𝓝 μ))
    (hcost : ∀ i h, Tendsto (fun j => meanSiteError (N j) (g j i) (q j i) h) atTop (𝓝 0)) :
    Tendsto (fun j => ShiftSpec.markedEmpiricalLaw (phaseRow f (g j)) (N j))
      atTop (𝓝 μ) := by
  let : MetricSpace ProfiniteInt := TopologicalSpace.metrizableSpaceMetric _
  let : MetricSpace (Path (Torus (b + l))) :=
    PiCountable.metricSpace (F := fun _ : ℤ => Torus (b + l))
  let X := fun j (n : ℕ) => ShiftLimits.ProcessSpec.shiftedRow (phaseRow f (g j)) n
  let Y := fun j (n : ℕ) => ShiftLimits.ProcessSpec.shiftedRow (phaseRow f (q j)) n
  let A := fun j (n : ℕ) (h : ℤ) =>
    min ((2 : ℝ)⁻¹ ^ Encodable.encode h) (dist (X j n h) (Y j n h))
  let W := fun j h => prefixAvg (N j) (fun n => A j n h)
  have hA j n : Summable (A j n) := PiCountable.dist_summable (X j n) (Y j n)
  have hW j h : 0 ≤ W j h := by
    exact div_nonneg (Finset.sum_nonneg fun n _ => le_min (by positivity) dist_nonneg)
      (by positivity)
  have hbound j h : W j h ≤ (2 : ℝ)⁻¹ ^ Encodable.encode h := by
    rw [← prefixAvg_const (N j) ((2 : ℝ)⁻¹ ^ Encodable.encode h)]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => min_le_left _ _) (by positivity)
  have hlimW h : Tendsto (fun j => W j h) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => hW j h) (g := fun j =>
      ∑ i, meanSiteError (N j) (g j i) (q j i) h) ?_
      (by simpa using tendsto_finsetSum Finset.univ (fun i _ => hcost i h))
    intro j
    simp only [W, prefixAvg, meanSiteError, ← Finset.sum_div]
    rw [Finset.sum_comm]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ =>
      (min_le_right _ _).trans (phaseRow_dist_le f (g j) (q j) ((n : ℤ) + h))) (by positivity)
  have hmean :
      Tendsto (fun j => prefixAvg (N j) (fun n => dist (X j n) (Y j n))) atTop (𝓝 0) := by
    have htsum := tendsto_tsum_of_dominated_convergence
      (by simpa [one_div] using (summable_geometric_two_encode (ι := ℤ)))
      hlimW (Eventually.of_forall fun j h => by simpa [Real.norm_of_nonneg (hW j h)] using hbound j h)
    have he j : prefixAvg (N j) (fun n => dist (X j n) (Y j n)) = ∑' h, W j h := by
      change (∑ n ∈ Finset.Icc 1 (N j : ℕ), ∑' h, A j n h) / ((N j : ℕ) : ℝ) =
        ∑' h, (∑ n ∈ Finset.Icc 1 (N j : ℕ), A j n h) / ((N j : ℕ) : ℝ)
      rw [tsum_div_const, Summable.tsum_finsetSum (fun n _ => hA j n)]
    simpa only [he, tsum_zero] using htsum
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro F hFb ⟨L, hL⟩
  have ht := tendsto_iff_forall_lipschitz_integral_tendsto.mp hlim F hFb ⟨L, hL⟩
  apply ht.congr_dist
  simp only [integral_marked_prefix _ _ _ hL.continuous.measurable]
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun j =>
    (L : ℝ) * prefixAvg (N j) (fun n => dist (X j n) (Y j n))) ?_
    (by simpa using hmean.const_mul (L : ℝ))
  intro j
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  unfold prefixAvg
  rw [← sub_div, norm_div, Real.norm_of_nonneg (show 0 ≤ ((N j : ℕ) : ℝ) by positivity),
    ← Finset.sum_sub_distrib,
    ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
    (by positivity)
  rw [Real.norm_eq_abs, ← Real.dist_eq]
  simpa [Prod.dist_eq, X, Y, dist_comm] using hL.dist_le_mul
    ((n : ProfiniteInt), (n : ℝ) / ((N j : ℕ) : ℝ), Y j n)
    ((n : ProfiniteInt), (n : ℝ) / ((N j : ℕ) : ℝ), X j n)

theorem realizeProjection : RealizeProjectionSpec.realizeProjectionStatement := by
  intro s b l a N hw hind hρ hN hη
  obtain ⟨ν, hν, hνlim⟩ := mem_closure_iff_seq_limit.mp hρ
  choose K hK hKn using hν
  have hmodel : Tendsto (fun j => jointProjectedMarkedLaw (replaceNoise a (stepNoiseLaw (K j))))
      atTop (𝓝 (jointProjectedMarkedLaw a)) := by
    simpa only [hKn] using projectedNoise_tendsto a hνlim
  obtain ⟨φ, actual, ideal, hφ, hcut, hfreeze, hcost, hlim⟩ :=
    diagonalStages a N K hK hw hind hN hη
  obtain ⟨g, hg⟩ := freezePhases (N ∘ φ) actual hcut.monotone hfreeze
  have hcut' := hN.comp hφ.tendsto_atTop
  refine ⟨g, φ, hφ, hcut', markedLimit_of_meanError (fixedPhase a) (fun _ => g)
    ideal (N ∘ φ) _ (hlim hmodel) ?_⟩
  intro i h
  have hvanish : Tendsto (fun j => tolerance j + 2 * (h.natAbs : ℝ) / ((N (φ j) : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa using tolerance_tendsto.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hcut') :
        Tendsto (fun j => 2 * (h.natAbs : ℝ) / ((N (φ j) : ℕ) : ℝ)) atTop (𝓝 0))
  refine squeeze_zero' (Eventually.of_forall fun j => ?_) ?_ hvanish
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  filter_upwards [eventually_ge_atTop h.natAbs] with j hj
  have he : meanSiteError (N (φ j)) (g i) (ideal j i) h =
      meanSiteError (N (φ j)) (actual j i) (ideal j i) h := by
    unfold meanSiteError
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := (Finset.mem_Icc.mp hn).2
    have hupper : ((n : ℤ) + h).toNat ≤ (N (φ j) : ℕ) + j + 1 := by omega
    change ‖(g i ((n : ℤ) + h).toNat : ℂ) - _‖ =
      ‖(actual j i ((n : ℤ) + h).toNat : ℂ) - _‖
    rw [hg j i _ hupper]
  exact he.trans_le (hcost j i h)

end
end ComplexShiftLimits
