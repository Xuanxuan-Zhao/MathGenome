import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Prediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PiecePrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PToE
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

universe u

open PredictionSpec
open private punit_zeroEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
open private singleIntervalPartition from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrbitWords

private theorem piecewisePrediction_to_p {b : ArithmeticSequence}
    (hpiece : PiecewisePrediction.{u} b) : P b := by
  intro k F hF Φ
  let L : AffineForm := ⟨1, 0, Nat.one_pos⟩
  have hL (j : Fin k) : L.ratio ≠ (F.forms j).ratio := by
    have ha : ((F.forms j).a : ℚ) ≠ 0 := by exact_mod_cast (F.forms j).a_pos.ne'
    have hc : ((F.forms j).c : ℚ) ≠ 0 := by exact_mod_cast hF j
    simpa [L, AffineForm.ratio] using (div_ne_zero hc ha).symm
  let Ψ : C((Fin k → ↥K) × PUnit.{u + 1}, ℂ) :=
    ⟨fun x => Φ x.1, Φ.continuous.comp continuous_fst⟩
  let a : ArithmeticSequence := fun _ => 1
  have ha : BoundedPeriodic a :=
    ⟨⟨1, zero_le_one, by simp [a]⟩, 1, Nat.one_pos, by simp [a]⟩
  have hP : SublinearPartitionCount singleIntervalPartition := by
    refine (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr ?_
    intro N
    cases N <;> simp [singleIntervalPartition]
  have h := hpiece k F L hL PUnit.{u + 1} id continuous_id punit_zeroEntropy
    Ψ a ha singleIntervalPartition hP
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  cases N with
  | zero => omega
  | succ N =>
    have hterm (n : ℕ) (hn : n ∈ LocalUniformity.initialSegment (N + 1)) :
        zeroExtend b (L.eval (n : ℤ)) = b n := by
      have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
      have heval : L.eval (n : ℤ) = (n : ℤ) := by simp [L, AffineForm.eval]
      rw [heval, zeroExtend_positive b _ (by exact_mod_cast hnpos), Int.toNat_natCast]
    simp only [piecewiseAverage, singleIntervalPartition, Finset.sum_singleton, ciSup_unique,
      Complex.norm_div, Complex.norm_natCast, a, one_mul]
    congr 2
    exact Finset.sum_congr rfl fun n hn => by
      rw [hterm n hn]
      rfl

theorem continuousPrediction : continuousPredictionStatement.{u} := by
  intro b hb hm
  have hEPiece := e_to_piecewisePrediction.{u} b hb hm
  have hPieceP := piecewisePrediction_to_p.{u} (b := b)
  have hPE := PToE.pToE b hb hm
  exact ⟨⟨fun h => hPieceP (hEPiece h), hPE⟩, ⟨fun h => hEPiece (hPE h), hPieceP⟩⟩

theorem zeroPrediction : zeroPredictionStatement.{u} := by
  intro b hb
  have hz := zeroExtend_of_zeroOnPositive b hb
  refine ⟨?_, ?_, ?_⟩
  · intro k hk F
    have hprod (n : ℤ) : affineProduct F.forms F.factors n = 0 := by
      let i : Fin k := ⟨0, F.arity_pos⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [F.first_factor, hz]
    simp [prefixAverage, hprod]
  · intro k F _ Φ
    have hsum (N : ℕ) :
        (∑ n ∈ LocalUniformity.initialSegment N, b n * Φ (F.point (n : ℤ))) = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [hb n (Finset.mem_Icc.mp hn).1, zero_mul]
    simp [hsum]
  · intro k F L _ Y _ _ _ T _ _ Φ a _ partitions _
    simp [piecewiseAverage, hz]

private theorem loss_identity {k : ℕ} (b : ArithmeticSequence) (F : ExternalObservations k)
    (G : C(Fin k → ↥K, ℂ)) (N : ℕ) :
    squaredLossDifference b F G N - predictorEnergy F G N =
      -2 * (correlation b F (star G) N).re := by
  unfold squaredLossDifference predictorEnergy correlation
  rw [← sub_div, ← Finset.sum_sub_distrib, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
    Complex.re_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [ContinuousMap.star_apply]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.star_def]
  ring

theorem squaredLossExpansion : squaredLossExpansionStatement := by
  intro b k F h G
  have ht := (Complex.continuous_re.tendsto 0).comp (h (star G))
  simpa only [Function.comp_apply, Complex.zero_re, mul_zero, loss_identity] using
    ht.const_mul (-2 : ℝ)

private theorem realMean_le {N : ℕ} {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n ∈ LocalUniformity.initialSegment N, f n ≤ C) :
    (∑ n ∈ LocalUniformity.initialSegment N, f n) / (N : ℝ) ≤ C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hC
  rw [div_le_iff₀ (by exact_mod_cast hN)]
  calc
    _ ≤ ∑ _ ∈ LocalUniformity.initialSegment N, C := Finset.sum_le_sum hf
    _ = C * (N : ℝ) := by simp [LocalUniformity.initialSegment, mul_comm]

private theorem energy_nonneg {k : ℕ} (F : ExternalObservations k)
    (G : C(Fin k → ↥K, ℂ)) (N : ℕ) : 0 ≤ predictorEnergy F G N := by
  unfold predictorEnergy
  positivity

private theorem energy_le {k : ℕ} [CompactSpace ↥K] (F : ExternalObservations k)
    (G : C(Fin k → ↥K, ℂ)) (N : ℕ) : predictorEnergy F G N ≤ ‖G‖ ^ 2 := by
  apply realMean_le (sq_nonneg _)
  intro n _
  gcongr
  exact G.norm_coe_le_norm _

private theorem loss_le {k : ℕ} [CompactSpace ↥K] {b : ArithmeticSequence} (hb : OneBounded b)
    (F : ExternalObservations k) (G : C(Fin k → ↥K, ℂ)) (N : ℕ) :
    squaredLossDifference b F G N ≤ (1 + ‖G‖) ^ 2 := by
  apply realMean_le (sq_nonneg _)
  intro n hn
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  gcongr
  exact (norm_sub_le _ _).trans
    (add_le_add (hb n (Finset.mem_Icc.mp hn).1) (G.norm_coe_le_norm _))

private theorem loss_ge {k : ℕ} {b : ArithmeticSequence} (hb : OneBounded b)
    (F : ExternalObservations k) (G : C(Fin k → ↥K, ℂ)) (N : ℕ) :
    -1 ≤ squaredLossDifference b F G N := by
  rw [← neg_le_neg_iff]
  unfold squaredLossDifference
  rw [← neg_div, ← Finset.sum_neg_distrib, neg_neg]
  apply realMean_le zero_le_one
  intro n hn
  rw [neg_sub]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (hb n (Finset.mem_Icc.mp hn).1) 2).trans (by norm_num)

private theorem correlation_smul {k : ℕ} (b : ArithmeticSequence) (F : ExternalObservations k)
    (Φ : C(Fin k → ↥K, ℂ)) (c : ℂ) (N : ℕ) :
    correlation b F (c • Φ) N = c * correlation b F Φ N := by
  rw [correlation, correlation, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

private theorem eventually_re_correlation_lt {k : ℕ} [CompactSpace ↥K]
    {b : ArithmeticSequence} (hb : OneBounded b) (F : ExternalObservations k)
    (h : ∀ G : C(Fin k → ↥K, ℂ), 0 ≤ liminf (squaredLossDifference b F G) atTop)
    (Φ : C(Fin k → ↥K, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (correlation b F Φ N).re < ε := by
  let t : ℝ := ε / (‖Φ‖ ^ 2 + 1)
  have ht : 0 < t := div_pos hε (by positivity)
  let G : C(Fin k → ↥K, ℂ) := (t : ℂ) • star Φ
  have hstar : star G = (t : ℂ) • Φ := by simp [G, star_smul]
  have hnorm : ‖G‖ = t * ‖Φ‖ := by
    simp [G, norm_smul, abs_of_pos ht]
  have hsmall : t * ‖Φ‖ ^ 2 ≤ ε := by
    calc
      t * ‖Φ‖ ^ 2 ≤ t * (‖Φ‖ ^ 2 + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) (squaredLossDifference b F G) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (loss_ge hb F G))
  have hl := eventually_lt_of_lt_liminf
    (show -(t * ε) < liminf (squaredLossDifference b F G) atTop from
      (neg_lt_zero.mpr (mul_pos ht hε)).trans_le (h G)) hbdd
  filter_upwards [hl] with N hN
  have hid := loss_identity b F G N
  rw [hstar, correlation_smul, Complex.mul_re] at hid
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hid
  have he := energy_le F G N
  rw [hnorm, mul_pow] at he
  have hsmall' := mul_le_mul_of_nonneg_left hsmall ht.le
  have hmul : t * (correlation b F Φ N).re < t * ε := by nlinarith
  exact lt_of_mul_lt_mul_left hmul ht.le

theorem squaredLossCriterion : squaredLossCriterionStatement := by
  intro b hb k F
  let : CompactSpace ↥K := by
    have hK : K = Metric.closedBall (0 : ℂ) 1 := by
      ext z
      simp [K, dist_eq_norm]
    exact isCompact_iff_compactSpace.mp (hK ▸ isCompact_closedBall (0 : ℂ) 1)
  constructor
  · intro h G
    have ht := squaredLossExpansion b k F h G
    by_contra! hneg
    let ε := liminf (squaredLossDifference b F G) atTop / 2
    have he : ε < 0 := by dsimp [ε]; linarith
    have hnear := ht.eventually (lt_mem_nhds he)
    have hge : ε ≤ liminf (squaredLossDifference b F G) atTop := by
      refine le_liminf_of_le
        (isCoboundedUnder_ge_of_le atTop (loss_le hb F G)) ?_
      filter_upwards [hnear] with N hN
      linarith [energy_nonneg F G N]
    dsimp [ε] at hge
    linarith
  · intro h Φ
    have upper (Ψ : C(Fin k → ↥K, ℂ)) {ε : ℝ} (hε : 0 < ε) :=
      eventually_re_correlation_lt hb F h Ψ hε
    have hre : Tendsto (fun N => (correlation b F Φ N).re) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [upper Φ hε, upper ((-1 : ℂ) • Φ) hε] with N hpos hneg
      rw [correlation_smul] at hneg
      simp only [neg_mul, one_mul, Complex.neg_re] at hneg
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith, hpos⟩
    have him : Tendsto (fun N => (correlation b F Φ N).im) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [upper (-Complex.I • Φ) hε, upper (Complex.I • Φ) hε] with N hpos hneg
      rw [correlation_smul] at hpos hneg
      simp [Complex.mul_re] at hpos hneg
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith, hpos⟩
    have hp := hre.prodMk_nhds him
    simpa [Function.comp_def, Complex.equivRealProdCLM_symm_apply] using
      (Complex.equivRealProdCLM.symm.continuous.tendsto ((0 : ℝ), (0 : ℝ))).comp hp

end

end OrdinaryV89
