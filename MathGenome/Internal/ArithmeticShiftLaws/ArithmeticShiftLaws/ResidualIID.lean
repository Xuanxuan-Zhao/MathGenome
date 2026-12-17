import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidualIID
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Disjoint
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ShiftLimits.ProcessSpec ShiftLimits.MomentsSpec
open scoped Topology

namespace ArithmeticShiftLaws

open CoreSpec (prefixAverage signedExtension)
open ResidualIIDSpec
open ShiftLimits (Phase)

noncomputable section

private theorem delta_nonneg (N : ℕ) (f : Phase) : 0 ≤ Phase.delta N f 1 :=
  Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)

private theorem bounded_mul {N : ℕ → ℕ} {f g : ℕ → Phase}
    (hf : Phase.BoundedPrimeDistance N f) (hg : Phase.BoundedPrimeDistance N g) :
    Phase.BoundedPrimeDistance N (fun j => f j * g j) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨(√A + √B) ^ 2, fun j => ?_⟩
  have h := Phase.sqrt_delta_mul (N j) (f j) (g j) 1 1
  rw [mul_one] at h
  have hle := h.trans (add_le_add (Real.sqrt_le_sqrt (hA j)) (Real.sqrt_le_sqrt (hB j)))
  calc
    _ = (√(Phase.delta (N j) (f j * g j) 1)) ^ 2 :=
      (Real.sq_sqrt (delta_nonneg _ _)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

private theorem bounded_zpow {N : ℕ → ℕ} {f : ℕ → Phase}
    (hf : Phase.BoundedPrimeDistance N f) (a : ℤ) :
    Phase.BoundedPrimeDistance N (fun j => f j ^ a) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨(a.natAbs : ℝ) ^ 2 * C, fun j => ?_⟩
  calc
    _ ≤ (a.natAbs : ℝ) ^ 2 * Phase.delta (N j) (f j) 1 := by
      unfold Phase.delta
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      simp only [Phase.zpow_eval, Phase.one_eval, Circle.coe_one]
      rw [norm_sub_rev (↑(f j p ^ a) : ℂ) 1, norm_sub_rev (↑(f j p) : ℂ) 1,
        ← mul_div_assoc, ← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (Phase.norm_one_sub_zpow (f j p) a) 2)
        (Nat.cast_nonneg p)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC j) (sq_nonneg _)

theorem signedResidualProduct : signedResidualProductStatement := by
  intro ι N g S a
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.prod_empty]
    exact ⟨fun p _ => by simp,
      ⟨0, fun j => by simp [Phase.delta]⟩⟩
  | insert i S hi ih =>
    intro hp hd
    obtain ⟨hSp, hSd⟩ := ih (fun b hb => hp b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb))
    simp only [Finset.prod_insert hi]
    refine ⟨fun p hprime => ?_, bounded_mul (bounded_zpow (hd i (Finset.mem_insert_self ..)) _) hSd⟩
    simpa only [Phase.mul_eval, Phase.zpow_eval, one_zpow, mul_one] using
      ((hp i (Finset.mem_insert_self ..) p hprime).zpow (a i)).mul (hSp p hprime)

private theorem signedProduct_eval {ι : Type*} (S : Finset ι) (a : ι → ℤ)
    (f : ι → Phase) (n : ℕ) :
    ((↑((∏ i ∈ S, f i ^ a i) n)) : ℂ) = circleMonomial S a (fun i => f i n) := by
  classical
  unfold circleMonomial
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Phase.mul_eval, Circle.coe_mul,
      Phase.zpow_eval, Circle.coe_zpow, ih]

theorem residualCylinderFactorization : residualCylinderFactorizationStatement := by
  intro L ι N g k h S a hinj hN hp hd
  let f j b : Phase := ∏ i ∈ S b, g j i ^ a b i
  have hf b := signedResidualProduct N g (S b) (a b) (fun i _ => hp i) (fun i _ => hd i)
  have hL := L k h N f hinj hN (fun b => (hf b).1) (fun b => (hf b).2)
  simpa only [APhaseEstimatesSpec.weightedPhaseCorrelation, one_mul, f, Phase.circleExtend,
    signedProduct_eval] using hL

open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private theorem prefix_integral {E : Type*} [MeasurableSpace E]
    (r : Path E) (N : ℕ+) (F : Path E → ℂ) (hF : Measurable F) :
    (∫ x, F x ∂(empiricalLaw r N : Measure (Path E))) =
      prefixAverage N (fun n => F (shiftedRow r n)) := by
  rw [empiricalLaw, ProbabilityMeasure.toMeasure_map, integral_map,
    integral_uniformPrefix]
  · simp [prefixAverage, Complex.real_smul, div_eq_inv_mul]
  · exact (measurable_of_countable _).aemeasurable
  · exact hF.aestronglyMeasurable

private theorem tendsto_integral_empirical {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace (Path E)]
    (r : ℕ → Path E) (N : ℕ → ℕ+) (μ : ProcessLaw E)
    (hμ : Tendsto (fun j => empiricalLaw (r j) (N j)) atTop (𝓝 μ))
    (F : Path E → ℂ) (hF : Continuous F) :
    Tendsto (fun j => prefixAverage (N j) (fun n => F (shiftedRow (r j) n)))
      atTop (𝓝 (∫ x, F x ∂(μ : Measure (Path E)))) := by
  let test : BoundedContinuousFunction (Path E) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ test
  change Tendsto (fun j => ∫ x, F x ∂(empiricalLaw (r j) (N j) : Measure (Path E)))
    atTop (𝓝 (∫ x, F x ∂(μ : Measure (Path E)))) at ht
  simpa only [prefix_integral _ _ F hF.measurable] using ht

private theorem groupedMoments {ι : Type*} [Countable ι]
    (L : APhaseEstimatesSpec.PhaseResidualFactorization)
    (N : ℕ → ℕ+) (g : ℕ → ι → Phase) (μ : ProcessLaw (ι → Circle))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hp : ∀ i, Phase.PrimeConvergence (fun j => g j i))
    (hd : ∀ i, Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => g j i))
    (hμ : Tendsto (fun j => empiricalLaw (fun z i => (g j i).circleExtend z) (N j))
      atTop (𝓝 μ))
    (H : Finset ℤ) (S : ℤ → Finset ι) (a : ℤ → ι → ℤ) :
    (∫ x, ∏ h ∈ H, circleMonomial (S h) (a h) (x h) ∂(μ : Measure (Path (ι → Circle)))) =
      ∏ h ∈ H, ∫ v, circleMonomial (S h) (a h) v
        ∂(marginal 0 μ : Measure (ι → Circle)) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let r (j : ℕ) (z : ℤ) (i : ι) := (g j i).circleExtend z
  let c (h : ℤ) := ComplexShiftLimits.FourierTestsSpec.cylinderMonomial (S h) (a h)
  let e := (Fintype.equivFin H).symm
  let h : Fin (Fintype.card H) → ℤ := fun b => (e b).val
  have hi : Function.Injective h := Subtype.val_injective.comp e.injective
  have reindex (F : ℤ → ℂ) : ∏ b, F (h b) = ∏ b ∈ H, F b :=
    (e.prod_comp (fun b => F b.val)).trans (Finset.prod_coe_sort H F)
  have hc := residualCylinderFactorization L (fun j => (N j : ℕ)) g (Fintype.card H)
    h (S ∘ h) (a ∘ h) hi ⟨fun j => (N j).pos, hN⟩ hp hd
  have hleft (j n : ℕ) :
      (∏ b, c (h b) (shiftedRow (r j) n (h b))) =
        ∏ b ∈ H, c b (shiftedRow (r j) n b) :=
    reindex (fun b => c b (shiftedRow (r j) n b))
  have hright (j : ℕ) :
      (∏ b, prefixAverage (N j) (fun n => c (h b) (fun i => g j i n))) =
        ∏ b ∈ H, prefixAverage (N j) (fun n => c b (fun i => g j i n)) :=
    reindex (fun b => prefixAverage (N j) (fun n => c b (fun i => g j i n)))
  change Tendsto (fun j =>
    prefixAverage (N j) (fun n => ∏ b, c (h b) (shiftedRow (r j) n (h b))) -
      ∏ b, prefixAverage (N j) (fun n => c (h b) (fun i => g j i n))) atTop (𝓝 0) at hc
  simp only [hleft, hright] at hc
  have hx := tendsto_integral_empirical r N μ hμ
    (fun x => ∏ h ∈ H, c h (x h))
    (continuous_finsetProd H fun h _ => (c h).continuous.comp (continuous_apply h))
  have hy (h : ℤ) := tendsto_integral_empirical r N μ hμ
    (fun x => c h (x 0)) ((c h).continuous.comp (continuous_apply 0))
  have hy' (h : ℤ) :
      Tendsto (fun j => prefixAverage (N j) (fun n => c h (fun i => g j i n)))
        atTop (𝓝 (∫ v, c h v ∂(marginal 0 μ : Measure (ι → Circle)))) := by
    rw [marginal, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_pi_apply 0).aemeasurable (c h).continuous.aestronglyMeasurable]
    · simpa only [shiftedRow, r, add_zero, Phase.circleExtend, Int.toNat_natCast] using hy h

  have hz := hx.sub (tendsto_finsetProd H fun h _ => hy' h)
  have he := tendsto_nhds_unique hz hc
  exact sub_eq_zero.mp he

private theorem iid_groupedMoments {ι : Type*} [Countable ι] (ν : ProbabilityMeasure (ι → Circle))
    (H : Finset ℤ) (S : ℤ → Finset ι) (a : ℤ → ι → ℤ) :
    (∫ x, ∏ h ∈ H, circleMonomial (S h) (a h) (x h)
      ∂(iid ν : Measure (Path (ι → Circle)))) =
      ∏ h ∈ H, ∫ v, circleMonomial (S h) (a h) v ∂(ν : Measure (ι → Circle)) := by
  let c (h : ℤ) := ComplexShiftLimits.FourierTestsSpec.cylinderMonomial (S h) (a h)
  have hc : Continuous (fun x : H → (ι → Circle) => ∏ h : H, c h (x h)) :=
    continuous_finsetProd _ fun h _ => (c h).continuous.comp (continuous_apply h)
  simp_rw [← Finset.prod_coe_sort H]
  change (∫ x, (∏ h : H, c h ((H.restrict x) h))
    ∂Measure.infinitePi (fun _ : ℤ => (ν : Measure (ι → Circle)))) =
      ∏ h : H, ∫ v, c h v ∂(ν : Measure (ι → Circle))
  rw [integral_restrict_infinitePi (fun _ : ℤ => (ν : Measure (ι → Circle)))
    hc.aestronglyMeasurable]
  exact integral_fintype_prod_eq_prod (fun h : H => c h)

private def flatten {ι : Type*} : Path (ι → Circle) ≃ᵐ ((ℤ × ι) → Circle) where
  toEquiv := Equiv.curry ℤ ι Circle |>.symm
  measurable_toFun := Measurable.of_eval fun p => (measurable_pi_apply p.2).comp
    (measurable_pi_apply p.1)
  measurable_invFun := Measurable.of_eval fun h => Measurable.of_eval fun i =>
    measurable_pi_apply (h, i)

private theorem groupCharacter {ι : Type*} [DecidableEq ι] (D : Finset (ℤ × ι)) (a : ℤ × ι → ℤ)
    (x : Path (ι → Circle)) :
    circleMonomial D a (flatten x) =
      ∏ h ∈ D.image Prod.fst,
        circleMonomial ((D.filter (fun p => p.1 = h)).image Prod.snd) (fun i => a (h, i)) (x h) := by
  classical
  unfold circleMonomial
  rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst)
    (t := D.image Prod.fst) (fun p hp => Finset.mem_image_of_mem _ hp)]
  apply Finset.prod_congr rfl
  intro h _
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hp
    cases p
    subst h
    rfl
  · intro p hp q hq he
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he

theorem residualShiftLimitIID : residualShiftLimitIIDStatement := by
  intro L ι _ N g d μ hp hd hlim
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  classical
  change ShiftLawSpec.IsOrdinaryShiftLimit d (fun j n i => g j i n) N μ at hlim
  obtain ⟨φ, hφ, hN, hw⟩ :=
    (Extract.defaultIndependent d (fun _ => 1) (fun j n i => g j i n) N μ).mp hlim
  let r (j : ℕ) (z : ℤ) (i : ι) := (g (φ j) i).circleExtend z
  have he (j : ℕ) : signedExtension (fun _ => 1) (fun n i => g (φ j) i n) = r j := by
    funext z i
    by_cases hz : 0 < z
    · simp [signedExtension, r, Phase.circleExtend, hz]
    · simp [signedExtension, r, Phase.circleExtend, hz, Int.toNat_eq_zero.mpr (le_of_not_gt hz)]
  have hw' : Tendsto (fun j => empiricalLaw (r j) (N (φ j))) atTop (𝓝 μ) := by
    refine hw.congr (fun j => ?_)
    change empiricalLaw (signedExtension (fun _ => 1) (fun n i => g (φ j) i n))
      (N (φ j)) = empiricalLaw (r j) (N (φ j))
    rw [he]
  have hm := groupedMoments L (N ∘ φ) (g ∘ φ) μ hN
    (fun i p hp' => (hp i p hp').comp hφ.tendsto_atTop)
    (fun i => let ⟨C, hC⟩ := hd i; ⟨C, fun j => hC (φ j)⟩) hw'
  apply ProbabilityMeasure.toMeasure_injective
  apply (flatten (ι := ι)).measurableEmbedding.map_injective
  change ((μ.map flatten : ProbabilityMeasure _) : Measure _) =
    ((iid (marginal 0 μ)).map flatten : ProbabilityMeasure _).toMeasure
  apply congrArg ProbabilityMeasure.toMeasure
  apply (Fourier.torusLawEqIffMoments _ _).mpr
  intro D a
  unfold ShiftLimits.TorusTestsSpec.moment
  have ht : Continuous (circleMonomial D a) :=
    (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial D a).continuous
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map flatten.measurable.aemeasurable ht.aestronglyMeasurable,
    integral_map flatten.measurable.aemeasurable ht.aestronglyMeasurable]
  simp only [groupCharacter]
  let S (h : ℤ) := (D.filter (fun p => p.1 = h)).image Prod.snd
  let b (h : ℤ) (i : ι) := a (h, i)
  exact (hm (D.image Prod.fst) S b).trans
    (iid_groupedMoments (marginal 0 μ) (D.image Prod.fst) S b).symm

theorem residualZeroEntropyIndependence : residualZeroEntropyIndependenceStatement := by
  intro L ι A _ _ N g d μ ρ joint hp hd hlim hjoin hzero
  have hIID := residualShiftLimitIID L N g d μ hp hd hlim
  rw [hIID] at hjoin ⊢
  exact ComplexShiftLimits.iidZeroEntropyJoining joint (marginal 0 μ) ρ hjoin hzero

end
end ArithmeticShiftLaws
