import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.OneSiteTransform
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.SeparateSites
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.FiniteCounts
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Instances.Nat

open Filter MeasureTheory ProbabilityTheory Topology WithLp
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits.Counts.FiniteCounts

open FiniteCountsSpec OneSiteTransformSpec

noncomputable section

private abbrev Pair (r d : ℕ) := PrimeCountVector r × MarkVector d

private abbrev SiteSpace (r d : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin r) × MarkVector d)

private abbrev Ambient (ι : Type*) (r d : ℕ) := PiLp 2 (fun _ : ι => SiteSpace r d)

private def siteEmbed {r d : ℕ} (x : Pair r d) : SiteSpace r d :=
  toLp 2 (toLp 2 (fun a => (x.1 a : ℝ)), x.2)

private theorem siteEmbed_closed {r d : ℕ} :
    IsClosedEmbedding (siteEmbed : Pair r d → SiteSpace r d) := by
  have hc : IsClosedEmbedding (fun x : PrimeCountVector r =>
      (toLp 2 (fun a => (x a : ℝ)) : EuclideanSpace ℝ (Fin r))) :=
    (PiLp.homeomorph 2 (fun _ : Fin r => ℝ)).symm.isClosedEmbedding.comp
      (IsClosedEmbedding.piMap fun _ : Fin r => Nat.isClosedEmbedding_coe_real)
  exact (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin r)) (MarkVector d)).symm.isClosedEmbedding.comp
    (hc.prodMap IsClosedEmbedding.id)

private def embed {ι : Type*} [Fintype ι] {r d : ℕ} (x : ι → Pair r d) :
    Ambient ι r d :=
  toLp 2 (fun i => siteEmbed (x i))

private theorem embed_closed {ι : Type*} [Fintype ι] {r d : ℕ} :
    IsClosedEmbedding (embed : (ι → Pair r d) → Ambient ι r d) :=
  (PiLp.homeomorph 2 (fun _ : ι => SiteSpace r d)).symm.isClosedEmbedding.comp
    (IsClosedEmbedding.piMap fun _ : ι => siteEmbed_closed)

private theorem tendsto_of_closedEmbedding_map {A E : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [NormalSpace E]
    {f : A → E} (hf : IsClosedEmbedding f) {μ : ℕ → ProbabilityMeasure A}
    {ν : ProbabilityMeasure A}
    (h : Tendsto (fun j => (μ j).map f) atTop (𝓝 (ν.map f))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding A).tendsto_nhds_iff.mpr
  apply (FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure f hf).tendsto_nhds_iff.mpr
  exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).tendsto_nhds_iff.mp h

private def test {r d : ℕ} (θ : Fin r → ℝ) (t : MarkVector d) (x : Pair r d) : ℂ :=
  MarkPhaseSpec.fourierValue θ t x

private def countTest {r : ℕ} (θ : Fin r → ℝ) (x : PrimeCountVector r) : ℂ :=
  Circle.exp (∑ a, θ a * (x a : ℝ))

private theorem test_continuous {r d : ℕ} (θ : Fin r → ℝ) (t : MarkVector d) :
    Continuous (test θ t) := by
  change Continuous (fun x : Pair r d =>
    Complex.exp ((↑((∑ a, θ a * (x.1 a : ℝ)) + ⟪t, x.2⟫) : ℂ) * Complex.I))
  fun_prop (disch := exact continuous_of_discreteTopology)

private theorem charFun_embed {ι : Type*} [Fintype ι] {r d : ℕ}
    (ν : ProbabilityMeasure (ι → Pair r d)) (u : Ambient ι r d) :
    charFun (ν.map embed : Measure (Ambient ι r d)) u =
      ∫ x, ∏ i, test (ofLp (u i)).1 (ofLp (u i)).2 (x i) ∂(ν : Measure (ι → Pair r d)) := by
  rw [charFun_apply, ProbabilityMeasure.toMeasure_map,
    integral_map embed_closed.continuous.measurable.aemeasurable (by fun_prop)]
  congr 1
  funext x
  simp only [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [embed, siteEmbed, WithLp.prod_inner_apply, WithLp.ofLp_toLp, test,
    MarkPhaseSpec.fourierValue, Circle.coe_exp]
  rw [real_inner_comm (x i).2]
  congr 3

private theorem mean_eq_integral (N : ℕ+) (f : ℕ → ℂ) :
    Phase.mean N f = ∫ n, f n ∂(ProcessSpec.uniformPrefix N : Measure ℕ) := by
  classical
  let s := Finset.Icc 1 (N : ℕ)
  have hcount : Measure.count (s : Set ℕ) = (N : ℕ) := by
    rw [Measure.count_apply_finset]
    simp [s]
  have hi : IntegrableOn f (s : Set ℕ) Measure.count := by
    rw [← (s : Set ℕ).biUnion_of_singleton, integrableOn_finite_biUnion s.finite_toSet]
    intro n _
    exact integrableOn_singleton (by finiteness) (by simp)
  change _ = ∫ n, f n ∂uniformOn (Set.Icc 1 (N : ℕ))
  have hs : (s : Set ℕ) = Set.Icc 1 (N : ℕ) := Finset.coe_Icc _ _
  rw [← hs]
  rw [uniformOn, ProbabilityTheory.cond, integral_smul_measure, hcount, setIntegral_finset s hi]
  simp [Phase.mean, s, div_eq_inv_mul, Complex.real_smul]

private theorem base_mean {r d : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (b : ℕ → MarkVector d)
    (outside : ℤ → Pair r d) (θ : Fin r → ℝ) (t : MarkVector d) :
    Phase.mean N (fun n => test θ t (MarksSpec.shiftedCountMarks N B b outside n 0)) =
      ∫ n, phase (countAngle B θ n + ⟪t, centeredMarkSum N b n⟫)
        ∂(ProcessSpec.uniformPrefix N : Measure ℕ) := by
  unfold Phase.mean
  rw [← mean_eq_integral]
  unfold Phase.mean
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have h : 1 ≤ (n : ℤ) ∧ (n : ℤ) ≤ ((N : ℕ) : ℤ) := by exact_mod_cast And.intro hl hu
  simp [MarksSpec.shiftedCountMarks, ProcessSpec.shiftedRow, MarksSpec.extendObservation,
    h, test, MarkPhaseSpec.fourierValue, Circle.coe_exp, phase, countAngle,
    Complex.ofReal_add, add_mul, Complex.exp_add, centeredMarkSum]

private theorem countTest_tendsto {N : ℕ → ℕ+} {r : ℕ} (C : CountData N r)
    (ρ : ProbabilityMeasure (PrimeCountVector r))
    (hρ : ProcessSpec.WeakConverges atTop (fun j => CountTightnessSpec.countLaw (N j) (C.bins j)) ρ)
    (θ : Fin r → ℝ) :
    Tendsto (fun j => ∫ n, phase (countAngle (C.bins j) θ n)
      ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ)) atTop
      (𝓝 (∫ x, countTest θ x ∂(ρ : Measure (PrimeCountVector r)))) := by
  let f : BoundedContinuousFunction (PrimeCountVector r) ℂ :=
    BoundedContinuousFunction.mkOfBound ⟨countTest θ, continuous_of_discreteTopology⟩ 2 (by
      intro x y
      rw [dist_eq_norm]
      have hn (z : PrimeCountVector r) : ‖countTest θ z‖ = 1 := Circle.norm_coe _
      exact (norm_sub_le _ _).trans (by
        change ‖countTest θ x‖ + ‖countTest θ y‖ ≤ 2
        rw [hn, hn]
        norm_num))
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hρ f
  have heq (j : ℕ) :
      (∫ x, f x ∂(CountTightnessSpec.countLaw (N j) (C.bins j) : Measure _)) =
        ∫ n, phase (countAngle (C.bins j) θ n) ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ) := by
    simp only [CountTightnessSpec.countLaw, ProbabilityMeasure.toMeasure_map]
    rw [integral_map (measurable_of_countable _).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  simp only [heq] at h
  exact h

private theorem integral_siteTest {N : ℕ → ℕ+} {r d : ℕ} (M : MarkData N d)
    (ρ : ProbabilityMeasure (PrimeCountVector r)) (θ : Fin r → ℝ) (t : MarkVector d) :
    (∫ x, test θ t x ∂((ρ : Measure (PrimeCountVector r)).prod
        (markGaussian M.covariance : Measure (MarkVector d)))) =
      gaussianFactor t M.covariance *
        (∫ x, countTest θ x ∂(ρ : Measure (PrimeCountVector r))) := by
  rw [mul_comm, gaussianFactor, ← MarkData.charFun_markGaussian M t, charFun_apply, ← integral_prod_mul]
  congr 1
  funext x
  simp [test, MarkPhaseSpec.fourierValue, countTest, Circle.coe_exp, real_inner_comm]

private theorem base_mean_tendsto {N : ℕ → ℕ+} {r d : ℕ} (C : CountData N r)
    (M : MarkData N d) (outside : ℕ → ℤ → Pair r d)
    (ρ : ProbabilityMeasure (PrimeCountVector r))
    (hρ : ProcessSpec.WeakConverges atTop (fun j => CountTightnessSpec.countLaw (N j) (C.bins j)) ρ)
    (θ : Fin r → ℝ) (t : MarkVector d) :
    Tendsto (fun j => Phase.mean (N j) (fun n =>
      test θ t (MarksSpec.shiftedCountMarks (N j) (C.bins j) (M.marks j) (outside j) n 0)))
      atTop (𝓝 (∫ x, test θ t x ∂((ρ : Measure (PrimeCountVector r)).prod
        (markGaussian M.covariance : Measure (MarkVector d))))) := by
  simp_rw [base_mean, integral_siteTest]
  have h := (oneSite_characteristic C M θ t).add
    ((countTest_tendsto C ρ hρ θ).const_mul (gaussianFactor t M.covariance))
  simpa only [sub_add_cancel, zero_add] using h

theorem finiteCounts_convergence : convergenceStatement := by
  intro N r d C M outside ρ hρ H
  classical
  apply tendsto_of_closedEmbedding_map embed_closed
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  let θ : H → Fin r → ℝ := fun i => (ofLp (u i)).1
  let t : H → MarkVector d := fun i => (ofLp (u i)).2
  simp only [charFun_embed]
  change Tendsto (fun j => ∫ x, ∏ i, test (θ i) (t i) (x i) ∂(finiteLaw
      (N j) (C.bins j) (M.marks j) (outside j) H : Measure (H → Pair r d))) atTop
    (𝓝 (∫ x, ∏ i, test (θ i) (t i) (x i) ∂(limitLaw H ρ M.covariance : Measure (H → Pair r d))))
  have hprod := tendsto_finsetProd Finset.univ fun (i : H) _ =>
    base_mean_tendsto C M outside ρ hρ (θ i) (t i)
  let e := (Fintype.equivFin H).symm
  have hsep := SeparateSites.separate_sites C M (fun i => (e i : ℤ))
    (θ ∘ e) (t ∘ e) outside (Subtype.val_injective.comp e.injective)
  let atSite (j n : ℕ) (i : H) := test (θ i) (t i)
    (MarksSpec.shiftedCountMarks (N j) (C.bins j) (M.marks j) (outside j) n i)
  let atZero (j : ℕ) (i : H) := Phase.mean (N j) (fun n => test (θ i) (t i)
    (MarksSpec.shiftedCountMarks (N j) (C.bins j) (M.marks j) (outside j) n 0))
  change Tendsto (fun j =>
    Phase.mean (N j) (fun n => ∏ i, atSite j n (e i)) -
    ∏ i, atZero j (e i)) atTop (𝓝 0) at hsep
  simp_rw [e.prod_comp] at hsep
  change Tendsto (fun j => ∏ i, atZero j i) atTop _ at hprod
  have hjoint := hsep.add hprod
  simp only [sub_add_cancel, zero_add, atSite] at hjoint
  have htest : Continuous (fun x : H → Pair r d => ∏ i, test (θ i) (t i) (x i)) :=
    continuous_finsetProd _ fun i _ =>
      (test_continuous (θ i) (t i)).comp (continuous_apply i)
  have hfinite (j : ℕ) :
      (∫ x, ∏ i, test (θ i) (t i) (x i) ∂(finiteLaw
          (N j) (C.bins j) (M.marks j) (outside j) H : Measure (H → Pair r d))) =
        Phase.mean (N j) (fun n => ∏ i, atSite j n i) := by
    rw [finiteLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable
        htest.measurable.aestronglyMeasurable, mean_eq_integral]
    rfl
  simpa only [hfinite, atSite, limitLaw, ProbabilityMeasure.coe_mk,
    integral_fintype_prod_eq_prod] using hjoint

end

end ShiftLimits.Counts.FiniteCounts
