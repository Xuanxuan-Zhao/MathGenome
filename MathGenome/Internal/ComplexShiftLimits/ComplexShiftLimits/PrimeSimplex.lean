import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeSimplex
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction

namespace ComplexShiftLimits.PrimeSimplex

open ShiftLimits.BinIntensitySpec
open PrimeSimplexSpec
open private primeFinite densityFinite
  primeFinite_limit productFinite_limit
  density_pi_diagonal_null density_pi_sum_null
  injectiveTuples injectiveTuples_isOpen
  finiteMeasure_open_lower finiteMeasure_of_closed_upper
  finite_self_eq_normalized piece_le_of_le
  tuple_piece_sum tuple_prod_pos
  density_univ floorWeight_bounds ennreal_floorWeight
  productWeight_eq restrict_finset_sum
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

private theorem finiteMeasure_apply_tendsto {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [Nonempty X] [HasOuterApproxClosed X]
    {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X} (h : Tendsto μ atTop (𝓝 ν))
    {E : Set X} (hE : (ν : Measure X) (frontier E) = 0) :
    Tendsto (fun j => (μ j : Measure X) E) atTop (𝓝 ((ν : Measure X) E)) := by
  exact tendsto_measure_of_le_liminf_measure_of_limsup_measure_le interior_subset subset_closure
    hE (finiteMeasure_open_lower h isOpen_interior)
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure)

private def restrictFinite {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X)
    (E : Set X) : FiniteMeasure X :=
  ⟨(μ : Measure X).restrict E, inferInstance⟩

private theorem restrict_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [Nonempty X] [HasOuterApproxClosed X]
    {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X} (h : Tendsto μ atTop (𝓝 ν))
    {E : Set X} (_hm : MeasurableSet E) (he : (ν : Measure X) (frontier E) = 0) :
    Tendsto (fun j => restrictFinite (μ j) E) atTop (𝓝 (restrictFinite ν E)) := by
  apply finiteMeasure_of_closed_upper
  · apply ENNReal.tendsto_coe.mp
    simp only [FiniteMeasure.ennreal_mass]
    change Tendsto (fun j => (μ j : Measure X).restrict E univ) atTop
      (𝓝 ((ν : Measure X).restrict E univ))
    simpa only [Measure.restrict_apply_univ] using finiteMeasure_apply_tendsto h he
  · intro F hF
    change atTop.limsup (fun j => (μ j : Measure X).restrict E F) ≤
      (ν : Measure X).restrict E F
    simp_rw [Measure.restrict_apply hF.measurableSet]
    have ha : ∀ᵐ x ∂(ν : Measure X), x ∉ frontier E := compl_mem_ae_iff.mpr he
    have heq : (ν : Measure X) (F ∩ closure E) = (ν : Measure X) (F ∩ E) := by
      apply measure_congr
      filter_upwards [ha] with x hx
      apply propext
      change (x ∈ F ∧ x ∈ closure E) ↔ (x ∈ F ∧ x ∈ E)
      refine and_congr_right fun _ => ⟨fun hc => interior_subset ?_, fun he => subset_closure he⟩
      by_contra hi
      exact hx ⟨hc, hi⟩
    calc
      _ ≤ atTop.limsup (fun j => (μ j : Measure X) (F ∩ closure E)) :=
        limsup_le_limsup (Eventually.of_forall fun j => measure_mono (inter_subset_inter_right _ subset_closure))
      _ ≤ (ν : Measure X) (F ∩ closure E) :=
        FiniteMeasure.limsup_measure_closed_le_of_tendsto h (hF.inter isClosed_closure)
      _ = _ := heq

theorem primePieceMeasureLimit : PrimeSimplexSpec.primePieceMeasureLimitStatement :=
  ShiftLimits.BinIntensity.primePieceMeasureLimit

/-- Weak convergence against real tests also gives the complex tests used in Fourier expansions. -/
theorem weakLimit_integral_complex {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {μ : ℕ → Measure Y} {ν : Measure Y} [∀ j, IsFiniteMeasure (μ j)] [IsFiniteMeasure ν]
    (h : WeakLimit μ ν) (f : Y →ᵇ ℂ) :
    Tendsto (fun j => ∫ y, f y ∂μ j) atTop (𝓝 (∫ y, f y ∂ν)) := by
  let re := f.comp Complex.re Complex.reCLM.lipschitzWith
  let im := f.comp Complex.im Complex.imCLM.lipschitzWith
  have re_eq (m : Measure Y) [IsFiniteMeasure m] :
      (∫ y, (f y).re ∂m) = (∫ y, f y ∂m).re :=
    Complex.reCLM.integral_comp_comm (f.integrable m)
  have im_eq (m : Measure Y) [IsFiniteMeasure m] :
      (∫ y, (f y).im ∂m) = (∫ y, f y ∂m).im :=
    Complex.imCLM.integral_comp_comm (f.integrable m)
  have hr : Tendsto (fun j => (∫ y, f y ∂μ j).re) atTop (𝓝 (∫ y, f y ∂ν).re) := by
    have hr' := h re
    change Tendsto (fun j => ∫ y, (f y).re ∂μ j) atTop (𝓝 (∫ y, (f y).re ∂ν)) at hr'
    simpa only [re_eq] using hr'
  have hi : Tendsto (fun j => (∫ y, f y ∂μ j).im) atTop (𝓝 (∫ y, f y ∂ν).im) := by
    have hi' := h im
    change Tendsto (fun j => ∫ y, (f y).im ∂μ j) atTop (𝓝 (∫ y, (f y).im ∂ν)) at hi'
    simpa only [im_eq] using hi'
  have ht := (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hr.prodMk_nhds hi)
  simpa only [Function.comp_def, Complex.equivRealProdCLM_symm_apply,
    Complex.re_add_im] using ht

private theorem closedPrime_eq_restrict {δ d : ℝ} (hd : d < δ) (N : ℕ) :
    closedPrimePieceMeasure δ N = (primePieceMeasure d N).restrict (Ici δ) := by
  classical
  unfold closedPrimePieceMeasure primePieceMeasure largePrimes
  rw [restrict_finset_sum]
  simp_rw [Measure.restrict_smul, restrict_dirac, smul_ite, smul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_Ici]
  constructor
  · rintro ⟨hp, hp', h⟩
    exact ⟨hp, ⟨hp', hd.trans_le h⟩, h⟩
  · rintro ⟨hp, ⟨hp', _⟩, h⟩
    exact ⟨hp, hp', h⟩

private theorem closedDensity_eq_restrict {δ d : ℝ} (hd : d < δ) :
    closedPieceDensity δ = (pieceDensity d).restrict (Ici δ) := by
  ext E hE
  rw [closedPieceDensity, pieceDensity, Measure.restrict_apply hE,
    withDensity_apply _ hE, withDensity_apply _ (hE.inter measurableSet_Ici),
    Measure.restrict_restrict hE, Measure.restrict_restrict (hE.inter measurableSet_Ici)]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_Ioc]
  exact ⟨fun ⟨h, hδ, h1⟩ => ⟨⟨h, hδ⟩, hd.trans_le hδ, h1⟩,
    fun ⟨⟨h, hδ⟩, _, h1⟩ => ⟨h, hδ, h1⟩⟩

theorem closedPrimePieceMeasureLimit : closedPrimePieceMeasureLimitStatement := by
  intro δ hδ hδ₁ f
  let d := δ / 2
  have hd : d < δ := by dsimp [d]; linarith
  let : Fact (0 < d) := ⟨by dsimp [d]; positivity⟩
  let : Fact (d < 1) := ⟨hd.trans hδ₁⟩
  have he : (pieceDensity d) (frontier (Ici δ)) = 0 := by
    rw [frontier_Ici]
    exact measure_singleton δ
  have h := restrict_limit (primeFinite_limit d) measurableSet_Ici he
  have hw := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  change Tendsto (fun N => ∫ x, f x ∂(primePieceMeasure d N).restrict (Ici δ))
    atTop (𝓝 (∫ x, f x ∂(pieceDensity d).restrict (Ici δ))) at hw
  simpa only [← closedPrime_eq_restrict hd, ← closedDensity_eq_restrict hd] using hw

theorem primeDiagonalLimit : primeDiagonalLimitStatement := by
  intro δ hδ hδ₁ k
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  have hc : IsClosed {x : Fin k → ℝ | ¬ Function.Injective x} :=
    (injectiveTuples_isOpen k).isClosed_compl
  have hu := FiniteMeasure.limsup_measure_closed_le_of_tendsto (productFinite_limit δ k) hc
  change atTop.limsup (fun N => primeProduct δ N k {x | ¬ Function.Injective x}) ≤
    pieceProduct δ k {x | ¬ Function.Injective x} at hu
  rw [show pieceProduct δ k {x | ¬ Function.Injective x} = 0 from
    density_pi_diagonal_null δ k] at hu
  exact tendsto_of_le_liminf_of_limsup_le bot_le hu

private def closedBoundaryStrip (k : ℕ) (a : ℝ) : Set (Fin k → ℝ) :=
  {x | 1 - a ≤ ∑ i, x i} ∩ {x | ∑ i, x i ≤ 1}

private theorem closedBoundaryStrip_closed (k : ℕ) (a : ℝ) :
    IsClosed (closedBoundaryStrip k a) :=
  (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

private theorem boundaryStrip_subset_closed {k : ℕ} {α a : ℝ} (h : α ≤ a) :
    boundaryStrip k α ⊆ closedBoundaryStrip k a :=
  fun _ hx => ⟨(sub_le_sub_left h 1).trans hx.1.le, hx.2⟩

private theorem densityClosedBoundarySmall (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)]
    (k : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ pieceProduct δ k (closedBoundaryStrip k a) < ε := by
  have han : Antitone (fun n : ℕ => closedBoundaryStrip k ((1 : ℝ) / (n + 1))) := by
    intro m n h x hx
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
    have hd : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := by gcongr
    exact ⟨(sub_le_sub_left hd 1).trans hx.1, hx.2⟩
  have hi : (⋂ n : ℕ, closedBoundaryStrip k ((1 : ℝ) / (n + 1))) = {x | ∑ i, x i = 1} := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx
      have hright := (hx 0).2
      change ∑ i, x i ≤ (1 : ℝ) at hright
      apply hright.antisymm
      by_contra! h
      obtain ⟨n, hn⟩ := exists_nat_gt ((1 - ∑ i, x i)⁻¹)
      have hcast : (1 - ∑ i, x i)⁻¹ < (n : ℝ) + 1 := by linarith
      have hh : (1 : ℝ) / ((n : ℝ) + 1) < 1 - ∑ i, x i := by
        apply (div_lt_iff₀ (by positivity)).2
        simpa [inv_eq_one_div, mul_comm] using (div_lt_iff₀ (sub_pos.mpr h)).1
          (show 1 / (1 - ∑ i, x i) < (n : ℝ) + 1 by simpa [one_div] using hcast)
      have hleft := (hx n).1
      change 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i, x i at hleft
      linarith
    · intro hx n
      change ∑ i, x i = (1 : ℝ) at hx
      exact ⟨by change 1 - 1 / ((n : ℝ) + 1) ≤ ∑ i, x i; rw [hx]
                exact sub_le_self _ (by positivity), hx.le⟩
  let : IsFiniteMeasure (pieceProduct δ k) := by unfold pieceProduct; infer_instance
  have ht := tendsto_measure_iInter_atTop (μ := pieceProduct δ k)
    (fun n => (closedBoundaryStrip_closed k _).measurableSet.nullMeasurableSet) han
    ⟨0, measure_ne_top _ _⟩
  rw [hi, show pieceProduct δ k {x | ∑ i, x i = 1} = 0 from
    density_pi_sum_null δ k one_ne_zero] at ht
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn n le_rfl⟩

theorem primeBoundaryCost : primeBoundaryCostStatement := by
  intro δ hδ hδ₁ k ε hε
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  obtain ⟨a, ha, hsmall⟩ := densityClosedBoundarySmall δ k ε hε
  refine ⟨a, ha, fun α _ hα => ?_⟩
  have hu := FiniteMeasure.limsup_measure_closed_le_of_tendsto (productFinite_limit δ k)
    (closedBoundaryStrip_closed k a)
  change atTop.limsup (fun N => primeProduct δ N k (closedBoundaryStrip k a)) ≤
    pieceProduct δ k (closedBoundaryStrip k a) at hu
  filter_upwards [eventually_lt_of_limsup_lt (hu.trans_lt hsmall)] with N hN
  exact (measure_mono (boundaryStrip_subset_closed hα)).trans_lt hN

private theorem closedPrimeProduct_le {d δ : ℝ} (hd : d < δ) (N k : ℕ) :
    Measure.pi (fun _ : Fin k => closedPrimePieceMeasure δ N) ≤ primeProduct d N k := by
  simp_rw [closedPrime_eq_restrict hd]
  change Measure.pi (fun _ : Fin k => (primePieceMeasure d N).restrict (Ici δ)) ≤
    Measure.pi (fun _ : Fin k => primePieceMeasure d N)
  rw [← Measure.restrict_pi_pi]
  exact Measure.restrict_le_self

theorem closedPrimeDiagonalLimit (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1) (k : ℕ) :
    Tendsto (fun N => Measure.pi (fun _ : Fin k => closedPrimePieceMeasure δ N)
      {x | ¬ Function.Injective x}) atTop (𝓝 0) := by
  have hd : δ / 2 < δ := by linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (primeDiagonalLimit (δ / 2) (by positivity) (hd.trans hδ₁) k)
  · intro N
    exact bot_le
  · intro N
    exact Measure.le_iff'.mp (closedPrimeProduct_le hd N k) _

theorem closedPrimeBoundaryCost (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (k : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α ≤ a → ∀ᶠ N : ℕ in atTop,
      Measure.pi (fun _ : Fin k => closedPrimePieceMeasure δ N) (boundaryStrip k α) < ε := by
  have hd : δ / 2 < δ := by linarith
  obtain ⟨a, ha, hb⟩ := primeBoundaryCost (δ / 2) (by positivity) (hd.trans hδ₁) k ε hε
  refine ⟨a, ha, fun α hα hαa => ?_⟩
  filter_upwards [hb α hα hαa] with N hN
  exact (Measure.le_iff'.mp (closedPrimeProduct_le hd N k) _).trans_lt hN

theorem floorInteriorEstimate : floorInteriorEstimateStatement := by
  intro N Q α hN hQ _ h
  have hb := floorWeight_bounds (show 0 < N by omega) hQ
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine ⟨sub_nonneg.mpr hb.2, ?_⟩
  have hr : (N : ℝ) ^ (1 - α) = (N : ℝ) ^ (-α) * N := by
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add hNr, Real.rpow_one]
  apply (show (Q : ℝ)⁻¹ - ((N / Q : ℕ) : ℝ) / N ≤ (N : ℝ)⁻¹ by linarith [hb.1]).trans
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hNr hQr]
  simpa [hr, mul_comm] using h

theorem floorSimplexLimit : floorSimplexLimitStatement := by
  intro δ hδ hδ₁ k f
  apply (ShiftLimits.BinIntensity.distinctTupleMeanLimit δ hδ hδ₁ k f).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [ShiftLimits.BinIntensity.distinctTupleMean_eq_divisorTupleWeights δ N k hN]


private instance divisorTupleWeights_finite (δ : ℝ) (N k : ℕ) :
    IsFiniteMeasure (divisorTupleWeights δ N k) := by
  constructor
  classical
  unfold divisorTupleWeights
  simp only [Measure.finsetSum_apply, ENNReal.sum_lt_top]
  intro q _
  split_ifs
  · simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    by_cases hN : N = 0
    · subst N
      simp
    · exact ENNReal.div_lt_top (by simp) (by exact_mod_cast hN)
  · simp

/-- Restricting the lower strip coordinatewise retains exactly the closed-cutoff selections. -/
theorem closedFloorSimplexLimit (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1) (k : ℕ) :
    WeakLimit
      (fun N => (divisorTupleWeights (δ / 2) N k).restrict (univ.pi fun _ => Ici δ))
      ((Measure.pi (fun _ : Fin k => closedPieceDensity δ)).restrict {x | ∑ i, x i < 1}) := by
  let d := δ / 2
  have hd : d < δ := by dsimp [d]; linarith
  let : Fact (0 < d) := ⟨by dsimp [d]; positivity⟩
  let : Fact (d < 1) := ⟨hd.trans hδ₁⟩
  let E : Set (Fin k → ℝ) := univ.pi fun _ => Ici δ
  let S : Set (Fin k → ℝ) := {x | ∑ i, x i < 1}
  have hE : IsClosed E := isClosed_set_pi fun _ _ => isClosed_Ici
  have hfront : frontier E ⊆ ⋃ i : Fin k, {x | x i = δ} := by
    intro x hx
    have hxE := hE.frontier_subset hx
    by_contra h
    have hxlt : ∀ i, δ < x i := by
      intro i
      have hle : δ ≤ x i := (mem_univ_pi.mp hxE) i
      exact lt_of_le_of_ne hle (fun he => h (mem_iUnion.mpr ⟨i, he.symm⟩))
    have hopen : IsOpen (univ.pi (fun _ : Fin k => Ioi δ)) :=
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi
    have hsub : (univ.pi (fun _ : Fin k => Ioi δ)) ⊆ E :=
      fun y hy => mem_univ_pi.mpr fun i => show δ ≤ y i from
        (show δ < y i from mem_univ_pi.mp hy i).le
    exact hx.2 ((interior_maximal hsub hopen) (mem_univ_pi.mpr hxlt))
  have hn : simplexIntensity d k (frontier E) = 0 := by
    refine measure_mono_null hfront (measure_iUnion_null fun i => ?_)
    change (Measure.pi (fun _ : Fin k => pieceDensity d)).restrict S {x | x i = δ} = 0
    apply le_antisymm _ bot_le
    exact ((Measure.restrict_le_self (s := S)) {x | x i = δ}).trans
      (le_of_eq (Measure.pi_hyperplane (fun _ : Fin k => pieceDensity d) i δ))
  let ν : FiniteMeasure (Fin k → ℝ) := ⟨simplexIntensity d k, by
    unfold simplexIntensity
    infer_instance⟩
  let μ (N : ℕ) : FiniteMeasure (Fin k → ℝ) := ⟨divisorTupleWeights d N k, inferInstance⟩
  have hl : Tendsto μ atTop (𝓝 ν) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (floorSimplexLimit d (by dsimp [d]; positivity) (hd.trans hδ₁) k)
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (restrict_limit hl hE.measurableSet hn)
  have heq : (simplexIntensity d k).restrict E =
      (Measure.pi (fun _ : Fin k => closedPieceDensity δ)).restrict S := by
    change ((Measure.pi (fun _ : Fin k => pieceDensity d)).restrict S).restrict E = _
    rw [Measure.restrict_comm hE.measurableSet]
    change ((Measure.pi (fun _ : Fin k => pieceDensity d)).restrict
      (univ.pi fun _ => Ici δ)).restrict S = _
    rw [Measure.restrict_pi_pi]
    simp_rw [← closedDensity_eq_restrict hd]
  intro f
  specialize ht f
  change Tendsto (fun N => ∫ x, f x ∂(divisorTupleWeights d N k).restrict E)
    atTop (𝓝 (∫ x, f x ∂(simplexIntensity d k).restrict E)) at ht
  simpa only [heq] using ht

private theorem finiteProduct_normalized {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : FiniteMeasure X) (k : ℕ) :
    FiniteMeasure.pi (fun _ : Fin k => μ) =
      μ.mass ^ k • (ProbabilityMeasure.pi (fun _ : Fin k => μ.normalize)).toFiniteMeasure := by
  apply Subtype.ext
  change Measure.pi (fun _ : Fin k => (μ : Measure X)) = _
  apply Measure.pi_eq
  intro S hS
  change ((μ.mass ^ k : ℝ≥0) • Measure.pi (fun _ : Fin k => (μ.normalize : Measure X)))
    (univ.pi S) = _
  rw [Measure.smul_apply, Measure.pi_pi]
  simp_rw [finite_self_eq_normalized μ (S _)]
  simp only [ Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ((μ.mass ^ k : ℝ≥0) : ℝ≥0∞) * _ = _
  rw [ENNReal.coe_pow]

private theorem finiteProduct_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    [BorelSpace X] [Nonempty X] {μj : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (h : Tendsto μj atTop (𝓝 μ)) (hμ : μ ≠ 0) (k : ℕ) :
    Tendsto (fun j => FiniteMeasure.pi (fun _ : Fin k => μj j)) atTop
      (𝓝 (FiniteMeasure.pi (fun _ : Fin k => μ))) := by
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto h hμ
  have hp : Tendsto (fun j => ProbabilityMeasure.pi (fun _ : Fin k => (μj j).normalize))
      atTop (𝓝 (ProbabilityMeasure.pi (fun _ : Fin k => μ.normalize))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun _ => hn)
  have hpf := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp
  simpa only [finiteProduct_normalized, Function.comp_def] using (h.mass.pow k).smul hpf

private theorem exists_mul_small (C : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ≥0∞, 0 < η ∧ (C : ℝ≥0∞) * η < ε := by
  have hc : Continuous (fun x : ℝ≥0∞ => (C : ℝ≥0∞) * x) :=
    ENNReal.continuous_const_mul ENNReal.coe_ne_top
  have h0 : Tendsto (fun x : ℝ≥0∞ => (C : ℝ≥0∞) * x) (𝓝[>] 0) (𝓝 0) := by
    have ht := (hc.continuousAt (x := (0 : ℝ≥0∞))).tendsto
    simpa only [mul_zero] using ht.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0∞)))
  have he := h0.eventually_lt_const hε
  have hp : ∀ᶠ x : ℝ≥0∞ in 𝓝[>] 0, x > 0 := self_mem_nhdsWithin
  exact (hp.and he).exists

section Marks

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X]
  [BorelSpace X] [Nonempty X]

private theorem continuous_sizes (k : ℕ) : Continuous (sizes : (Fin k → ℝ × X) → _) := by
  unfold sizes
  fun_prop

private theorem measurableSet_markedSimplex (k : ℕ) :
    MeasurableSet (markedSimplex (X := X) k) :=
  (isOpen_lt (show Continuous (fun z : Fin k → ℝ × X => ∑ i, (z i).1) by fun_prop)
    continuous_const).measurableSet

private theorem map_sizes_product (μ : Measure (ℝ × X)) [IsFiniteMeasure μ] (k : ℕ) :
    (markedProduct μ k).map sizes = Measure.pi (fun _ : Fin k => μ.map Prod.fst) :=
  Measure.pi_map_pi fun _ => measurable_fst.aemeasurable

private theorem marked_sum_null (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)]
    (μ : Measure (ℝ × X)) [IsFiniteMeasure μ] (hm : μ.map Prod.fst = pieceDensity δ)
    (k : ℕ) :
    markedProduct μ k {z | ∑ i, (z i).1 = 1} = 0 := by
  have h := map_sizes_product μ k
  simp only [hm] at h
  rw [← show sizes ⁻¹' {x : Fin k → ℝ | ∑ i, x i = 1} =
    {z : Fin k → ℝ × X | ∑ i, (z i).1 = 1} from rfl,
    ← Measure.map_apply (continuous_sizes k).measurable
      (measurableSet_eq_fun (by fun_prop) measurable_const), h]
  exact density_pi_sum_null δ k one_ne_zero

private theorem marked_frontier_null (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)]
    (μ : Measure (ℝ × X)) [IsFiniteMeasure μ] (hm : μ.map Prod.fst = pieceDensity δ)
    (k : ℕ) :
    markedProduct μ k (frontier (markedSimplex k)) = 0 := by
  apply measure_mono_null _ (marked_sum_null δ μ hm k)
  change frontier ((fun z : Fin k → ℝ × X => ∑ i, (z i).1) ⁻¹' Iio 1) ⊆ _
  refine (Continuous.frontier_preimage_subset (by fun_prop) _).trans ?_
  rw [frontier_Iio]
  exact subset_rfl

private def markedFiniteProduct (μ : Measure (ℝ × X)) [IsFiniteMeasure μ]
    (k : ℕ) : FiniteMeasure (Fin k → ℝ × X) :=
  ⟨markedProduct μ k, by unfold markedProduct; infer_instance⟩

private theorem markedFiniteProduct_limit (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (k : ℕ) (μj : ℕ → Measure (ℝ × X)) (μ : Measure (ℝ × X))
    [∀ j, IsFiniteMeasure (μj j)] [IsFiniteMeasure μ]
    (hw : WeakLimit μj μ) (hm : μ.map Prod.fst = pieceDensity δ) :
    Tendsto (fun j => markedFiniteProduct (μj j) k) atTop (𝓝 (markedFiniteProduct μ k)) := by
  let a (j : ℕ) : FiniteMeasure (ℝ × X) := ⟨μj j, inferInstance⟩
  let b : FiniteMeasure (ℝ × X) := ⟨μ, inferInstance⟩
  have h : Tendsto a atTop (𝓝 b) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hw
  have hne : b ≠ 0 := by
    intro hz
    have hzero : μ = 0 := congrArg (fun m : FiniteMeasure (ℝ × X) => (m : Measure (ℝ × X))) hz
    rw [hzero, Measure.map_zero] at hm
    have heq := congrArg (fun m : Measure ℝ => m univ) hm
    change (0 : ℝ≥0∞) = pieceDensity δ univ at heq
    rw [density_univ δ hδ hδ₁.le] at heq
    have hpos : 0 < Real.log (1 / δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa))
    exact (ENNReal.ofReal_pos.mpr hpos).ne' heq.symm
  exact finiteProduct_limit h hne k

theorem markedProductLimit : markedProductLimitStatement := by
  intro X _ _ _ _ _ δ hδ hδ₁ k μj μ _ _ hw hm E hE hEnull
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  have hp := markedFiniteProduct_limit δ hδ hδ₁ k μj μ hw hm
  have hs := restrict_limit hp (measurableSet_markedSimplex k) (marked_frontier_null δ μ hm k)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (restrict_limit hs hE hEnull)

private instance markedPrime_finite (δ : ℝ) (N : ℕ) (mark : ℕ → X) :
    IsFiniteMeasure (markedPrimeMeasure δ N mark) := by
  unfold markedPrimeMeasure
  exact ⟨by simp [Measure.finsetSum_apply, Measure.smul_apply, ENNReal.sum_lt_top]⟩

private theorem markedPrimeProduct_atomic (δ : ℝ) (N k : ℕ) (mark : ℕ → X) :
    markedProduct (markedPrimeMeasure δ N mark) k =
      ∑ q : Fin k → ↥(largePrimes δ N),
        (∏ i, ENNReal.ofReal ((q i : ℕ) : ℝ)⁻¹) •
          Measure.dirac (fun i => (piece N (q i), mark (q i))) := by
  classical
  unfold markedProduct
  apply Measure.pi_eq
  intro E hE
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (.univ_pi hE), Set.indicator_apply, Pi.one_apply, mul_ite,
    mul_one, mul_zero]
  have he (i : Fin k) : markedPrimeMeasure δ N mark (E i) =
      ∑ p : ↥(largePrimes δ N),
        if (piece N p, mark p) ∈ E i then ENNReal.ofReal ((p : ℕ) : ℝ)⁻¹ else 0 := by
    simp only [markedPrimeMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hE i), Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    exact (Finset.sum_attach _ _).symm
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : ∀ i, (piece N (q i), mark (q i)) ∈ E i
  · simp [hq]
  · obtain ⟨i, hi⟩ := not_forall.mp hq
    rw [ite_eq_right (by simpa using hq), Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

private def markedClosedSimplex (k : ℕ) : Set (Fin k → ℝ × X) :=
  {z | ∑ i, (z i).1 ≤ 1}

private theorem markedClosedSimplex_closed (k : ℕ) :
    IsClosed (markedClosedSimplex (X := X) k) :=
  isClosed_le (by fun_prop) continuous_const

private theorem markedUpper (δ : ℝ) (N k : ℕ) (hN : 1 < N) (mark : ℕ → X) :
    markedDivisorWeights δ N k mark ≤
      (markedProduct (markedPrimeMeasure δ N mark) k).restrict (markedClosedSimplex k) := by
  classical
  rw [markedPrimeProduct_atomic, restrict_finset_sum]
  unfold markedDivisorWeights
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Measure.restrict_smul, restrict_dirac]
  split_ifs with hq hs hs
  · rw [productWeight_eq, ennreal_floorWeight (by omega)]
    apply Measure.le_iff'.mpr
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (floorWeight_bounds (N := N) (by omega) (tuple_prod_pos q)).2) _
  · have hl : N < ∏ i, (q i : ℕ) := by
      by_contra! hp
      apply hs
      change ∑ i, piece N (q i) ≤ 1
      rw [tuple_piece_sum]
      exact piece_le_of_le hN (tuple_prod_pos q) hp
    rw [Nat.div_eq_of_lt hl]
    simp
  · exact bot_le
  · exact bot_le

private theorem markedMass (δ : ℝ) (N k : ℕ) (mark : ℕ → X) :
    markedDivisorWeights δ N k mark univ = divisorTupleWeights δ N k univ := by
  classical
  unfold markedDivisorWeights divisorTupleWeights
  simp only [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

private instance markedDivisor_finite (δ : ℝ) (N k : ℕ) (mark : ℕ → X) :
    IsFiniteMeasure (markedDivisorWeights δ N k mark) :=
  ⟨by rw [markedMass]; exact measure_lt_top _ _⟩

private theorem markedSimplex_mass (δ : ℝ) (k : ℕ) (μ : Measure (ℝ × X)) [IsFiniteMeasure μ]
    (hm : μ.map Prod.fst = pieceDensity δ) :
    (markedProduct μ k).restrict (markedSimplex k) univ = simplexIntensity δ k univ := by
  rw [Measure.restrict_apply_univ, simplexIntensity, Measure.restrict_apply_univ]
  have h := map_sizes_product μ k
  rw [hm] at h
  change markedProduct μ k (sizes ⁻¹' {x : Fin k → ℝ | ∑ i, x i < 1}) = _
  rw [← Measure.map_apply (continuous_sizes k).measurable
    (measurableSet_lt (by fun_prop) measurable_const), h]

theorem markedFloorLimit : markedFloorLimitStatement := by
  intro X _ _ _ _ _ δ hδ hδ₁ k N mark μ _ hN hw hm E hE hEnull
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  let κ (j : ℕ) : FiniteMeasure (Fin k → ℝ × X) :=
    ⟨markedDivisorWeights δ (N j) k (mark j), inferInstance⟩
  let ν : FiniteMeasure (Fin k → ℝ × X) :=
    restrictFinite ⟨markedProduct μ k, by unfold markedProduct; infer_instance⟩ (markedSimplex k)
  have hp := markedFiniteProduct_limit δ hδ hδ₁ k _ μ hw hm
  have hκ : Tendsto κ atTop (𝓝 ν) := by
    apply finiteMeasure_of_closed_upper
    · have hmass := floorSimplexLimit δ hδ hδ₁ k (1 : (Fin k → ℝ) →ᵇ ℝ)
      simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const,
        smul_eq_mul, mul_one] at hmass
      have hr : Tendsto (fun j => ((κ j).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
        change Tendsto (fun j => (markedDivisorWeights δ (N j) k (mark j) univ).toReal)
          atTop (𝓝 (((markedProduct μ k).restrict (markedSimplex k)) univ).toReal)
        simpa only [markedMass, markedSimplex_mass δ k μ hm, measureReal_def,
          Function.comp_def] using hmass.comp hN
      exact NNReal.tendsto_coe.mp hr
    · intro F hF
      change atTop.limsup (fun j => markedDivisorWeights δ (N j) k (mark j) F) ≤
        (markedProduct μ k).restrict (markedSimplex k) F
      rw [Measure.restrict_apply hF.measurableSet]
      have hn := marked_sum_null δ μ hm k
      have heq : markedProduct μ k (F ∩ markedClosedSimplex k) =
          markedProduct μ k (F ∩ markedSimplex k) := by
        apply measure_congr
        have hae : ∀ᵐ z ∂markedProduct μ k, (∑ i, (z i).1) ≠ 1 := compl_mem_ae_iff.mpr hn
        filter_upwards [hae] with z hz
        apply propext
        change (z ∈ F ∧ (∑ i, (z i).1) ≤ 1) ↔ (z ∈ F ∧ (∑ i, (z i).1) < 1)
        exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h hz, le_of_lt⟩
      calc
        _ ≤ atTop.limsup (fun j => markedProduct (markedPrimeMeasure δ (N j) (mark j))
            k (F ∩ markedClosedSimplex k)) := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [(tendsto_atTop.mp hN) 2] with j hj
          have h := (Measure.le_iff'.mp (markedUpper δ (N j) k hj (mark j))) F
          rwa [Measure.restrict_apply hF.measurableSet] at h
        _ ≤ markedProduct μ k (F ∩ markedClosedSimplex k) :=
          FiniteMeasure.limsup_measure_closed_le_of_tendsto hp
            (hF.inter (markedClosedSimplex_closed k))
        _ = _ := heq
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (restrict_limit hκ hE hEnull)

theorem markedPrimeMeasure_map_fst (δ : ℝ) (N : ℕ) (mark : ℕ → X) :
    (markedPrimeMeasure δ N mark).map Prod.fst = primePieceMeasure δ N := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA]
  simp only [markedPrimeMeasure, primePieceMeasure, Measure.finsetSum_apply,
    Measure.smul_apply, Measure.dirac_apply' _ (measurable_fst hA), Measure.dirac_apply' _ hA]
  rfl

private theorem boundaryStrip_measurable (k : ℕ) (α : ℝ) : MeasurableSet (boundaryStrip k α) :=
  (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) measurable_const)

theorem markedPrimeBoundaryCost : markedPrimeBoundaryCostStatement := by
  intro X _ _ _ _ _ δ hδ hδ₁ k N mark hN C F hF ε hε
  obtain ⟨η, hη, hC⟩ := exists_mul_small C hε
  obtain ⟨a, ha, hb⟩ := primeBoundaryCost δ hδ hδ₁ k η hη
  refine ⟨a, ha, fun α hα hαa => ?_⟩
  filter_upwards [hN.eventually (hb α hα hαa), (tendsto_atTop.mp hN) 2] with j hj hjN
  let S : Set (Fin k → ℝ × X) := sizes ⁻¹' boundaryStrip k α
  have hmap : markedProduct (markedPrimeMeasure δ (N j) (mark j)) k S =
      primeProduct δ (N j) k (boundaryStrip k α) := by
    rw [show S = sizes ⁻¹' boundaryStrip k α from rfl,
      ← Measure.map_apply (continuous_sizes k).measurable (boundaryStrip_measurable k α),
      map_sizes_product, markedPrimeMeasure_map_fst]
    rfl
  have hw : markedDivisorWeights δ (N j) k (mark j) S ≤
      primeProduct δ (N j) k (boundaryStrip k α) := by
    rw [← hmap]
    exact (Measure.le_iff'.mp (markedUpper δ (N j) k hjN (mark j)) S).trans
      (Measure.restrict_le_self S)
  change (∫⁻ z in S, F j z ∂markedDivisorWeights δ (N j) k (mark j)) < ε
  calc
    _ ≤ ∫⁻ _ in S, (C : ℝ≥0∞) ∂markedDivisorWeights δ (N j) k (mark j) :=
      lintegral_mono (hF j)
    _ = _ := setLIntegral_const _ _
    _ ≤ (C : ℝ≥0∞) * η := by gcongr; exact hw.trans hj.le
    _ < ε := hC

theorem markedDensityBoundaryCost : markedDensityBoundaryCostStatement := by
  intro X _ _ _ _ _ δ hδ hδ₁ k C ε hε
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  obtain ⟨η, hη, hC⟩ := exists_mul_small C hε
  obtain ⟨a, ha, hb⟩ := densityClosedBoundarySmall δ k η hη
  refine ⟨a, ha, fun α _ hα μ _ hm F hF => ?_⟩
  let S : Set (Fin k → ℝ × X) := sizes ⁻¹' boundaryStrip k α
  have hmap : markedProduct μ k S = pieceProduct δ k (boundaryStrip k α) := by
    rw [show S = sizes ⁻¹' boundaryStrip k α from rfl,
      ← Measure.map_apply (continuous_sizes k).measurable (boundaryStrip_measurable k α),
      map_sizes_product, hm]
    rfl
  change (∫⁻ z in S, F z ∂markedProduct μ k) < ε
  calc
    _ ≤ ∫⁻ _ in S, (C : ℝ≥0∞) ∂markedProduct μ k := lintegral_mono hF
    _ = _ := setLIntegral_const _ _
    _ ≤ (C : ℝ≥0∞) * η := by
      gcongr
      rw [hmap]
      exact (measure_mono (boundaryStrip_subset_closed hα)).trans hb.le
    _ < ε := hC

end Marks

end

end ComplexShiftLimits.PrimeSimplex
