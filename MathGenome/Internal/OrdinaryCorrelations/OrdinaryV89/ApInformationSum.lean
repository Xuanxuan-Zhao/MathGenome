import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInformationSum
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApMutual
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondLimit
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.ApInformationSum

noncomputable abbrev fieldInformation := @Specs.fieldInformation
abbrev CondIndependent := @Specs.CondIndependent
abbrev CountablyGeneratedModNull := @Specs.CountablyGeneratedModNull

open private atom atom_integrable law_eq_condExp law_mem_unit from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
open private law_map integral_posteriorEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApMutual
open private entropyReal_sum posteriorEntropy_integrable integrable_negMulLog
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation
open private correctedTerm correctedTerm_nonneg from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence
open scoped Classical

/-- The sum of the marginal entropies minus the joint entropy is the divergence
from the joint law to the product of its marginals. -/
private theorem productEntropyGap {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    {p : (∀ i, β i) → ℝ} {u : ∀ i, β i → ℝ}
    (hp : IsProbabilityVector p) (hu : ∀ i, IsProbabilityVector (u i))
    (hm : ∀ i a, (∑ x with x i = a, p x) = u i a) :
    0 ≤ (∑ i, entropyReal (u i)) - entropyReal p ∧
    (p = (fun x => ∏ i, u i (x i)) → entropyReal p = ∑ i, entropyReal (u i)) := by
  classical
  let q : (∀ i, β i) → ℝ := fun x => ∏ i, u i (x i)
  have hq0 (x) : 0 ≤ q x := Finset.prod_nonneg fun i _ => (hu i).1 (x i)
  have hp1 : ∑ x, p x = 1 := by simpa only [tsum_fintype] using hp.tsum_eq_one
  have hu1 (i) : ∑ a, u i a = 1 := by simpa only [tsum_fintype] using (hu i).tsum_eq_one
  have hq1 : ∑ x, q x = 1 := by
    change (∑ x : ∀ i, β i, ∏ i, u i (x i)) = 1
    rw [← Fintype.prod_sum, show (fun i => ∑ a, u i a) = fun _ => 1 from funext hu1]
    simp
  have hle (x) (i) : p x ≤ u i (x i) := by
    rw [← hm i (x i)]
    exact Finset.single_le_sum (fun y _ => hp.1 y) (by simp)
  have hc (x) (hx : 0 < p x) : 0 < q x :=
    Finset.prod_pos fun i _ => hx.trans_le (hle x i)
  have hterm (x) :
      OrdinaryV89.relativeEntropyTerm (p x) (q x) =
        p x * Real.log (p x) - p x * (∑ i, Real.log (u i (x i))) := by
    rcases (hp.1 x).eq_or_lt with hz | hz
    · simp [← hz, OrdinaryV89.relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm]
    · change p x * Real.log (p x / q x) = _
      rw [Real.log_div hz.ne' (hc x hz).ne']
      change p x * (Real.log (p x) - Real.log (∏ i, u i (x i))) = _
      rw [Real.log_prod (fun i _ => (hz.trans_le (hle x i)).ne'), mul_sub]
  have hs (i) : (∑ x, p x * Real.log (u i (x i))) = ∑ a, u i a * Real.log (u i a) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : ∀ j, β j => x i)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_congr rfl (fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]), ← Finset.sum_mul, hm]
  have hsum : (∑ x, correctedTerm (p x) (q x)) =
      (∑ i, entropyReal (u i)) - entropyReal p := by
    simp only [correctedTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm, hp1, hq1,
      entropyReal_sum hp, fun i => entropyReal_sum (hu i)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (∀ i, β i))) (t := Finset.univ)
      (f := fun x i => p x * Real.log (u i (x i)))]
    simp only [hs, Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
    ring
  constructor
  · rw [← hsum]
    exact Finset.sum_nonneg fun x _ => correctedTerm_nonneg (hp.1 x) (hq0 x) (hc x)
  · intro he
    have hz (x) : correctedTerm (p x) (q x) = 0 := by
      have hx : p x = q x := congrFun he x
      rcases (hp.1 x).eq_or_lt with h | h
      · simp [correctedTerm, ← hx, ← h, OrdinaryV89.relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm]
      · simp [correctedTerm, ← hx, OrdinaryV89.relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm, div_self h.ne']
    have hzero : 0 = (∑ i, entropyReal (u i)) - entropyReal p := by simpa only [hz, Finset.sum_const_zero] using hsum
    exact (sub_eq_zero.mp hzero.symm).symm

section Finite

variable {Ω ι : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
  [mβ : ∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
  {G : MeasurableSpace Ω} {R : ∀ i, Ω → β i}

local notation "H" => @conditionalEntropyReal _ _ m μ
local notation "law" => @conditionalLaw _ _ m μ

private theorem jointEntropyBound (hG : G ≤ m) (hR : ∀ i, Measurable[m] (R i)) :
    H G (fun ω i => R i ω) ≤ ∑ i, H G (R i) := by
  classical
  let _ : MeasurableSpace Ω := m
  let J := fun ω i => R i ω
  have hJ : Measurable[m] J := Measurable.of_eval hR
  have hm : ∀ᵐ ω ∂μ, ∀ i a, (∑ x with x i = a, law G J ω x) = law G (R i) ω a := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => ?_
    exact law_map (m := m) (μ := μ) (G := G) (J := J) (f := fun x => x i) hJ (hR i) a
  simp_rw [← integral_posteriorEntropy (m := m) μ hG]
  rw [← integral_finsetSum _ (fun i _ => posteriorEntropy_integrable (m := m) hG (hR i))]
  apply integral_mono_ae (posteriorEntropy_integrable (m := m) hG hJ)
    (integrable_finsetSum _ (fun i _ => posteriorEntropy_integrable (m := m) hG (hR i)))
  filter_upwards [hm, conditionalLaw_ae_isProbabilityVector (m := m) μ hG hJ,
    ae_all_iff.mpr (fun i => conditionalLaw_ae_isProbabilityVector (m := m) μ hG (hR i))]
    with ω hω hp hu
  simpa only [Finset.sum_apply, ApInformation.Specs.posteriorEntropy] using
    sub_nonneg.mp (productEntropyGap hp hu hω).1

private theorem jointEntropyOfIndependent (hG : G ≤ m) (hR : ∀ i, Measurable[m] (R i))
    (hI : @CondIndependent Ω ι m μ G (fun i => (mβ i).comap (R i))) :
    H G (fun ω i => R i ω) = ∑ i, H G (R i) := by
  classical
  let _ : MeasurableSpace Ω := m
  let J := fun ω i => R i ω
  have hJ : Measurable[m] J := Measurable.of_eval hR
  have hm : ∀ᵐ ω ∂μ, ∀ i a, (∑ x with x i = a, law G J ω x) = law G (R i) ω a := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun a =>
      law_map (m := m) (μ := μ) (G := G) (J := J) (f := fun x => x i) hJ (hR i) a
  have hprod : ∀ᵐ ω ∂μ, ∀ x, law G J ω x = ∏ i, law G (R i) ω (x i) := by
    refine ae_all_iff.mpr fun x => ?_
    have h := hI Finset.univ (fun i => R i ⁻¹' {x i})
      (fun i _ => ⟨{x i}, measurableSet_singleton _, rfl⟩)
    have he : (⋂ i ∈ Finset.univ, R i ⁻¹' {x i}) = J ⁻¹' {x} := by
      ext ω
      simp [J, funext_iff]
    rw [he] at h
    filter_upwards [h, law_eq_condExp (m := m) (μ := μ) (G := G) hJ x,
      ae_all_iff.mpr (fun i => law_eq_condExp (m := m) (μ := μ) (G := G) (hR i) (x i))]
      with ω hω hj hi
    change μ[atom J x | G] ω = ∏ i, μ[atom (R i) (x i) | G] ω at hω
    rw [hj, hω]
    exact Finset.prod_congr rfl fun i _ => (hi i).symm
  simp_rw [← integral_posteriorEntropy (m := m) μ hG]
  rw [← integral_finsetSum _ (fun i _ => posteriorEntropy_integrable (m := m) hG (hR i))]
  apply integral_congr_ae
  filter_upwards [hm, hprod, conditionalLaw_ae_isProbabilityVector (m := m) μ hG hJ,
    ae_all_iff.mpr (fun i => conditionalLaw_ae_isProbabilityVector (m := m) μ hG (hR i))]
    with ω hω hq hp hu
  simpa only [Finset.sum_apply, ApInformation.Specs.posteriorEntropy] using
    (productEntropyGap hp hu hω).2 (funext hq)

end Finite

theorem finiteLetters : Specs.FiniteLetters := by
  intro Ω ι α m _ _ mα _ β _ mβ _ μ _ G W R hG hW hR hI
  let _ : MeasurableSpace Ω := m
  let J := fun ω i => R i ω
  have hJ : Measurable[m] J := Measurable.of_eval hR
  have h₁ := jointEntropyOfIndependent (m := m) hG hR hI
  have h₂ := jointEntropyBound (μ := μ) (sup_le hG hW.comap_le) hR
  constructor
  · change (∑ i, (@conditionalEntropyReal _ _ m μ G (R i) -
        @conditionalEntropyReal _ _ m μ (G ⊔ mα.comap W) (R i))) ≤
      @conditionalEntropyReal _ _ m μ G J - @conditionalEntropyReal _ _ m μ (G ⊔ mα.comap W) J
    rw [Finset.sum_sub_distrib, ← h₁]
    exact sub_le_sub_left h₂ _
  · change @ApMutual.Specs.conditionalMutualInformation _ _ _ m _ μ G J W ≤ _
    rw [ApMutual.symmetry μ hG hJ hW]
    exact sub_le_self _ ENNReal.toReal_nonneg

section Approximation

variable {Ω α : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] {W : Ω → α}

local notation "H" => @conditionalEntropyReal _ _ m μ
local notation "law" => @conditionalLaw _ _ m μ

private theorem entropy_eq_sum_integrals {K : MeasurableSpace Ω} (hK : K ≤ m)
    (hW : Measurable[m] W) :
    H K W = ∑ a, ∫ ω, Real.negMulLog (law K W ω a) ∂μ := by
  rw [← integral_posteriorEntropy (m := m) μ hK W, ← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [conditionalLaw_ae_isProbabilityVector (m := m) μ hK hW] with ω hω
    simpa only [Finset.sum_apply, ApInformation.Specs.posteriorEntropy] using entropyReal_sum hω
  · intro a _
    exact integrable_negMulLog (m := m) ((conditionalLaw_measurable (m := m) μ K W a).mono hK le_rfl)
      (law_mem_unit (m := m) hK hW a)

private theorem entropy_tendsto {K : ℕ → MeasurableSpace Ω} (hK : ∀ n, K n ≤ m)
    (hmK : Monotone K) (hW : Measurable[m] W) :
    Tendsto (fun n => H (K n) W) atTop (𝓝 (H (⨆ n, K n) W)) := by
  have hS : (⨆ n, K n) ≤ m := iSup_le hK
  simp only [entropy_eq_sum_integrals (m := m) (μ := μ) (hK _) hW, entropy_eq_sum_integrals (m := m) (μ := μ) hS hW]
  apply tendsto_finsetSum
  intro a _
  have ha : MemLp (atom W a) 2 μ :=
    memLp_indicator_const _ (hW (measurableSet_singleton a)).nullMeasurableSet _ (Or.inr (measure_ne_top _ _))
  have hconv : TendstoInMeasure μ (fun n ω => law (K n) W ω a) atTop
      (fun ω => law (⨆ n, K n) W ω a) := by
    apply TendstoInMeasure.congr (fun n => (law_eq_condExp (m := m) (G := K n) hW a).symm)
      (law_eq_condExp (m := m) (G := ⨆ n, K n) hW a).symm
    exact tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp) (ApCondLimit.l2Convergence (μ := μ) K hK hmK _ ha)
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (hconv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_⟩
  · exact fun n => (Real.continuous_negMulLog.measurable.comp
      ((conditionalLaw_measurable (m := m) μ (K (ns (ms n))) W a).mono (hK _) le_rfl)).aestronglyMeasurable
  · intro n
    filter_upwards [law_mem_unit (m := m) (hK (ns (ms n))) hW a] with ω hω
    rw [Real.norm_of_nonneg (Real.negMulLog_nonneg hω.1 hω.2)]
    exact (Real.negMulLog_le_one_sub_self hω.1).trans (sub_le_self _ hω.1)
  · filter_upwards [hms] with ω hω
    exact (Real.continuous_negMulLog.tendsto _).comp hω

/-- Fields whose events are represented up to almost-everywhere equality. -/
private abbrev eventsModuloNull (μ : Measure Ω) (K : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' E := ∃ D : Set Ω, MeasurableSet[K] D ∧ E =ᵐ[μ] D
  measurableSet_empty := ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro E ⟨D, hD, hED⟩
    exact ⟨Dᶜ, hD.compl, hED.mono fun _ h => by exact congrArg Not h⟩
  measurableSet_iUnion := by
    intro E hE
    choose D hD heq using hE
    refine ⟨⋃ n, D n, MeasurableSet.iUnion hD, ?_⟩
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    simp only [mem_iUnion]
    exact propext (exists_congr fun i => iff_of_eq (hω i))

omit [IsProbabilityMeasure μ] in
private theorem le_eventsModuloNull (K : MeasurableSpace Ω) : K ≤ eventsModuloNull (m := m) μ K :=
  fun E hE => ⟨E, hE, EventuallyEq.rfl⟩

omit [IsProbabilityMeasure μ] in
private theorem eventsModuloNull_mono {K L : MeasurableSpace Ω} (h : K ≤ L) :
    eventsModuloNull (m := m) μ K ≤ eventsModuloNull (m := m) μ L :=
  fun _ ⟨D, hD, heq⟩ => ⟨D, h D hD, heq⟩

private theorem entropy_congr_fields {K L : MeasurableSpace Ω} (hKL : K ≤ L) (hL : L ≤ m)
    (hrep : L ≤ eventsModuloNull (m := m) μ K) (hW : Measurable[m] W) : H K W = H L W := by
  have hK := hKL.trans hL
  have hce (a : α) : μ[atom W a | K] =ᵐ[μ] μ[atom W a | L] := by
    have hi : Integrable (atom W a) μ := atom_integrable (m := m) (μ := μ) hW a
    refine ae_eq_condExp_of_forall_setIntegral_eq hL hi
      (fun E _ _ => integrable_condExp.integrableOn) ?_
      ((stronglyMeasurable_condExp.mono hKL).aestronglyMeasurable)
    intro E hE _
    obtain ⟨D, hD, heq⟩ := hrep E hE
    rw [setIntegral_congr_set heq, setIntegral_condExp hK hi hD, setIntegral_congr_set heq.symm]
  rw [← integral_posteriorEntropy (m := m) μ hK W, ← integral_posteriorEntropy (m := m) μ hL W]
  apply integral_congr_ae
  have hlaw (a : α) : (fun ω => law K W ω a) =ᵐ[μ] (fun ω => law L W ω a) :=
    (law_eq_condExp (m := m) (G := K) hW a).trans ((hce a).trans (law_eq_condExp (m := m) (G := L) hW a).symm)
  filter_upwards [ae_all_iff.mpr hlaw] with ω hω
  exact congrArg entropyReal (funext hω)

/-- The first n membership bits of a countable generating sequence. -/
private noncomputable def partition (K : MeasurableSpace Ω)
    [@MeasurableSpace.CountablyGenerated Ω K] (n : ℕ) (ω : Ω) (j : Fin n) : Bool :=
  @decide (ω ∈ @MeasurableSpace.natGeneratingSequence Ω K _ j) (Classical.propDecidable _)

omit m in
private theorem partition_comap (K : MeasurableSpace Ω)
    [@MeasurableSpace.CountablyGenerated Ω K] (n : ℕ) :
    MeasurableSpace.comap (partition K n) inferInstance =
      ⨆ j : Fin n, MeasurableSpace.generateFrom {@MeasurableSpace.natGeneratingSequence Ω K _ j} := by
  classical
  rw [show partition K n = fun ω j => partition K n ω j from rfl, MeasurableSpace.comap_process_pi]
  congr 1
  funext j
  let E := @MeasurableSpace.natGeneratingSequence Ω K _ j
  have he : (fun ω => partition K n ω j) ⁻¹' {true} = E := by
    ext ω
    simp [partition, E]
  apply le_antisymm
  · refine Measurable.comap_le ?_
    change Measurable[MeasurableSpace.generateFrom ({E} : Set (Set Ω))] (fun ω => partition K n ω j)
    have hEm : MeasurableSet[MeasurableSpace.generateFrom {E}] E :=
      MeasurableSpace.measurableSet_generateFrom (by simp)
    have ht : (fun ω => partition K n ω j) = fun ω => if ω ∈ E then true else false := by
      funext ω
      by_cases h : ω ∈ E <;> simp [partition, E, h]
    rw [ht]
    exact measurable_const.piecewise hEm measurable_const
  · exact MeasurableSpace.generateFrom_le fun D hD => by
      rw [Set.mem_singleton_iff.mp hD]
      change MeasurableSet[MeasurableSpace.comap (fun ω => partition K n ω j) inferInstance] E
      rw [← he]
      exact ⟨{true}, measurableSet_singleton _, rfl⟩

omit m in
private theorem partition_monotone (K : MeasurableSpace Ω)
    [@MeasurableSpace.CountablyGenerated Ω K] :
    Monotone (fun n => MeasurableSpace.comap (partition K n) inferInstance) := by
  intro a b hab
  dsimp only
  rw [partition_comap, partition_comap]
  exact iSup_le fun j => le_iSup_of_le (Fin.castLE hab j) le_rfl

omit m in
private theorem partition_iSup (K : MeasurableSpace Ω)
    [@MeasurableSpace.CountablyGenerated Ω K] :
    (⨆ n, MeasurableSpace.comap (partition K n) inferInstance) = K := by
  simp only [partition_comap]
  apply le_antisymm
  · exact iSup_le fun n => iSup_le fun j => MeasurableSpace.generateFrom_le fun E hE => by
      rw [Set.mem_singleton_iff.mp hE]
      exact @MeasurableSpace.measurableSet_natGeneratingSequence Ω K _ j
  · refine (@MeasurableSpace.generateFrom_natGeneratingSequence Ω K _).symm.le.trans ?_
    apply MeasurableSpace.generateFrom_le
    rintro E ⟨j, rfl⟩
    refine (show MeasurableSpace.generateFrom {@MeasurableSpace.natGeneratingSequence Ω K _ j} ≤
        ⨆ n, ⨆ k : Fin n, MeasurableSpace.generateFrom {@MeasurableSpace.natGeneratingSequence Ω K _ k} from
      le_iSup_of_le (j + 1) (le_iSup_of_le (⟨j, Nat.lt_succ_self j⟩ : Fin (j+1)) le_rfl)) _
      (MeasurableSpace.measurableSet_generateFrom (by simp))

end Approximation


section Fields

variable {Ω α : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [mα : MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
  {W : Ω → α} {G : MeasurableSpace Ω}

local notation "H" => @conditionalEntropyReal _ _ m μ

omit [IsProbabilityMeasure μ] mα [MeasurableSingletonClass α] [Fintype α] in
private theorem information_le_entropy (F : MeasurableSpace Ω) :
    @fieldInformation Ω m μ G F α W ≤ H G W :=
  sub_le_self _ ENNReal.toReal_nonneg

private theorem information_mono (hG : G ≤ m) (hW : Measurable[m] W)
    {F K : MeasurableSpace Ω} (hFK : F ≤ K) (hK : K ≤ m) :
    @fieldInformation Ω m μ G F α W ≤ @fieldInformation Ω m μ G K α W := by
  apply sub_le_sub_left
  apply ENNReal.toReal_mono (conditionalEntropy_ne_top_of_finite (m := m) μ _ _)
  exact ApEntropy.conditioningDecreases (m := m) μ (sup_le_sup_left hFK G) (sup_le hG hK) hW

private theorem information_tendsto (hG : G ≤ m) (hW : Measurable[m] W)
    {K : ℕ → MeasurableSpace Ω} (hK : ∀ n, K n ≤ m) (hmK : Monotone K) :
    Tendsto (fun n => @fieldInformation Ω m μ G (K n) α W) atTop
      (𝓝 (@fieldInformation Ω m μ G (⨆ n, K n) α W)) := by
  have ht := entropy_tendsto (m := m) (μ := μ) (K := fun n => G ⊔ K n)
    (fun n => sup_le hG (hK n)) (fun _ _ h => sup_le_sup_left (hmK h) _) hW
  rw [← sup_iSup] at ht
  exact tendsto_const_nhds.sub ht

private theorem information_congr (hG : G ≤ m) (hW : Measurable[m] W)
    {K L : MeasurableSpace Ω} (hKL : K ≤ L) (hL : L ≤ m)
    (hrep : L ≤ eventsModuloNull (m := m) μ K) :
    @fieldInformation Ω m μ G K α W = @fieldInformation Ω m μ G L α W := by
  apply congrArg (H G W - ·)
  apply entropy_congr_fields (m := m) (μ := μ) (sup_le_sup_left hKL G) (sup_le hG hL) _ hW
  exact sup_le (le_sup_left.trans (le_eventsModuloNull (m := m) (μ := μ) _))
    (hrep.trans (eventsModuloNull_mono (m := m) (μ := μ) le_sup_right))

private theorem finiteObservations {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [mβ : ∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)] {R : ∀ i, Ω → β i}
    (hG : G ≤ m) (hW : Measurable[m] W) (hR : ∀ i, Measurable[m] (R i))
    (hI : @CondIndependent Ω ι m μ G (fun i => (mβ i).comap (R i))) :
    (∑ i, @fieldInformation Ω m μ G ((mβ i).comap (R i)) α W) ≤
      @fieldInformation Ω m μ G (⨆ i, (mβ i).comap (R i)) α W := by
  let _ : MeasurableSpace Ω := m
  have hb := (finiteLetters μ hG hW hR hI).1
  have hJ : Measurable[m] (fun ω i => R i ω) := Measurable.of_eval hR
  have hs (i) := ApMutual.symmetry μ hG (hR i) hW
  have ht := ApMutual.symmetry μ hG hJ hW
  simp_rw [hs, ht] at hb
  simpa only [ApMutual.Specs.conditionalMutualInformation, Specs.fieldInformation,
    MeasurableSpace.comap_process_pi] using hb

end Fields

theorem finiteFields : Specs.FiniteFields := by
  classical
  intro Ω ι α m _ _ mα _ μ _ G W F hG hW hF hgen hI
  let _ : MeasurableSpace Ω := m
  choose K hKF hKgen hrep using hgen
  let R (n : ℕ) (i : ι) := @partition Ω (K i) (hKgen i) n
  let L (n : ℕ) (i : ι) := MeasurableSpace.comap (R n i) inferInstance
  have hLmon (i) : Monotone (fun n => L n i) := @partition_monotone Ω (K i) (hKgen i)
  have hLK (i) : (⨆ n, L n i) = K i := @partition_iSup Ω (K i) (hKgen i)
  have hLK' (n i) : L n i ≤ K i := (le_iSup (fun n => L n i) n).trans (hLK i).le
  have hLF (n i) : L n i ≤ F i := (hLK' n i).trans (hKF i)
  have hLm (n i) : L n i ≤ m := (hLF n i).trans (hF i)
  have hlim₁ (i) : Tendsto (fun n => @fieldInformation Ω m μ G (L n i) α W)
      atTop (𝓝 (@fieldInformation Ω m μ G (K i) α W)) := by
    simpa only [hLK i] using information_tendsto (m := m) (μ := μ) hG hW
      (fun n => hLm n i) (hLmon i)
  have hlim₂ : Tendsto (fun n => @fieldInformation Ω m μ G (⨆ i, L n i) α W)
      atTop (𝓝 (@fieldInformation Ω m μ G (⨆ i, K i) α W)) := by
    have hs : (⨆ n, ⨆ i, L n i) = ⨆ i, K i := iSup_comm.trans (iSup_congr hLK)
    simpa only [hs] using information_tendsto (m := m) (μ := μ) hG hW
      (K := fun n => ⨆ i, L n i) (fun n => iSup_le (hLm n))
      (fun a b hab => iSup_mono fun i => hLmon i hab)
  have hb (n) : (∑ i, @fieldInformation Ω m μ G (L n i) α W) ≤
      @fieldInformation Ω m μ G (⨆ i, L n i) α W := by
    apply finiteObservations (m := m) (R := R n) hG hW (fun i => Measurable.of_comap_le (m₁ := m) (hLm n i))
    exact fun s E hE => hI s E (fun i hi => hLF n i _ (hE i hi))
  have hlim := le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ (fun i _ => hlim₁ i)) hlim₂ hb
  have hEq (i) : @fieldInformation Ω m μ G (K i) α W =
      @fieldInformation Ω m μ G (F i) α W :=
    information_congr hG hW (hKF i) (hF i) (hrep i)
  have hJrep : (⨆ i, F i) ≤ eventsModuloNull (m := m) μ (⨆ i, K i) :=
    iSup_le fun i => (show F i ≤ eventsModuloNull (m := m) μ (K i) from hrep i).trans (eventsModuloNull_mono (m := m) (μ := μ) (le_iSup K i))
  have hJeq := information_congr (m := m) (μ := μ) hG hW (iSup_mono hKF) (iSup_le hF) hJrep
  simp only [hEq, hJeq] at hlim
  exact ⟨hlim, information_le_entropy _⟩

private theorem condIndependent_subtype {Ω ι : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {G : MeasurableSpace Ω} {F : ι → MeasurableSpace Ω}
    (hI : @CondIndependent Ω ι m μ G F) (s : Finset ι) :
    @CondIndependent Ω (↥s) m μ G (fun i => F i) := by
  classical
  intro t E hE
  let e : ↥s ↪ ι := Function.Embedding.subtype _
  let D (i : ι) : Set Ω := if hi : i ∈ s then E ⟨i, hi⟩ else Set.univ
  have hre (i : ↥s) : D (e i) = E i := dite_eq_left i.property
  have ht (i) (hi : i ∈ t.map e) : MeasurableSet[F i] (D i) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    rw [hre]
    exact hE j hj
  have hset : (⋂ i ∈ t.map e, D i) = ⋂ i ∈ t, E i := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro hh i hi
      exact hre i ▸ hh (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    · intro hh i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      rw [hre]
      exact hh j hj
  simpa only [hset, Finset.prod_map, Function.comp_apply, hre] using hI (t.map e) D ht

theorem countableFields : Specs.CountableFields := by
  classical
  intro Ω ι α m _ _ mα _ μ _ G W F hG hW hF hgen hI
  let _ : MeasurableSpace Ω := m
  let f := fun i => @fieldInformation Ω m μ G (F i) α W
  let C := @fieldInformation Ω m μ G (⨆ i, F i) α W
  have hf : 0 ≤ f := fun i => by
    apply sub_nonneg.mpr
    exact ENNReal.toReal_mono (conditionalEntropy_ne_top_of_finite (m := m) μ G W)
      (ApEntropy.conditioningDecreases (m := m) μ le_sup_left (sup_le hG (hF i)) hW)
  have hs (s : Finset ι) : ∑ i ∈ s, f i ≤ C := by
    have hb := (finiteFields (ι := ↥s) μ hG hW (fun i => hF i) (fun i => hgen i)
      (condIndependent_subtype hI s)).1
    rw [← Finset.sum_attach]
    refine hb.trans ?_
    exact information_mono (m := m) (μ := μ) hG hW
      (iSup_le fun i : ↥s => le_iSup F (i : ι)) (iSup_le hF)
  exact ⟨summable_of_sum_le hf hs, Real.tsum_le_of_sum_le hf hs, information_le_entropy _⟩


theorem countableLetters : Specs.CountableLetters := by
  intro Ω ι α m _ _ mα _ β mβ μ _ G W R hG hW hR hgen hind
  let _ : MeasurableSpace Ω := m
  have h := countableFields μ hG hW (fun i => (hR i).comap_le) hgen hind
  simpa only [ApMutual.Specs.conditionalMutualInformation, Specs.fieldInformation,
    MeasurableSpace.comap_process_pi] using h

theorem separateIndependenceExample : Specs.SeparateIndependenceExample := by
  classical
  let ν : Measure Bool := Measure.uniformOfFinset Finset.univ
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.div_self (by simp) (by simp)⟩
  let μ := ν.prod ν
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.snd
  let Z : Bool × Bool → Bool := fun ω => xor (X ω) (Y ω)
  have hm (f : Bool × Bool → Bool) : Measurable f := measurable_of_countable f
  have hν (a : Bool) : ν {a} = (2 : ℝ≥0∞)⁻¹ := by simp [ν]
  have hμ (a b : Bool) : μ {(a,b)} = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
    change ν.prod ν {(a,b)} = _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hν, hν, pow_two]
  have hpair (f g : Bool × Bool → Bool)
      (h : ∀ a b, ∃ u v, (fun ω => (f ω, g ω)) ⁻¹' {(a,b)} = {(u,v)}) :
      μ.map (fun ω => (f ω, g ω)) = μ := by
    refine Measure.ext_of_singleton fun ⟨a,b⟩ => ?_
    obtain ⟨u,v,he⟩ := h a b
    rw [Measure.map_apply ((hm f).prodMk (hm g)) (measurableSet_singleton _), he, hμ, hμ]
  have hZX : μ.map (fun ω => (Z ω, X ω)) = μ := by
    apply hpair
    intro a b
    refine ⟨b, xor a b, ?_⟩
    ext ⟨u,v⟩
    cases a <;> cases b <;> cases u <;> cases v <;> simp [Set.preimage, X, Y, Z, Bool.xor]
  have hZY : μ.map (fun ω => (Z ω, Y ω)) = μ := by
    apply hpair
    intro a b
    refine ⟨xor a b, b, ?_⟩
    ext ⟨u,v⟩
    cases a <;> cases b <;> cases u <;> cases v <;> simp [Set.preimage, X, Y, Z, Bool.xor]
  have hX : μ.map X = ν := by
    change Measure.map Prod.fst (ν.prod ν) = ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hY : μ.map Y = ν := by
    change Measure.map Prod.snd (ν.prod ν) = ν
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hZ : μ.map Z = ν := by
    have hh := congrArg (Measure.map (Prod.fst : Bool × Bool → Bool)) hZX
    rw [Measure.map_map measurable_fst ((hm Z).prodMk (hm X))] at hh
    exact hh.trans hX
  refine ⟨μ, inferInstance, ?_, ?_, ?_, ?_⟩
  · apply (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hm X).aemeasurable
      (hm Y).aemeasurable).2
    rw [hX, hY]
    exact Measure.map_id
  · apply (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hm Z).aemeasurable
      (hm X).aemeasurable).2
    rw [hZ, hX, hZX]
  · apply (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hm Z).aemeasurable
      (hm Y).aemeasurable).2
    rw [hZ, hY, hZY]
  · intro h
    have hh := ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp h {false} {(false,false)}
      (measurableSet_singleton _) (measurableSet_singleton _)
    have hJ : (fun ω => (X ω, Y ω)) ⁻¹' {(false,false)} = {(false,false)} := rfl
    have hE : Z ⁻¹' {false} ∩ {(false,false)} = {(false,false)} := by
      ext ⟨u,v⟩
      cases u <;> cases v <;> simp [Set.preimage, X, Y, Z, Bool.xor]
    have hz : μ (Z ⁻¹' {false}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [← Measure.map_apply (hm Z) (measurableSet_singleton false), hZ, hν]
    rw [hJ, hE, hz, hμ] at hh
    have hhReal := congrArg ENNReal.toReal hh
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] at hhReal

end OrdinaryV89.ApInformationSum
