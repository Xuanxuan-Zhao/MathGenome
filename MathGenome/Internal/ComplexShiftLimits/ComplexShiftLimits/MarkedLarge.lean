import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkedLarge
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology BoundedContinuousFunction

namespace ComplexShiftLimits.MarkedLarge

open MarkedLargeSpec NoiseDataSpec PrimeSimplexSpec ComplexShiftLimits.PrimeSimplex
open ShiftLimits.BinIntensitySpec (WeakLimit piece pieceDensity largePrimes)
open ShiftLimits.ListsSpec (LengthSequence)
open NoiseSpec (PartSize poissonDirichletOne)

noncomputable section

private theorem continuous_character (b : ℤ) : Continuous (character b) := by
  unfold character
  fun_prop

private theorem norm_character (b : ℤ) (t : ℝ) : ‖character b t‖ = 1 := by
  simp [character, Complex.norm_exp, Complex.mul_re]

private theorem continuous_selectionTest (b : ℤ) (k : ℕ) :
    Continuous (selectionTest b : (Fin k → ℝ × Angle) → ℂ) :=
  continuous_finsetProd _ fun i _ =>
    ((continuous_character b).comp
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply i)))).sub continuous_const

private theorem norm_selectionTest (b : ℤ) {k : ℕ} (z : Fin k → ℝ × Angle) :
    ‖selectionTest b z‖ ≤ (2 : ℝ) ^ k := by
  rw [selectionTest, norm_prod]
  calc
    _ ≤ ∏ _i : Fin k, (2 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
        calc
          _ ≤ ‖character b (z i).2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_character, norm_one]; norm_num
    _ = _ := by simp

private def selectionBCF (b : ℤ) (k : ℕ) : (Fin k → ℝ × Angle) →ᵇ ℂ where
  toFun := selectionTest b
  continuous_toFun := continuous_selectionTest b k
  map_bounded' := ⟨2 * 2 ^ k, fun x y => by
    calc
      dist _ _ ≤ ‖selectionTest b x‖ + ‖selectionTest b y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * 2 ^ k := by linarith [norm_selectionTest b x, norm_selectionTest b y]⟩

private instance finite_markedProduct {ν : Measure (ℝ × Angle)} [IsFiniteMeasure ν]
    (k : ℕ) : IsFiniteMeasure (markedProduct ν k) := by
  unfold markedProduct
  infer_instance

open private markedDivisor_finite from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex in
theorem primeOrderLimit : primeOrderLimitStatement := by
  intro δ hδ hδ' N g ν _ hN hweak hm b k
  have hδ₁ : δ < 1 := by linarith
  have hw := markedFloorLimit Angle δ hδ hδ₁ k (fun j => (N j : ℕ))
    (fun j p => principalAngle (g j p)) ν hN hweak hm univ MeasurableSet.univ (by simp)
  simp only [Measure.restrict_univ] at hw
  have hf := weakLimit_integral_complex hw (selectionBCF b k)
  exact hf.div_const _

open private map_sizeIntensity realSizeDensity finite_sizeStrip sizeVolume invSizeWeight measurable_invSizeWeight embedding_size from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel

private theorem measurable_markStrip (δ : ℝ) : MeasurableSet (markStrip δ) :=
  (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))

private theorem measurable_ambient : Measurable (fun u : MarkedPart => ((u.1 : ℝ), u.2)) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

private theorem ambientStrip_fst (δ : ℝ) (hδ : 0 < δ) {μ : Measure MarkedPart}
    (hm : μ.map Prod.fst = sizeIntensity) :
    (ambientStrip δ μ).map Prod.fst = pieceDensity δ := by
  rw [ambientStrip, Measure.map_map measurable_fst measurable_ambient]
  change (μ.restrict (markStrip δ)).map (Subtype.val ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_subtype_coe
    (measurable_fst : Measurable (Prod.fst : MarkedPart → PartSize))]
  change (Measure.map Prod.fst (μ.restrict (Prod.fst ⁻¹' NoiseDataSpec.sizeStrip δ))).map Subtype.val = _
  have hr : MeasurableSet (NoiseDataSpec.sizeStrip δ) :=
    measurableSet_lt measurable_const measurable_subtype_coe
  rw [← Measure.restrict_map measurable_fst hr, hm]
  change (sizeIntensity.restrict (Subtype.val ⁻¹' Ioi δ)).map Subtype.val = _
  rw [← Measure.restrict_map measurable_subtype_coe measurableSet_Ioi, map_sizeIntensity,
    restrict_withDensity measurableSet_Ioi, pieceDensity]
  rw [← withDensity_indicator measurableSet_Ioc, ← withDensity_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi δ
  · have hx0 : 0 < x := hδ.trans hx
    by_cases h : x ≤ 1 <;> simp [realSizeDensity, hx, hx0, h, mem_Ioc, show δ < x from hx]
  · have hn : x ∉ Ioc δ 1 := fun h => hx h.1
    simp [hx, hn]

private theorem finite_ambientStrip (δ : ℝ) (hδ : 0 < δ) {μ : Measure MarkedPart}
    (hm : μ.map Prod.fst = sizeIntensity) : IsFiniteMeasure (ambientStrip δ μ) := by
  have hS : MeasurableSet (sizeStrip δ) :=
    measurableSet_lt measurable_const measurable_subtype_coe
  haveI := finite_sizeStrip hδ
  have h := calc
    (ambientStrip δ μ) univ = μ (markStrip δ) := by
      rw [ambientStrip, Measure.map_apply measurable_ambient MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]
    _ = sizeIntensity (sizeStrip δ) := by
      rw [← hm, Measure.map_apply measurable_fst hS]
      rfl
    _ = (sizeIntensity.restrict (sizeStrip δ)) univ := by rw [Measure.restrict_apply_univ]
  exact ⟨h.trans_lt (measure_lt_top _ _)⟩

private theorem stepMarkMeasure_fst {K : PartSize → Circle}
    (hK : NoiseSpec.IsIntervalStepMark K) :
    (stepMarkMeasure K).map Prod.fst = sizeIntensity := by
  have hmeas : Measurable K := by
    have h := ComplexShiftLimits.measurableExtendMark hK
    simpa [Function.comp_def, NoiseSpec.extendMark] using h.comp
      (measurable_subtype_coe : Measurable ((↑) : PartSize → ℝ))
  have hmk : Measurable (fun x => (x, principalAngle (K x))) :=
    measurable_id.prodMk ((Complex.measurable_arg.comp continuous_subtype_val.measurable).subtype_mk.comp hmeas)
  change Measure.map Prod.fst (sizeIntensity.map _) = _
  rw [Measure.map_map measurable_fst hmk]
  exact Measure.map_id

theorem stepOrderLimit : stepOrderLimitStatement := by
  intro δ hδ hδ' K ν _ hK hw hm b k
  letI (j : ℕ) := finite_ambientStrip δ hδ (stepMarkMeasure_fst (hK j))
  have hδ₁ : δ < 1 := by linarith
  have hs := markedProductLimit Angle δ hδ hδ₁ k _ ν hw hm univ MeasurableSet.univ (by simp)
  simp only [Measure.restrict_univ] at hs
  have hf := weakLimit_integral_complex hs (selectionBCF b k)
  exact hf.div_const _

theorem boundaryCost : boundaryCostStatement := by
  intro δ hδ hδ' b k N g hN η hη
  have hδ₁ : δ < 1 := by linarith
  let C : ℝ≥0 := 2 ^ k
  have hC (z : Fin k → ℝ × Angle) : ENNReal.ofReal ‖selectionTest b z‖ ≤ C := by
    simpa [C, ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ))] using
      ENNReal.ofReal_le_ofReal (norm_selectionTest b z)
  obtain ⟨a, ha, hp⟩ := markedPrimeBoundaryCost Angle δ hδ hδ₁ k
    (fun j => (N j : ℕ)) (fun j p => principalAngle (g j p)) hN C
    (fun _ z => ENNReal.ofReal ‖selectionTest b z‖) (fun _ z => hC z) η hη
  obtain ⟨d, hd, hs⟩ := markedDensityBoundaryCost Angle δ hδ hδ₁ k C η hη
  exact ⟨min a d, lt_min ha hd, fun α hα hle =>
    ⟨hp α hα (hle.trans (min_le_left _ _)), fun ν _ hm =>
      hs α hα (hle.trans (min_le_right _ _)) ν hm _ hC⟩⟩


private def selectedParts {k : ℕ} (e : Fin k ↪ ℕ) (a : MarkedPartition) :
    Fin k → ℝ × Angle := fun i => (a.1 (e i), a.2 (e i))

private theorem measurable_selectedParts {k : ℕ} (e : Fin k ↪ ℕ) :
    Measurable (selectedParts e) :=
  measurable_pi_iff.mpr fun i =>
    (((lp.lipschitzWith_one_eval 1 (e i)).continuous.measurable).comp measurable_fst).prodMk
      ((measurable_pi_apply (e i)).comp measurable_snd)

private def allLarge {k : ℕ} (δ : ℝ) : Set (Fin k → ℝ × Angle) :=
  {z | ∀ i, δ < (z i).1}

private theorem measurable_allLarge {k : ℕ} (δ : ℝ) :
    MeasurableSet (allLarge δ : Set (Fin k → ℝ × Angle)) := by
  rw [show (allLarge δ : Set (Fin k → ℝ × Angle)) =
      ⋂ i : Fin k, {z | δ < (z i).1} by ext z; simp [allLarge]]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply i))

private def partitionSelection (δ : ℝ) (k : ℕ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    Measure (Fin k → ℝ × Angle) :=
  Measure.sum fun e : Fin k ↪ ℕ =>
    ((markedPartitionLaw 1 κ : Measure MarkedPartition).map (selectedParts e)).restrict (allLarge δ)

private theorem partitionSelection_eq (δ : ℝ) (hδ : 0 < δ) {k : ℕ} (hk : 0 < k)
    {μ : Measure MarkedPart} {κ : Kernel PartSize Angle} [IsMarkovKernel κ]
    (hm : μ.map Prod.fst = sizeIntensity) (hμ : μ = sizeIntensity ⊗ₘ κ) :
    partitionSelection δ k κ = (markedProduct (ambientStrip δ μ) k).restrict (markedSimplex k) := by
  let c (u : Fin k → MarkedPart) : Fin k → ℝ × Angle := fun i => ((u i).1, (u i).2)
  have hc : Measurable c := measurable_pi_iff.mpr fun i =>
    measurable_ambient.comp (measurable_pi_apply i)
  have hsimplex : MeasurableSet (markedSimplex k : Set (Fin k → ℝ × Angle)) :=
    measurableSet_lt (Finset.measurable_fun_sum _ fun i _ =>
      measurable_fst.comp (measurable_pi_apply i)) measurable_const
  have hlarge : MeasurableSet (allLarge δ : Set (Fin k → ℝ × Angle)) := measurable_allLarge δ
  letI : IsFiniteMeasure (ambientStrip δ μ) := finite_ambientStrip δ hδ hm
  letI : IsFiniteMeasure sizeVolume := ⟨by
    rw [embedding_size.comap_apply, Set.image_univ, Subtype.range_coe]
    simp⟩
  letI : SigmaFinite μ := by
    rw [hμ]
    change SigmaFinite (sizeVolume.withDensity invSizeWeight ⊗ₘ κ)
    rw [Measure.withDensity_compProd measurable_invSizeWeight]
    exact SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  have hpi : (Measure.pi (fun _ : Fin k => μ)).restrict (c ⁻¹' allLarge δ) =
      Measure.pi (fun _ : Fin k => μ.restrict (markStrip δ)) := by
    rw [show c ⁻¹' allLarge δ = Set.univ.pi (fun _ : Fin k => markStrip δ) by
      ext u; simp only [allLarge, c, markStrip, NoiseDataSpec.markStrip, sizeStrip,
        NoiseDataSpec.sizeStrip, mem_preimage, mem_univ_pi, mem_ofPred_eq]]
    exact Measure.restrict_pi_pi _ _
  have hmap : ((Measure.pi (fun _ : Fin k => μ)).restrict (c ⁻¹' allLarge δ)).map c =
      markedProduct (ambientStrip δ μ) k := by
    rw [hpi, markedProduct]
    change (Measure.pi (fun _ : Fin k => μ.restrict (markStrip δ))).map c =
      Measure.pi (fun _ : Fin k => (μ.restrict (markStrip δ)).map _)
    exact @Measure.pi_map_pi _ _ (fun _ : Fin k => MarkedPart)
      (fun _ : Fin k => ℝ × Angle) _ _ _ _
      (fun _ => inferInstanceAs (SigmaFinite (ambientStrip δ μ)))
      (fun _ => measurable_ambient.aemeasurable)
  apply Measure.ext_of_lintegral
  intro f hf
  let F : MarkKernelSpec.MarkedSelection k → ℝ≥0∞ := fun p =>
    (allLarge δ).indicator f (fun i => (p.1 i, p.2 i))
  have hF : Measurable F := (hf.indicator hlarge).comp (measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  rw [partitionSelection, lintegral_sum_measure]
  simp_rw [← lintegral_indicator hlarge, lintegral_map (hf.indicator hlarge) (measurable_selectedParts _)]
  rw [← lintegral_tsum (f := fun e a => (allLarge δ).indicator f (selectedParts e a))
    (fun e => ((hf.indicator hlarge).comp (measurable_selectedParts e)).aemeasurable)]
  have hfac := ComplexShiftLimits.markedFactorial 1 κ k zero_le_one le_rfl hk F hF
  simp only [one_mul] at hfac
  change (∫⁻ a, ∑' e : Fin k ↪ ℕ, F (fun i => a.1 (e i), fun i => a.2 (e i))
    ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)) = _
  rw [hfac, ComplexShiftLimits.markedProductIntensity μ κ hμ k F hF, ← hmap,
    setLIntegral_map hsimplex hf hc]
  change (∫⁻ u in c ⁻¹' markedSimplex k, (allLarge δ).indicator f (c u)
    ∂Measure.pi (fun _ => μ)) =
    ∫⁻ u in c ⁻¹' markedSimplex k, f (c u)
      ∂((Measure.pi (fun _ => μ)).restrict (c ⁻¹' allLarge δ))
  rw [show (fun u => (allLarge δ).indicator f (c u)) =
      (c ⁻¹' allLarge δ).indicator (f ∘ c) by rfl,
    lintegral_indicator (hlarge.preimage hc),
    Measure.restrict_restrict (hlarge.preimage hc),
    Measure.restrict_restrict (hsimplex.preimage hc), inter_comm]
  rfl


/-- Every subset of size k has exactly k! enumerations by distinct slots. -/
private theorem orderedSubsetSum {A : Type*} (s : Finset A) (k : ℕ) (f : A → ℂ) :
    (∑ e : Fin k ↪ ↥s, ∏ i, f (e i)) =
      (k.factorial : ℂ) * ∑ t ∈ s.powersetCard k, ∏ x ∈ t, f x := by
  classical
  let image (e : Fin k ↪ ↥s) := Finset.univ.map (e.trans (Function.Embedding.subtype (· ∈ s)))
  have image_mem (e : Fin k ↪ ↥s) : image e ∈ s.powersetCard k := by
    refine Finset.mem_powersetCard.mpr ⟨?_, by simp [image]⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (e i).property
  rw [← Finset.sum_fiberwise_of_maps_to (fun e _ => image_mem e),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hts, htk⟩ := Finset.mem_powersetCard.mp ht
  let E := {e : Fin k ↪ ↥s // image e = t}
  let toEquiv (e : E) : Fin k ≃ ↥t :=
    Equiv.ofBijective (fun i => ⟨e.1 i, by
      have hi : ((e.1 i : ↥s) : A) ∈ image e.1 :=
        Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact Eq.mp (congrArg (fun r : Finset A => ((e.1 i : ↥s) : A) ∈ r) e.property) hi⟩)
      ⟨fun _ _ h => e.1.injective (Subtype.ext (congrArg (fun x : ↥t => (x : A)) h)), fun x => by
        have hx : (x : A) ∈ image e.1 := e.2.symm ▸ x.property
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
        exact ⟨i, Subtype.ext hi⟩⟩
  have hbij : Function.Bijective toEquiv := by
    constructor
    · intro e d h
      apply Subtype.ext
      ext i
      exact congrArg (fun q : Fin k ≃ ↥t => ((q i : ↥t) : A)) h
    · intro e
      let q : Fin k ↪ ↥s := e.toEmbedding.trans (⟨fun x : ↥t => (⟨x, hts x.property⟩ : ↥s),
          fun _ _ h => Subtype.ext (congrArg (fun x : ↥s => (x : A)) h)⟩)
      have hq : image q = t := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact (e i).property
        · intro hx
          obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
      exact ⟨⟨q, hq⟩, by ext i; rfl⟩
  have hcard : Fintype.card E = k.factorial := by
    rw [Fintype.card_congr (Equiv.ofBijective toEquiv hbij)]
    let e : Fin k ≃ ↥t := (Fintype.equivFinOfCardEq (by simpa using htk)).symm
    rw [Fintype.card_equiv e]
    simp
  letI : Fintype E := inferInstance
  rw [Finset.sum_subtype (F := (inferInstance : Fintype E)) _ (by simp), ← hcard]
  change (∑ e : E, ∏ i, f (e.1 i)) = _
  have he (e : E) : (∏ i, f (e.1 i)) = ∏ x ∈ t, f x := by
    calc
      _ = ∏ x ∈ image e.1, f x := (Finset.prod_map _ _ _).symm
      _ = _ := congrArg (fun t : Finset A => ∏ x ∈ t, f x) e.2
  simp_rw [he]
  simp [nsmul_eq_mul]

private theorem character_sum {A : Type*} (b : ℤ) (s : Finset A) (f : A → ℝ) :
    character b (∑ x ∈ s, f x) = ∏ x ∈ s, character b (f x) := by
  simp only [character, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

private theorem finiteFourierExpansion {A : Type*} (b : ℤ) (s : Finset A) (f : A → ℝ)
    (M : ℕ) (hM : s.card ≤ M) :
    character b (∑ x ∈ s, f x) =
      ∑ k ∈ Finset.range (M + 1),
        (∑ e : Fin k ↪ ↥s, ∏ i, (character b (f (e i)) - 1)) / (k.factorial : ℂ) := by
  classical
  have hprod : character b (∑ x ∈ s, f x) =
      ∏ x ∈ s, (1 + (character b (f x) - 1)) := by
    rw [character_sum]
    exact Finset.prod_congr rfl fun x _ => by ring
  rw [hprod, Finset.prod_one_add, Finset.sum_powerset]
  calc
    _ = ∑ k ∈ Finset.range (M + 1), ∑ t ∈ s.powersetCard k,
        ∏ x ∈ t, (character b (f x) - 1) := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))
      intro k _ hk
      rw [Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [orderedSubsetSum s k (fun x => character b (f x) - 1), mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]


private def partitionOrder (δ : ℝ) (b : ℤ) (k : ℕ) (a : MarkedPartition) : ℂ :=
  ∑' e : Fin k ↪ ℕ, (allLarge δ).indicator (selectionTest b) (selectedParts e a)

private theorem partitionOrder_integral (δ : ℝ) (hδ : 0 < δ) (b : ℤ)
    {k : ℕ} (hk : 0 < k) {μ : Measure MarkedPart}
    {κ : Kernel PartSize Angle} [IsMarkovKernel κ]
    (hm : μ.map Prod.fst = sizeIntensity) (hμ : μ = sizeIntensity ⊗ₘ κ) :
    (∫ a, partitionOrder δ b k a ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)) =
      ∫ z in markedSimplex k, selectionTest b z ∂markedProduct (ambientStrip δ μ) k := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let ρ (e : Fin k ↪ ℕ) := (ν.map (selectedParts e)).restrict (allLarge δ)
  let f (e : Fin k ↪ ℕ) (a : MarkedPartition) :=
    (allLarge δ).indicator (selectionTest b) (selectedParts e a)
  have hρ : IsFiniteMeasure (Measure.sum ρ) := by
    change IsFiniteMeasure (partitionSelection δ k κ)
    rw [partitionSelection_eq δ hδ hk hm hμ]
    letI := finite_ambientStrip δ hδ hm
    infer_instance
  have hi : Integrable (selectionTest b) (Measure.sum ρ) := (selectionBCF b k).integrable _
  have hcut : MeasurableSet (allLarge δ : Set (Fin k → ℝ × Angle)) := measurable_allLarge δ
  have hf e : Measurable (f e) :=
    ((continuous_selectionTest b k).measurable.indicator hcut).comp (measurable_selectedParts e)
  have hnorm (e : Fin k ↪ ℕ) :
      (∫⁻ a, ‖f e a‖ₑ ∂ν) = ∫⁻ z, ‖selectionTest b z‖ₑ ∂ρ e := by
    rw [show (fun a => ‖f e a‖ₑ) =
      (fun a => (allLarge δ).indicator (fun z => ‖selectionTest b z‖ₑ) (selectedParts e a)) by
        funext a
        by_cases ha : selectedParts e a ∈ allLarge δ <;> simp [f, ha]]
    rw [← lintegral_map (((continuous_selectionTest b k).measurable.enorm).indicator hcut)
      (measurable_selectedParts e), lintegral_indicator hcut]
  have hsum : (∑' e, ∫⁻ a, ‖f e a‖ₑ ∂ν) ≠ ∞ := by
    simp_rw [hnorm, ← lintegral_sum_measure]
    exact hi.2.ne
  change (∫ a, ∑' e, f e a ∂ν) = _
  rw [integral_tsum (fun e => (hf e).aestronglyMeasurable) hsum]
  have he (e : Fin k ↪ ℕ) :
      (∫ a, f e a ∂ν) = ∫ z, selectionTest b z ∂ρ e := by
    rw [← integral_map (measurable_selectedParts e).aemeasurable
      (((continuous_selectionTest b k).measurable.indicator hcut).aestronglyMeasurable),
      integral_indicator hcut]
  simp_rw [he]
  rw [← integral_sum_measure hi]
  change (∫ z, selectionTest b z ∂partitionSelection δ k κ) = _
  rw [partitionSelection_eq δ hδ hk hm hμ]

private theorem partitionOrder_finite (δ : ℝ) (hδ : 0 < δ) (b : ℤ)
    (k : ℕ) (a : MarkedPartition) :
    let s := (ShiftLimits.finite_lengthIndices_above (lp.memℓp a.1) hδ).toFinset
    partitionOrder δ b k a = ∑ e : Fin k ↪ ↥s, ∏ i, (character b (a.2 (e i)) - 1) := by
  classical
  let s := (ShiftLimits.finite_lengthIndices_above (lp.memℓp a.1) hδ).toFinset
  let U : Set (Fin k ↪ ℕ) := {e | ∀ i, e i ∈ s}
  have hU (e : Fin k ↪ ℕ) : e ∈ U ↔ selectedParts e a ∈ allLarge δ := by
    simp [U, s, allLarge, selectedParts]
  let equiv : U ≃ (Fin k ↪ ↥s) :=
    { toFun := fun e => e.1.codRestrict (↑s : Set ℕ) e.property
      invFun := fun e => ⟨e.trans (Function.Embedding.subtype (· ∈ s)), fun i => (e i).property⟩
      left_inv := fun e => Subtype.ext (by ext i; rfl)
      right_inv := fun e => by ext i; rfl }
  change (∑' e : Fin k ↪ ℕ,
    (allLarge δ).indicator (selectionTest b) (selectedParts e a)) = _
  have hind : (fun e : Fin k ↪ ℕ => (allLarge δ).indicator (selectionTest b) (selectedParts e a)) =
      U.indicator (fun e => selectionTest b (selectedParts e a)) := by
    ext e
    simp only [Set.indicator, ← hU]
  rw [hind, ← tsum_subtype]
  calc
    _ = ∑' e : Fin k ↪ ↥s, ∏ i, (character b (a.2 (e i)) - 1) :=
      (equiv.tsum_eq (fun e => ∏ i, (character b (a.2 (e i)) - 1)))
    _ = _ := tsum_fintype _


private theorem partitionCount (δ : ℝ) (hδ : 0 < δ) (κ : Kernel PartSize Angle)
    [IsMarkovKernel κ] :
    ∀ᵐ a ∂(markedPartitionLaw 1 κ : Measure MarkedPartition),
      ((ShiftLimits.finite_lengthIndices_above (lp.memℓp a.1) hδ).toFinset).card ≤ ⌊δ⁻¹⌋₊ := by
  have hfst : (markedPartitionLaw 1 κ : Measure MarkedPartition).map Prod.fst =
      (poissonDirichletOne : Measure LengthSequence) :=
    Measure.fst_compProd _ _
  apply ae_of_ae_map (p := fun a : LengthSequence =>
    ((ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hδ).toFinset).card ≤ ⌊δ⁻¹⌋₊)
    measurable_fst.aemeasurable
  rw [hfst]
  filter_upwards [ComplexShiftLimits.poissonDirichletOneParts] with a ha
  apply Nat.le_floor
  rw [← Set.ncard_eq_toFinset_card _ (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hδ)]
  change (Nat.card {i : ℕ // δ < a i} : ℝ) ≤ δ⁻¹
  simpa only [one_div] using (ShiftLimits.retainedLengths_card_le (fun i => a i) δ (lp.memℓp a)
    (fun i => (ha.1 i).1.le) ha.2.le hδ).2

private theorem partitionOrder_integrable (δ : ℝ) (hδ : 0 < δ) (b : ℤ) (k : ℕ)
    (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    Integrable (partitionOrder δ b k) (markedPartitionLaw 1 κ : Measure MarkedPartition) := by
  classical
  refine (integrable_const ((⌊δ⁻¹⌋₊ : ℝ) ^ k * 2 ^ k)).mono' ?_ ?_
  · exact (Measurable.tsum fun e =>
      ((continuous_selectionTest b k).measurable.indicator (measurable_allLarge δ)).comp
        (measurable_selectedParts e)).aestronglyMeasurable
  · filter_upwards [partitionCount δ hδ κ] with a ha
    let s := (ShiftLimits.finite_lengthIndices_above (lp.memℓp a.1) hδ).toFinset
    rw [partitionOrder_finite δ hδ b k a]
    change ‖∑ e : Fin k ↪ ↥s, ∏ i, (character b (a.2 (e i)) - 1)‖ ≤ _
    have hs : Fintype.card (Fin k ↪ ↥s) ≤ ⌊δ⁻¹⌋₊ ^ k := by
      calc
        _ ≤ Fintype.card (Fin k → ↥s) :=
          Fintype.card_le_of_injective _ DFunLike.coe_injective
        _ = s.card ^ k := by simp
        _ ≤ _ := Nat.pow_le_pow_left ha _
    calc
      _ ≤ ∑ e : Fin k ↪ ↥s, ‖selectionTest b (fun i => (a.1 (e i), a.2 (e i)))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin k ↪ ↥s, (2 : ℝ) ^ k :=
        Finset.sum_le_sum fun _ _ => norm_selectionTest _ _
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        gcongr
        exact_mod_cast hs

private theorem simplexTerm_zero (b : ℤ) (ν : Measure (ℝ × Angle)) :
    simplexTerm b 0 ν = 1 := by
  have h : markedSimplex 0 = (univ : Set (Fin 0 → ℝ × Angle)) := by
    ext z
    simp [markedSimplex]
  simp [simplexTerm, h, selectionTest, markedProduct, measureReal_def, Measure.pi_empty_univ]

private theorem partitionOrder_zero (δ : ℝ) (b : ℤ) (a : MarkedPartition) :
    partitionOrder δ b 0 a = 1 := by
  have h : allLarge δ = (univ : Set (Fin 0 → ℝ × Angle)) := by
    ext z
    simp [allLarge]
  simp [partitionOrder, h, selectionTest, tsum_fintype]

theorem partitionExpansion : partitionExpansionStatement := by
  intro δ hδ _ μ κ _ hm hμ b
  let M := ⌊δ⁻¹⌋₊
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  have heq : ∀ᵐ a ∂ν, character b (truncatedAngleSum 1 δ a) =
      ∑ k ∈ Finset.range (M + 1), partitionOrder δ b k a / (k.factorial : ℂ) := by
    filter_upwards [partitionCount δ hδ κ] with a ha
    let s := (ShiftLimits.finite_lengthIndices_above (lp.memℓp a.1) hδ).toFinset
    have hsum : truncatedAngleSum 1 δ a = ∑ i ∈ s, (a.2 i : ℝ) := by
      simp only [NoiseDataSpec.truncatedAngleSum, one_mul]
      rw [finsum_eq_sum_of_support_subset _ (s := s) (by
        intro i hi
        by_contra hn
        exact hi (ite_eq_right (by simpa [s] using hn)))]
      exact Finset.sum_congr rfl fun i hi => ite_eq_left (by simpa [s] using hi)
    rw [hsum, finiteFourierExpansion b s _ M ha]
    apply Finset.sum_congr rfl
    intro k _
    rw [partitionOrder_finite δ hδ b k a]
  rw [integral_congr_ae heq, integral_finsetSum _ (fun k _ =>
    (partitionOrder_integrable δ hδ b k κ).div_const _)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [div_eq_mul_inv, integral_mul_const]
  rcases k with _ | k
  · simp [partitionOrder_zero, simplexTerm_zero]
  · rw [partitionOrder_integral δ hδ b (Nat.succ_pos _) hm hμ, simplexTerm, div_eq_mul_inv]


private theorem measurable_principalAngle : Measurable NoiseDataSpec.principalAngle :=
  (Complex.measurable_arg.comp continuous_subtype_val.measurable).subtype_mk

private theorem measurable_truncatedAngleSum (δ : ℝ) (hδ : 0 < δ) :
    Measurable (NoiseDataSpec.truncatedAngleSum 1 δ) := by
  have hm (i : ℕ) : Measurable (fun a : MarkedPartition => (a.1 i : ℝ)) :=
    ((lp.lipschitzWith_one_eval 1 i).continuous.measurable :
      Measurable (fun a : LengthSequence => (a i : ℝ))).comp measurable_fst
  have hθ (i : ℕ) : Measurable (fun a : MarkedPartition => (a.2 i : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
  have he (a : MarkedPartition) : NoiseDataSpec.truncatedAngleSum 1 δ a =
      ∑' i : ℕ, if δ < a.1 i then (a.2 i : ℝ) else 0 := by
    simp only [NoiseDataSpec.truncatedAngleSum, one_mul]
    apply (tsum_eq_finsum ?_).symm
    exact (ShiftLimits.finite_lengthIndices_above (lp.memℓp a.1) hδ).subset fun i hi =>
      by_contradiction fun hn => hi (ite_eq_right hn)
  have ht : Measurable (fun a : MarkedPartition =>
      ∑' i : ℕ, if δ < a.1 i then (a.2 i : ℝ) else 0) :=
    Measurable.tsum fun i =>
      (hθ i).ite (measurableSet_lt measurable_const (hm i)) measurable_const
  exact Eq.mpr (congrArg Measurable (funext he)) ht

private def centreTest : (ℝ × Angle) →ᵇ ℝ where
  toFun u := u.2
  continuous_toFun := continuous_subtype_val.comp continuous_snd
  map_bounded' := ⟨2 * Real.pi, fun x y => by
    rw [Real.dist_eq, abs_le]
    have hx := x.2.property
    have hy := y.2.property
    change -Real.pi ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ Real.pi at hx
    change -Real.pi ≤ (y.2 : ℝ) ∧ (y.2 : ℝ) ≤ Real.pi at hy
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩

private theorem integral_centreTest (δ : ℝ) (μ : Measure MarkedPart) :
    (∫ u, centreTest u ∂ambientStrip δ μ) =
      angleCentre (μ.restrict (markStrip δ)) :=
  integral_map measurable_ambient.aemeasurable centreTest.continuous.measurable.aestronglyMeasurable

private theorem centredIntegral {A : Type*} [MeasurableSpace A] (m : Measure A)
    (b : ℤ) (f : A → ℝ) (c : ℝ) :
    (∫ a, character b (f a - c) ∂m) =
      (∫ a, character b (f a) ∂m) * character b (-c) := by
  have h (t : ℝ) : character b (t - c) = character b t * character b (-c) := by
    simp only [sub_eq_add_neg, character, Complex.ofReal_add, mul_add, Complex.exp_add]
  simp_rw [h, integral_mul_const]

private theorem stepExpansion (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    {K : PartSize → Circle} (hK : NoiseSpec.IsIntervalStepMark K) (b : ℤ) :
    (∫ a, character b (stepLargeAngleSum δ K a) ∂(poissonDirichletOne : Measure LengthSequence)) =
      ∑ k ∈ Finset.range (⌊δ⁻¹⌋₊ + 1), simplexTerm b k (ambientStrip δ (stepMarkMeasure K)) := by
  let f (a : LengthSequence) (i : ℕ) := principalAngle (NoiseSpec.extendMark K (a i))
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_principalAngle.comp
    ((ComplexShiftLimits.measurableExtendMark hK).comp (lp.lipschitzWith_one_eval 1 i).continuous.measurable)
  have hKmeas : Measurable K := by
    simpa [Function.comp_def, NoiseSpec.extendMark] using
      (ComplexShiftLimits.measurableExtendMark hK).comp (measurable_subtype_coe :
        Measurable ((↑) : PartSize → ℝ))
  let κ := Kernel.deterministic (fun x => principalAngle (K x)) (measurable_principalAngle.comp hKmeas)
  have hμ : stepMarkMeasure K = sizeIntensity ⊗ₘ κ := by
    letI : IsFiniteMeasure sizeVolume := ⟨by
      rw [embedding_size.comap_apply, Set.image_univ, Subtype.range_coe]; simp⟩
    letI : SigmaFinite sizeIntensity := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
    exact (Measure.compProd_deterministic (measurable_principalAngle.comp hKmeas)).symm
  have hkernel : partitionMarkKernel 1 κ = Kernel.deterministic f hf := by
    apply Kernel.ext
    intro a
    rw [ComplexShiftLimits.partitionMarkKernelApply 1 κ a, Kernel.deterministic_apply,
      ← Measure.infinitePi_dirac (f a)]
    congr 1
    funext i
    simp only [one_mul, f, NoiseSpec.extendMark]
    split_ifs <;> simp [κ, Kernel.deterministic_apply]
  have hlaw : (markedPartitionLaw 1 κ : Measure MarkedPartition) =
      (poissonDirichletOne : Measure LengthSequence).map (fun a => (a, f a)) := by
    change (poissonDirichletOne : Measure LengthSequence) ⊗ₘ partitionMarkKernel 1 κ = _
    rw [hkernel, Measure.compProd_deterministic]
  rw [← partitionExpansion δ hδ hδ' _ κ (stepMarkMeasure_fst hK) hμ b, hlaw,
    integral_map (φ := fun a => (a, f a)) (f := fun a =>
      character b (NoiseDataSpec.truncatedAngleSum 1 δ a)) (measurable_id.prodMk hf).aemeasurable
      (((continuous_character b).measurable.comp
        (measurable_truncatedAngleSum δ hδ)).aestronglyMeasurable)]
  simp [NoiseDataSpec.truncatedAngleSum, stepLargeAngleSum, f]

theorem stepLimit : stepLimitStatement := by
  intro δ hδ hδ' K μ κ _ hK hm hμ hw b
  letI := finite_ambientStrip δ hδ hm
  have h := tendsto_finsetSum (Finset.range (⌊δ⁻¹⌋₊ + 1)) fun k _ =>
    stepOrderLimit δ hδ hδ' K (ambientStrip δ μ) hK
      hw (ambientStrip_fst δ hδ hm) b k
  have hc := hw centreTest
  simp only [integral_centreTest] at hc
  have h' := h.mul ((continuous_character b).continuousAt.tendsto.comp hc.neg)
  simpa only [centredIntegral, NoiseDataSpec.centredAngleSum, Function.comp_def,
    stepExpansion δ hδ hδ' (hK _), partitionExpansion δ hδ hδ' _ κ hm hμ b] using h'


open private mem_largePrimes tuple_piece_sum tuple_prod_dvd_iff prefix_multiples
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

private theorem uniformPrefix_atoms (N : ShiftSpec.Positive) :
    (ShiftSpec.uniformPrefix N : Measure ℕ) =
      ((N : ℕ) : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 (N : ℕ), Measure.dirac n := by
  classical
  apply Measure.ext_of_singleton
  intro n
  change uniformOn (Set.Icc 1 (N : ℕ)) {n} = _
  rw [← Finset.coe_Icc, ← Finset.coe_singleton, uniformOn_apply_finset]
  by_cases hn : n ∈ Finset.Icc 1 (N : ℕ)
  · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hn)]
    simp [Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply',
      hn, Nat.card_Icc]
  · have hi : Finset.Icc 1 (N : ℕ) ∩ {n} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hx, rfl⟩
      exact hn hx
    rw [hi]
    simp [Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply',
      hn]

private theorem uniformPrefix_integral (N : ShiftSpec.Positive) (F : ℕ → ℂ) :
    (∫ n, F n ∂(ShiftSpec.uniformPrefix N : Measure ℕ)) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ), F n) / (N : ℕ) := by
  rw [uniformPrefix_atoms, integral_smul_measure, integral_finsetSum_measure
    (fun n _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, integral_dirac, div_eq_mul_inv, mul_comm]

private theorem primeSet_eq (δ : ℝ) (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    n.primeFactors.filter (fun p => δ < piece N p) =
      (largePrimes δ N).filter (fun p => p ∣ n) := by
  ext p
  simp only [Finset.mem_filter, mem_largePrimes, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hd, _⟩, hx⟩
    exact ⟨⟨(Nat.le_of_dvd hn hd).trans hnN, hp, hx⟩, hd⟩
  · rintro ⟨⟨_, hp, hx⟩, hd⟩
    exact ⟨⟨hp, hd, hn.ne'⟩, hx⟩

private theorem primeSet_card (δ : ℝ) (hδ : 0 < δ) {N n : ℕ} (hN : 1 < N)
    (hn : 0 < n) (hnN : n ≤ N) :
    (n.primeFactors.filter (fun p => δ < piece N p)).card ≤ ⌊δ⁻¹⌋₊ := by
  classical
  let s := n.primeFactors.filter (fun p => δ < piece N p)
  have hsub : s ⊆ largePrimes δ N := by
    intro p hp
    change p ∈ n.primeFactors.filter _ at hp
    rw [primeSet_eq δ N n hn hnN] at hp
    exact (Finset.mem_filter.mp hp).1
  let q : Fin s.card → ↥(largePrimes δ N) := fun i =>
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm i,
      hsub ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm i).property⟩
  have hq : (∏ i, (q i : ℕ)) = ∏ p ∈ s, p := by
    rw [← Finset.prod_attach s (fun p : ℕ => p)]
    exact Fintype.prod_equiv (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      (fun i => (q i : ℕ)) (fun p : ↥s => (p : ℕ)) (fun _ => rfl)
  have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp =>
    (mem_largePrimes.mp (hsub hp)).2.1.pos
  have hprod : (∏ p ∈ s, p) ≤ N :=
    (Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset s n.primeFactors id
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))).trans hnN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hsum : (∑ p ∈ s, piece N p) ≤ 1 := by
    rw [← Finset.sum_attach]
    calc
      _ = ∑ i, piece N (q i) :=
        (Fintype.sum_equiv (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm _ _
          (fun _ => rfl)).symm
      _ = piece N (∏ p ∈ s, p) := by rw [tuple_piece_sum q, hq]
      _ ≤ 1 := (div_le_one hlog).mpr (Real.log_le_log (by exact_mod_cast hpos)
        (by exact_mod_cast hprod))
  apply Nat.le_floor
  rw [inv_eq_one_div, le_div_iff₀ hδ]
  change (s.card : ℝ) * δ ≤ 1
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le).trans hsum

private theorem primeOrder_integral (δ : ℝ) (N : ShiftSpec.Positive)
    (mark : ℕ → Angle) (b : ℤ) (k : ℕ) :
    (∫ z, selectionTest b z ∂markedDivisorWeights δ N k mark) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ),
        ∑ q : Fin k → ↥(largePrimes δ N),
          if Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n then
            selectionTest b (fun i => (piece N (q i), mark (q i))) else 0) / (N : ℕ) := by
  classical
  rw [markedDivisorWeights, integral_finsetSum_measure]
  swap
  · intro q _
    split_ifs
    · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
    · exact integrable_zero_measure
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : Function.Injective q
  · have hh (n : ℕ) : (∀ i, (q i : ℕ) ∣ n) ↔ (∏ i, (q i : ℕ)) ∣ n :=
      (tuple_prod_dvd_iff q hq).symm
    simp only [hq, true_and, ite_true, integral_smul_measure, ENNReal.toReal_div,
      ENNReal.toReal_natCast, Complex.real_smul, hh]
    rw [integral_dirac' _ _ (continuous_selectionTest b k).measurable.stronglyMeasurable,
      ← Finset.sum_filter, Finset.sum_const, prefix_multiples]
    push_cast
    ring
  · simp [hq]

private theorem primeOrder_pointwise (δ : ℝ) (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N)
    (mark : ℕ → Angle) (b : ℤ) (k : ℕ) :
    (∑ q : Fin k → ↥(largePrimes δ N),
      if Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n then
        selectionTest b (fun i => (piece N (q i), mark (q i))) else 0) =
      ∑ e : Fin k ↪ ↥(n.primeFactors.filter (fun p => δ < piece N p)),
        ∏ i, (character b (mark (e i)) - 1) := by
  classical
  let P := largePrimes δ N
  let s := n.primeFactors.filter (fun p => δ < piece N p)
  let U := {q : Fin k → ↥P // Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n}
  have hs (p : ℕ) : p ∈ s ↔ p ∈ P ∧ p ∣ n := by
    simp [s, P, primeSet_eq δ N n hn hnN]
  let e : U ≃ (Fin k ↪ ↥s) :=
    { toFun := fun q =>
        ⟨fun i => ⟨q.1 i, (hs _).mpr ⟨(q.1 i).property, q.2.2 i⟩⟩,
          fun _ _ h => q.2.1 (Subtype.ext (congrArg (fun x : ↥s => (x : ℕ)) h))⟩
      invFun := fun q =>
        ⟨fun i => ⟨q i, ((hs _).mp (q i).property).1⟩,
          ⟨fun _ _ h => q.injective (Subtype.ext (congrArg (fun x : ↥P => (x : ℕ)) h)),
            fun i => ((hs _).mp (q i).property).2⟩⟩
      left_inv := fun q => Subtype.ext (by funext i; rfl)
      right_inv := fun q => by ext i; rfl }
  rw [← Finset.sum_filter, Finset.sum_subtype (F := (inferInstance : Fintype U)) _
    (by simp)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem primeExpansion (δ : ℝ) (hδ : 0 < δ) (N : ShiftSpec.Positive)
    (hN : 1 < (N : ℕ)) (g : ShiftSpec.Phase) (b : ℤ) :
    (∫ n, character b (primeLargeAngleSum δ N g n) ∂(ShiftSpec.uniformPrefix N : Measure ℕ)) =
      ∑ k ∈ Finset.range (⌊δ⁻¹⌋₊ + 1),
        (∫ z, selectionTest b z ∂markedDivisorWeights δ N k (fun p => principalAngle (g p))) /
          (k.factorial : ℂ) := by
  classical
  let mark (p : ℕ) := principalAngle (g p)
  rw [uniformPrefix_integral]
  simp only [primeOrder_integral]
  conv_rhs =>
    arg 2
    intro k
    rw [div_div, mul_comm ((N : ℕ) : ℂ), ← div_div, Finset.sum_div]
  rw [← Finset.sum_div, Finset.sum_comm]
  apply congrArg (fun z : ℂ => z / (N : ℕ))
  apply Finset.sum_congr rfl
  intro n hn
  have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnN := (Finset.mem_Icc.mp hn).2
  rw [primeLargeAngleSum, finiteFourierExpansion _ _ _ _ (primeSet_card δ hδ hN hnp hnN)]
  apply Finset.sum_congr rfl
  intro k _
  rw [primeOrder_pointwise δ N n hnp hnN mark b k]


open private primeSize from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData in
private theorem primeAmbientStrip (δ : ℝ) (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    ambientStrip δ (primeMarkMeasure N g) =
      markedPrimeMeasure δ N (fun p => principalAngle (g p)) := by
  classical
  let P := (Finset.range ((N : ℕ) + 1)).filter Nat.Prime
  have hP : largePrimes δ N = P.filter (fun p => δ < piece N p) := by
    ext p
    simp [ShiftLimits.BinIntensitySpec.largePrimes, P, and_assoc]
  apply Measure.ext
  intro S hS
  rw [ambientStrip, Measure.map_apply measurable_ambient hS,
    Measure.restrict_apply (hS.preimage measurable_ambient),
    markedPrimeMeasure, hP, Finset.sum_filter]
  change (NoiseDataSpec.primeMarkMeasure N g) _ = _
  unfold NoiseDataSpec.primeMarkMeasure
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ ((hS.preimage measurable_ambient).inter (measurable_markStrip δ)),
    Measure.dirac_apply' _ hS]
  rw [← Finset.sum_attach P]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < (p.val : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp p.property).2.pos
  simp only [ENNReal.ofReal_inv_of_pos hp0, ENNReal.ofReal_natCast]
  by_cases h : δ < piece N p
  · simp [h, primeSize, NoiseDataSpec.markStrip, NoiseDataSpec.sizeStrip, Set.indicator,
      show NoiseDataSpec.primePartSize N p = piece N p from rfl,
      Measure.smul_apply, Measure.dirac_apply' _ hS]
  · simp [h, primeSize, NoiseDataSpec.markStrip, NoiseDataSpec.sizeStrip, Set.indicator,
      show NoiseDataSpec.primePartSize N p = piece N p from rfl]

theorem primeLimit : primeLimitStatement := by
  intro δ hδ hδ' N g μ κ _ hm hμ hN hw b
  letI := finite_ambientStrip δ hδ hm
  have h := tendsto_finsetSum (Finset.range (⌊δ⁻¹⌋₊ + 1)) fun k _ =>
    primeOrderLimit δ hδ hδ' N g (ambientStrip δ μ)
      hN hw (ambientStrip_fst δ hδ hm) b k
  have hn : ∀ᶠ j in atTop, 1 < (N j : ℕ) :=
    (tendsto_atTop.mp hN 2).mono fun _ hj => hj
  have hu : Tendsto (fun j => ∫ n, character b (primeLargeAngleSum δ (N j) (g j) n)
      ∂(ShiftSpec.uniformPrefix (N j) : Measure ℕ)) atTop
      (𝓝 (∫ a, character b (truncatedAngleSum 1 δ a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))) := by
    rw [partitionExpansion δ hδ hδ' μ κ hm hμ b]
    exact h.congr' (hn.mono fun j hj => (primeExpansion δ hδ (N j) hj (g j) b).symm)
  have hc := hw centreTest
  simp_rw [← primeAmbientStrip δ, integral_centreTest] at hc
  have h' := hu.mul ((continuous_character b).continuousAt.tendsto.comp hc.neg)
  simpa only [centredIntegral, NoiseDataSpec.centredAngleSum, Function.comp_def] using h'

end
end ComplexShiftLimits.MarkedLarge
