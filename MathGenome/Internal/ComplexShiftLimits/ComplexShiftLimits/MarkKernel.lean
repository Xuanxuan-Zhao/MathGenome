import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionRemainder
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.WithDensity
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace ComplexShiftLimits

open ShiftLimits.ListsSpec (LengthSequence)
open ShiftLimits.StickIntensitySpec (simplexIntensity)
open private factorialMeasure factorialMeasure_eq selectedLengths measurable_selectedLengths from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity

noncomputable section

abbrev angleAtSize := @MarkKernelSpec.angleAtSize

private instance : Nonempty Angle := ⟨noisePrincipalAngle 1⟩

private abbrev sizeVolume : Measure PartSize := (volume : Measure ℝ).comap Subtype.val

private theorem embedding_size : MeasurableEmbedding ((↑) : PartSize → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioc

private instance : IsFiniteMeasure sizeVolume where
  measure_univ_lt_top := by
    rw [embedding_size.comap_apply, Set.image_univ, Subtype.range_coe]
    simp

private def sizeWeight (x : PartSize) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)
private def invSizeWeight (x : PartSize) : ℝ≥0∞ := ENNReal.ofReal ((x : ℝ)⁻¹)

private theorem measurable_sizeWeight : Measurable sizeWeight := by
  unfold sizeWeight
  fun_prop

private theorem measurable_invSizeWeight : Measurable invSizeWeight := by
  unfold invSizeWeight
  fun_prop

private theorem sizeWeight_mul_inv (x : PartSize) : sizeWeight x * invSizeWeight x = 1 := by
  rw [sizeWeight, invSizeWeight, ← ENNReal.ofReal_mul x.property.1.le,
    mul_inv_cancel₀ x.property.1.ne']
  simp

private instance : SigmaFinite sizeIntensity :=
  SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top

private theorem reweight_sizeIntensity :
    sizeIntensity.withDensity sizeWeight = sizeVolume := by
  change (sizeVolume.withDensity invSizeWeight).withDensity sizeWeight = _
  rw [← withDensity_mul sizeVolume measurable_invSizeWeight measurable_sizeWeight,
    show invSizeWeight * sizeWeight = 1 by
      funext x
      exact (mul_comm _ _).trans (sizeWeight_mul_inv x),
    withDensity_one]

private theorem map_fst_withDensity {μ : Measure MarkedPart} {f : PartSize → ℝ≥0∞}
    (hf : Measurable f) :
    (μ.withDensity (f ∘ Prod.fst)).map Prod.fst = (μ.map Prod.fst).withDensity f := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg measurable_fst]
  change (∫⁻ a, (g ∘ Prod.fst) a ∂μ.withDensity (f ∘ Prod.fst)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_fst) (hg.comp measurable_fst),
    lintegral_withDensity_eq_lintegral_mul _ hf hg, lintegral_map (hf.mul hg) measurable_fst]
  rfl

private theorem restrict_compProd_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} [SFinite ν] (κ : Kernel X Y) [IsMarkovKernel κ] {A : Set X} (hA : MeasurableSet A) :
    (ν ⊗ₘ κ).restrict (Prod.fst ⁻¹' A) = ν.restrict A ⊗ₘ κ := by
  rw [← withDensity_indicator_one (hA.preimage measurable_fst), ← withDensity_indicator_one hA]
  have h : Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hA
  rw [Measure.withDensity_compProd h]
  congr 1

theorem noiseDisintegration : MarkKernelSpec.disintegrationStatement := by
  intro μ hμ
  let ν := μ.withDensity (sizeWeight ∘ Prod.fst)
  have hν : ν.map Prod.fst = sizeVolume := by
    dsimp only [ν]
    rw [map_fst_withDensity measurable_sizeWeight, hμ, reweight_sizeIntensity]
  let : IsFiniteMeasure ν := ⟨by
    have h := congrArg (fun m : Measure PartSize => m univ) hν
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    simpa only [h] using (measure_lt_top sizeVolume univ)⟩
  let κ := ν.condKernel
  have hκ : sizeVolume ⊗ₘ κ = ν := by
    rw [← hν]
    exact ν.disintegrate κ
  have hglob : sizeIntensity ⊗ₘ κ = μ := by
    change sizeVolume.withDensity invSizeWeight ⊗ₘ κ = μ
    rw [Measure.withDensity_compProd measurable_invSizeWeight, hκ]
    change (μ.withDensity (sizeWeight ∘ Prod.fst)).withDensity (invSizeWeight ∘ Prod.fst) = μ
    rw [← withDensity_mul μ (measurable_sizeWeight.comp measurable_fst)
        (measurable_invSizeWeight.comp measurable_fst),
      show (sizeWeight ∘ Prod.fst) * (invSizeWeight ∘ (Prod.fst : MarkedPart → PartSize)) = 1 by
        funext x
        exact sizeWeight_mul_inv x.1,
      withDensity_one]
  refine ⟨κ, inferInstance, hglob.symm, ?_⟩
  intro δ _
  rw [← hglob]
  exact restrict_compProd_fst κ (measurableSet_lt measurable_const measurable_subtype_coe)

private theorem finite_sizeStrip {δ : ℝ} (hδ : 0 < δ) :
    IsFiniteMeasure (sizeIntensity.restrict (sizeStrip δ)) := by
  constructor
  have hstrip : MeasurableSet (sizeStrip δ) :=
    measurableSet_lt measurable_const measurable_subtype_coe
  rw [Measure.restrict_apply_univ, show sizeIntensity = sizeVolume.withDensity invSizeWeight by rfl,
    withDensity_apply _ hstrip]
  calc
    _ ≤ ∫⁻ _ in sizeStrip δ, ENNReal.ofReal δ⁻¹ ∂sizeVolume := by
      apply setLIntegral_mono measurable_const
      intro x hx
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ hx.le)
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem noiseDisintegrationUnique : MarkKernelSpec.uniquenessStatement := by
  intro μ κ η _ _ hκ hη
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hUnion : (⋃ n, sizeStrip (δ n)) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ((x : ℝ)⁻¹)
    refine ⟨n, ?_⟩
    change 1 / ((n : ℝ) + 1) < (x : ℝ)
    apply (div_lt_iff₀ (by positivity)).2
    calc
      1 = (x : ℝ) * (x : ℝ)⁻¹ := (mul_inv_cancel₀ x.property.1.ne').symm
      _ < (x : ℝ) * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left (by linarith) x.property.1
  change κ =ᵐ[sizeIntensity] η
  rw [← Measure.restrict_univ (μ := sizeIntensity), ← hUnion, ae_eq_restrict_iUnion_iff]
  intro n
  let ξ := sizeIntensity.restrict (sizeStrip (δ n))
  let : IsFiniteMeasure ξ := finite_sizeStrip (hδ n)
  let ρ := ξ ⊗ₘ κ
  have he : ρ = ξ ⊗ₘ η := (hκ _ (hδ n)).symm.trans (hη _ (hδ n))
  have hf : ρ.fst = ξ := Measure.fst_compProd ξ κ
  have h₁ : κ =ᵐ[ρ.fst] ρ.condKernel :=
    eq_condKernel_of_measure_eq_compProd κ (by rw [hf])
  have h₂ : η =ᵐ[ρ.fst] ρ.condKernel :=
    eq_condKernel_of_measure_eq_compProd η (by rw [hf]; exact he)
  rw [hf] at h₁ h₂
  exact h₁.trans h₂.symm

private theorem angleAtSize_apply (κ : Kernel PartSize Angle) (x : ℝ) :
    angleAtSize κ x =
      if h : x ∈ Ioc (0 : ℝ) 1 then κ ⟨x, h⟩ else Measure.dirac (noisePrincipalAngle 1) := by
  simp only [angleAtSize, MarkKernelSpec.angleAtSize, Kernel.piecewise_apply, Kernel.comap_apply,
    Kernel.const_apply]
  split_ifs <;> rfl

private theorem partitionMarkKernel_eq (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (a : LengthSequence) :
    partitionMarkKernel s κ a = Measure.infinitePi (fun i => angleAtSize κ (s * a i)) := by
  rw [partitionMarkKernelApply]
  simp_rw [angleAtSize_apply]

theorem selectedMarkLaw : MarkKernelSpec.selectedMarkLawStatement := by
  intro s κ _ a k e
  rw [partitionMarkKernel_eq]
  exact Measure.map_infinitePi_infinitePi_of_inj e.injective

theorem splitMarkLaw : MarkKernelSpec.splitMarkLawStatement := by
  intro s κ _ a k e r hd
  let P := partitionMarkKernel s κ a
  have hi : iIndepFun (fun (i : ℕ) (y : ℕ → Angle) => y i) P := by
    dsimp [P]
    rw [partitionMarkKernel_eq]
    exact iIndepFun_infinitePi (X := fun _ y => y) (by fun_prop)
  have hm (i : ℕ) : Measurable (fun y : ℕ → Angle => y i) := measurable_pi_apply i
  have h := hi.indepFun_set (range e) (range r) hd hm
  have he : Measurable (fun y : range e → Angle => fun i => y ⟨e i, mem_range_self i⟩) := by
    fun_prop
  have hr : Measurable (fun y : range r → Angle => fun i => y ⟨r i, mem_range_self i⟩) := by
    fun_prop
  have hind : (fun y : ℕ → Angle => fun i => y (e i)) ⟂ᵢ[P]
      (fun y : ℕ → Angle => fun i => y (r i)) := h.comp he hr
  rw [hind.map_prod_eq_prod_map_map
    ((measurable_pi_iff.mpr fun i => hm (e i)).aemeasurable)
    ((measurable_pi_iff.mpr fun i => hm (r i)).aemeasurable)]
  change ((partitionMarkKernel s κ a).map (fun y i => y (e i))).prod
    ((partitionMarkKernel s κ a).map (fun y i => y (r i))) = _
  rw [selectedMarkLaw]
  congr 1
  dsimp [P]
  rw [partitionMarkKernel_eq]
  exact Measure.map_infinitePi_infinitePi_of_inj r.injective

private def selectedAnglesKernel {k : ℕ} (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    Kernel (Fin k → ℝ) (Fin k → Angle) where
  toFun x := Measure.infinitePi (fun i => angleAtSize κ (s * x i))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ => Measurable (fun x : Fin k → ℝ => Measure.infinitePi
        (fun i : Fin k => angleAtSize κ (s * x i)) A))
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
      (by simp) ?_ ?_ ?_
    · rintro _ ⟨I, t, ht, rfl⟩
      have hm i : MeasurableSet (t i) := ht i (mem_univ i)
      simp_rw [Measure.infinitePi_pi _ (fun i _ => hm i)]
      exact I.measurable_fun_prod fun i _ => ((angleAtSize κ).measurable_coe (hm i)).comp
        (measurable_const.mul (measurable_pi_apply i))
    · intro t ht h
      simpa [measure_compl ht (measure_ne_top _ _)] using Measurable.const_sub h 1
    · intro f hd hm h
      simpa [measure_iUnion hd hm] using Measurable.tsum h

private instance {k : ℕ} (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    IsMarkovKernel (selectedAnglesKernel (k := k) s κ) := ⟨fun _ => inferInstanceAs
      (IsProbabilityMeasure (Measure.infinitePi _))⟩

theorem markedFactorialRemainder : MarkKernelSpec.markedFactorialRemainderStatement := by
  intro s κ _ k _ _ hk F hF
  let G (p : (Fin k → ℝ) × LengthSequence) :=
    ∫⁻ y, ∫⁻ z, F (((fun i => s * p.1 i), y), (s • p.2, z))
      ∂partitionMarkKernel s κ p.2 ∂selectedAnglesKernel s κ p.1
  have hG : Measurable G := by
    let K : Kernel ((Fin k → ℝ) × LengthSequence) (Fin k → Angle) :=
      (selectedAnglesKernel (k := k) s κ).comap Prod.fst measurable_fst
    let L : Kernel (((Fin k → ℝ) × LengthSequence) × (Fin k → Angle)) (ℕ → Angle) :=
      (partitionMarkKernel s κ).comap (fun q => q.1.2) (by fun_prop)
    have htest : Measurable (fun q : (((Fin k → ℝ) × LengthSequence) × (Fin k → Angle)) ×
        (ℕ → Angle) => F (((fun i => s * q.1.1.1 i), q.1.2), (s • q.1.1.2, q.2))) :=
      hF.comp (by fun_prop)
    exact (htest.lintegral_kernel_prod_right' (κ := L)).lintegral_kernel_prod_right' (κ := K)
  convert poissonDirichletOneFactorialRemainder k hk G hG using 1
  · rfl
  apply lintegral_congr fun x => lintegral_congr fun a => ?_
  apply lintegral_congr fun y => ?_
  simp only [smul_smul]
  congr 1
  rw [partitionMarkKernel_eq, partitionMarkKernel_eq]
  congr 1
  funext i
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem partCoordinate_ac_volume (i : ℕ) :
    (NoiseSpec.poissonDirichletOne : Measure LengthSequence).map (fun a => a i) ≪ volume := by
  let e : Fin 1 ↪ ℕ := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let ev : (Fin 1 → ℝ) → ℝ := fun x => x default
  have hm : Measurable ev := measurable_pi_apply _
  have h1 : (NoiseSpec.poissonDirichletOne : Measure LengthSequence).map (selectedLengths e) ≤
      factorialMeasure 1 := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [factorialMeasure, Measure.sum_apply _ hA]
    exact ENNReal.le_tsum (f := fun j =>
      ((NoiseSpec.poissonDirichletOne : Measure LengthSequence).map (selectedLengths j)) A) e
  have h2 : factorialMeasure 1 ≪ volume := by
    rw [factorialMeasure_eq (by decide : 0 < 1)]
    exact withDensity_absolutelyContinuous _ _
  have h3 := (h1.absolutelyContinuous.trans h2).map hm
  rw [Measure.map_map hm (measurable_selectedLengths e)] at h3
  have he : (volume : Measure (Fin 1 → ℝ)).map ev = volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).map_eq
  rwa [he] at h3

theorem scaledPartCoordinateAC : MarkKernelSpec.scaledCoordinateACStatement := by
  intro s i hs hs₁
  let PD := (NoiseSpec.poissonDirichletOne : Measure LengthSequence)
  let f : LengthSequence → ℝ := fun a => s * a i
  have hm : Measurable f := measurable_const.mul (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have h : PD.map f ≪ (volume : Measure ℝ) := by
    have h := (partCoordinate_ac_volume i).map (measurable_const_mul s)
    rw [Measure.map_map (measurable_const_mul s)
      (lp.lipschitzWith_one_eval 1 i).continuous.measurable, Real.map_volume_mul_left hs.ne'] at h
    exact h.trans Measure.smul_absolutelyContinuous
  have hsupp : ∀ᵐ a ∂PD, f a ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [poissonDirichletOneParts] with a ha
    exact ⟨mul_pos hs (ha.1 i).1, (mul_le_mul_of_nonneg_left (ha.1 i).2 hs.le).trans (by simpa using hs₁)⟩
  have hres : PD.map f ≪ (volume : Measure ℝ).restrict (Ioc 0 1) := by
    have hp := (ae_map_iff hm.aemeasurable measurableSet_Ioc).mpr hsupp
    rw [← Measure.restrict_eq_self_of_ae_mem hp]
    exact h.restrict _
  have hbase : sizeVolume ≪ sizeIntensity := by
    rw [← reweight_sizeIntensity]
    exact withDensity_absolutelyContinuous _ _
  rw [← map_comap_subtype_coe measurableSet_Ioc] at hres
  exact hres.trans (hbase.map embedding_size.measurable)

theorem markedPartitionLaw_congr : MarkKernelSpec.versionIndependenceStatement := by
  intro s κ η _ _ hs hs₁ h
  apply ProbabilityMeasure.toMeasure_injective
  change (_ ⊗ₘ partitionMarkKernel s κ : Measure MarkedPartition) =
    _ ⊗ₘ partitionMarkKernel s η
  apply Measure.compProd_congr
  rcases hs.eq_or_lt with hs₀ | hs₀
  · subst s
    exact ae_of_all _ fun a => by
      simp [partitionMarkKernel_eq, angleAtSize_apply]
  have he : angleAtSize κ =ᵐ[sizeIntensity.map ((↑) : PartSize → ℝ)] angleAtSize η := by
    apply (embedding_size.ae_map_iff).mpr
    filter_upwards [h] with x hx
    simp [angleAtSize_apply, x.property, hx]
  have hall (i : ℕ) : ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence),
      angleAtSize κ (s * a i) = angleAtSize η (s * a i) :=
    ae_eq_comp (measurable_const.mul (lp.lipschitzWith_one_eval 1 i).continuous.measurable).aemeasurable
      (scaledPartCoordinateAC s i hs₀ hs₁ he)
  filter_upwards [ae_all_iff.2 hall] with a ha
  rw [partitionMarkKernel_eq, partitionMarkKernel_eq]
  exact congrArg Measure.infinitePi (funext ha)

open private zeroSelected zeroSelected_memℓp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionRemainder
open ShiftLimits.ListsSpec (rankedLengths)

theorem rankedResidualMarkLaw : MarkKernelSpec.rankedResidualMarkLawStatement := by
  intro s κ _ k
  filter_upwards [poissonDirichletOneParts] with a ha
  intro e
  let b := zeroSelected e a
  have hb : Memℓp b 1 := zeroSelected_memℓp e a
  have hnonneg (j : ℕ) : 0 ≤ b j := by
    by_cases hj : j ∈ range e
    · simp [b, zeroSelected, hj]
    · simpa [b, zeroSelected, hj] using (ha.1 j).1.le
  have hpos (j : ℕ) : 0 < b j ↔ j ∉ range e := by
    by_cases hj : j ∈ range e <;> simp [b, zeroSelected, hj, (ha.1 j).1]
  obtain ⟨σ, hσ⟩ := ShiftLimits.rankedLengths_positive_equiv hb hnonneg
  have hInf : Infinite {j // 0 < b j} := by
    apply infinite_coe_iff.mpr
    exact (finite_range e).infinite_compl.mono (fun j hj => (hpos j).mpr hj)
  have hRankPos (j : ℕ) : 0 < rankedLengths b j := by
    by_contra! hj
    have hlt (i : {i : ℕ // 0 < rankedLengths b i}) : i.val < j := by
      by_contra! hji
      exact i.property.not_ge ((ShiftLimits.rankedLengths_antitone hb hnonneg hji).trans hj)
    let f (i : {i : ℕ // 0 < rankedLengths b i}) : Fin j := ⟨i, hlt i⟩
    let : Finite {i : ℕ // 0 < rankedLengths b i} :=
      Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg Fin.val h))
    let : Finite {j // 0 < b j} := Finite.of_injective σ.symm σ.symm.injective
    exact _root_.not_finite {j : ℕ // 0 < b j}
  let r : ℕ ↪ ℕ :=
    ⟨fun j => (σ ⟨j, hRankPos j⟩).val, fun _ _ h =>
      congrArg Subtype.val (σ.injective (Subtype.ext h))⟩
  have hrange : range r = (range e)ᶜ := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      exact (hpos _).mp (σ ⟨i, hRankPos i⟩).property
    · intro hj
      let p : {j // 0 < b j} := ⟨j, (hpos _).mpr hj⟩
      exact ⟨(σ.symm p).val, congrArg Subtype.val (σ.apply_symm_apply p)⟩
  have hlength (j : ℕ) : remainingLengths e a j = a (r j) := by
    change rankedLengths b j = a (r j)
    have hc : r j ∉ range e := (hpos _).mp (σ ⟨j, hRankPos j⟩).property
    calc
      _ = b (r j) := hσ ⟨j, hRankPos j⟩
      _ = _ := by simp [b, zeroSelected, hc]
  refine ⟨r, hrange, hlength, ?_⟩
  rw [splitMarkLaw s κ a k e r (by rw [hrange]; exact disjoint_compl_right),
    partitionMarkKernel_eq]
  simp_rw [hlength]

theorem markedFactorial : MarkKernelSpec.markedFactorialStatement := by
  intro s κ _ k hs hs₁ hk F hF
  let H (p : MarkKernelSpec.MarkedSelection k × MarkedPartition) := F p.1
  have h := markedFactorialRemainder s κ k hs hs₁ hk H (hF.comp measurable_fst)
  simp only [H, lintegral_const, measure_univ, mul_one] at h
  rw [← h]
  have hm (i : ℕ) : Measurable (fun a : LengthSequence => a i) :=
    (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hf (e : Fin k ↪ ℕ) :
      Measurable (fun p : MarkedPartition => F ((fun i => s * p.1 (e i)), fun i => p.2 (e i))) :=
    hF.comp ((measurable_pi_iff.mpr fun i =>
      measurable_const.mul ((hm (e i)).comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply (e i)).comp measurable_snd))
  change (∫⁻ p, _ ∂((NoiseSpec.poissonDirichletOne : Measure LengthSequence) ⊗ₘ
    partitionMarkKernel s κ)) = _
  rw [Measure.lintegral_compProd (Measurable.tsum hf)]
  apply lintegral_congr
  intro a
  let g (e : Fin k ↪ ℕ) (y : ℕ → Angle) := F ((fun i => s * a (e i)), fun i => y (e i))
  change (∫⁻ y, ∑' e, g e y ∂partitionMarkKernel s κ a) = _
  rw [lintegral_tsum (f := g) (fun e => ((hf e).comp (measurable_prodMk_left (x := a))).aemeasurable)]
  apply tsum_congr
  intro e
  rw [← selectedMarkLaw s κ a k e]
  have hm' : Measurable (fun (y : ℕ → Angle) (i : Fin k) => y (e i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  exact (lintegral_map (μ := partitionMarkKernel s κ a)
    (hF.comp (measurable_prodMk_left (x := fun i => s * a (e i)))) hm').symm

private theorem lintegral_fin_prod {k : ℕ} {E : Type*}
    [MeasurableSpace E] (ν : Fin k → Measure E)
    [∀ i, SigmaFinite (ν i)] (f : Fin k → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν = ∏ i, ∫⁻ x, f i x ∂ν i := by
  induction k with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
    let e : E × (Fin n → E) ≃ᵐ (Fin (n + 1) → E) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0).symm
    calc
      _ = ∫⁻ x, (∏ i, f i (e x i)) ∂((ν 0).prod (Measure.pi fun i => ν i.succ)) :=
        (measurePreserving_piFinSuccAbove ν 0).symm.lintegral_map_equiv _ e
      _ = ∫⁻ x, (f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i))
        ∂((ν 0).prod (Measure.pi fun i => ν i.succ)) := by
        apply lintegral_congr
        intro x
        dsimp only [e]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = _ := by
        rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin n → E => ∏ i, f i.succ (x i))
          (hf 0).aemeasurable
          ((Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i))).aemeasurable,
          ih (fun i => ν i.succ) (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {d : B → ℝ≥0∞}
    (hd : Measurable d) :
    (μ.withDensity (d ∘ f)).map f = (μ.map f).withDensity d := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hf]
  change (∫⁻ a, (g ∘ f) a ∂μ.withDensity (d ∘ f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hd.comp hf) (hg.comp hf),
    lintegral_withDensity_eq_lintegral_mul _ hd hg, lintegral_map (hd.mul hg) hf]
  rfl

private def realSizeDensity : ℝ → ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal x⁻¹)

private theorem measurable_realSizeDensity : Measurable realSizeDensity :=
  (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹)).indicator measurableSet_Ioc

private theorem map_sizeIntensity :
    sizeIntensity.map ((↑) : PartSize → ℝ) = volume.withDensity realSizeDensity := by
  change (sizeVolume.withDensity ((fun x : ℝ => ENNReal.ofReal x⁻¹) ∘ Subtype.val)).map
    Subtype.val = _
  rw [map_density _ embedding_size.measurable (by fun_prop),
    map_comap_subtype_coe measurableSet_Ioc, ← withDensity_indicator measurableSet_Ioc]
  rfl

private theorem pi_density (k : ℕ) (d : ℝ → ℝ≥0∞) (hd : Measurable d)
    [SigmaFinite ((volume : Measure ℝ).withDensity d)] :
    (Measure.pi fun _ : Fin k => volume.withDensity d) =
      (volume : Measure (Fin k → ℝ)).withDensity (fun x => ∏ i, d (x i)) := by
  apply Measure.pi_eq
  intro A hA
  have hA' (i : Fin k) : MeasurableSet (A i) := hA i
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA'), ← lintegral_indicator (MeasurableSet.univ_pi hA')]
  have heq : (univ.pi A).indicator (fun x => ∏ i, d (x i)) =
      fun x => ∏ i, (A i).indicator d (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ A i
    · simp [hx]
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      rw [indicator_of_notMem (by simpa [mem_univ_pi] using hx),
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
  rw [heq, MeasureTheory.volume_pi, lintegral_fin_prod
    (fun _ => volume) _ (fun i => hd.indicator (hA' i))]
  simp_rw [lintegral_indicator (hA' _), ← withDensity_apply _ (hA' _)]

private theorem pi_sizeIntensity_simplex (k : ℕ) :
    ((Measure.pi fun _ : Fin k => sizeIntensity).map (fun x i => ((x i : PartSize) : ℝ))).restrict
      {x : Fin k → ℝ | (∑ i, x i) < 1} = simplexIntensity 0 k := by
  have hsimp : MeasurableSet {x : Fin k → ℝ | (∑ i, x i) < 1} :=
    measurableSet_lt (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i) measurable_const
  let : SigmaFinite ((volume : Measure ℝ).withDensity realSizeDensity) := by
    apply SigmaFinite.withDensity_of_ne_top'
    intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [realSizeDensity, hx]
  let : SigmaFinite (sizeIntensity.map ((↑) : PartSize → ℝ)) := by
    rw [map_sizeIntensity]
    infer_instance
  rw [Measure.pi_map_pi (fun _ : Fin k => embedding_size.measurable.aemeasurable)]
  simp_rw [map_sizeIntensity]
  rw [pi_density k _ measurable_realSizeDensity, restrict_withDensity hsimp, ← withDensity_indicator hsimp, simplexIntensity]
  congr 1
  funext x
  by_cases ht : (∑ i, x i) < 1
  · by_cases hpos : ∀ i, 0 < x i
    · have hle (i : Fin k) : x i ≤ 1 :=
        (Finset.single_le_sum (f := x) (fun j _ => (hpos j).le) (Finset.mem_univ i)).trans ht.le
      simp [ht, hpos, hle, realSizeDensity, ENNReal.ofReal_inv_of_pos]
    · obtain ⟨i, hi⟩ := not_forall.mp hpos
      have hzero : realSizeDensity (x i) = 0 := indicator_of_notMem (fun hx => hi hx.1) _
      have hz : ∏ j, realSizeDensity (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [ht, hpos, hz]
  · simp [ht]

private theorem finite_product_marks {k : ℕ} (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    (Measure.pi fun _ : Fin k => sizeIntensity ⊗ₘ κ) =
      ((Measure.pi fun _ : Fin k => sizeIntensity) ⊗ₘ
        (selectedAnglesKernel (k := k) 1 κ).comap
          (fun (x : Fin k → PartSize) i => (x i : ℝ)) (by fun_prop)).map
        (fun p i => (p.1 i, p.2 i)) := by
  let : SigmaFinite (sizeIntensity ⊗ₘ κ) := by
    change SigmaFinite (sizeVolume.withDensity invSizeWeight ⊗ₘ κ)
    rw [Measure.withDensity_compProd measurable_invSizeWeight]
    exact SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  apply Measure.pi_eq
  intro A hA
  have hA' (i : Fin k) : MeasurableSet (A i) := hA i
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hA'), Measure.compProd_apply]
  · have heq (x : Fin k → PartSize) :
        (fun y : Fin k → Angle => fun i => (x i, y i)) ⁻¹' (univ.pi A) =
          univ.pi (fun i => Prod.mk (x i) ⁻¹' A i) := by
        ext y
        simp
    change (∫⁻ x : Fin k → PartSize,
      (Measure.infinitePi (fun i => angleAtSize κ (1 * (x i : ℝ))))
        ((fun y : Fin k → Angle => fun i => (x i, y i)) ⁻¹' (univ.pi A)) ∂_) = _
    simp_rw [heq, one_mul]
    have hae (x : PartSize) : angleAtSize κ x = κ x := by simp [angleAtSize_apply, x.property]
    simp_rw [hae]
    simp_rw [Measure.infinitePi_eq_pi, Measure.pi_pi]
    rw [lintegral_fin_prod _ _ (fun i => Kernel.measurable_kernel_prodMk_left (hA' i))]
    simp_rw [Measure.compProd_apply (hA' _)]
  · exact (MeasurableSet.univ_pi hA').preimage (by fun_prop)

private theorem productMarks_integral (μ : Measure MarkedPart) (κ : Kernel PartSize Angle)
    [IsMarkovKernel κ] (hμ : μ = sizeIntensity ⊗ₘ κ) (k : ℕ)
    (A : Set (Fin k → ℝ)) (hA : MeasurableSet A)
    (F : MarkKernelSpec.MarkedSelection k → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in A, ∫⁻ y, F (x, y) ∂Measure.infinitePi (fun i => angleAtSize κ (x i))
      ∂(Measure.pi fun _ : Fin k => sizeIntensity).map (fun x i => ((x i : PartSize) : ℝ))) =
    ∫⁻ u in {u : Fin k → MarkedPart | (fun i => ((u i).1 : ℝ)) ∈ A},
      F ((fun i => ((u i).1 : ℝ)), fun i => (u i).2) ∂Measure.pi (fun _ => μ) := by
  let c (x : Fin k → PartSize) : Fin k → ℝ := fun i => x i
  let K := selectedAnglesKernel (k := k) 1 κ
  have hc : Measurable c := measurable_pi_iff.mpr fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hF' : Measurable (fun x => ∫⁻ y, F (x, y) ∂K x) :=
    hF.lintegral_kernel_prod_right'
  have hK (x : Fin k → ℝ) : K x = Measure.infinitePi (fun i => angleAtSize κ (x i)) := by
    change Measure.infinitePi (fun i => angleAtSize κ (1 * x i)) = _
    simp
  let D : Set (Fin k → MarkedPart) := {u | (fun i => ((u i).1 : ℝ)) ∈ A}
  let b (p : (Fin k → PartSize) × (Fin k → Angle)) : Fin k → MarkedPart :=
    fun i => (p.1 i, p.2 i)
  let f (u : Fin k → MarkedPart) := F ((fun i => ((u i).1 : ℝ)), fun i => (u i).2)
  have hb : Measurable b := by unfold b; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hD : MeasurableSet D := hA.preimage (by fun_prop)
  simp_rw [← hK]
  change (∫⁻ x in A, ∫⁻ y, F (x, y) ∂K x
    ∂(Measure.pi fun _ : Fin k => sizeIntensity).map c) = ∫⁻ u in D, f u ∂Measure.pi (fun _ => μ)
  rw [setLIntegral_map hA hF' hc, hμ, finite_product_marks κ,
    setLIntegral_map hD hf hb]
  change _ = ∫⁻ p, f (b p) ∂(((Measure.pi fun _ : Fin k => sizeIntensity) ⊗ₘ
    K.comap c hc).restrict (Prod.fst ⁻¹' (c ⁻¹' A)))
  rw [restrict_compProd_fst _ (hA.preimage hc)]
  change _ = ∫⁻ p, (f ∘ b) p ∂((Measure.pi fun _ : Fin k => sizeIntensity).restrict
    (c ⁻¹' A) ⊗ₘ K.comap c hc)
  rw [Measure.lintegral_compProd (hf.comp hb)]
  rfl

theorem markedProductIntensity : MarkKernelSpec.markedProductIntensityStatement := by
  intro μ κ _ hμ k F hF
  rw [← pi_sizeIntensity_simplex k]
  exact productMarks_integral μ κ hμ k _ (measurableSet_lt
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i) measurable_const) F hF

private def boundedSizeDensity (s : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioc (0 : ℝ) s).indicator (fun x => ENNReal.ofReal x⁻¹)

private theorem measurable_boundedSizeDensity (s : ℝ) : Measurable (boundedSizeDensity s) :=
  (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹)).indicator measurableSet_Ioc

private instance (s : ℝ) : SigmaFinite ((volume : Measure ℝ).withDensity (boundedSizeDensity s)) :=
  SigmaFinite.withDensity_of_ne_top' fun x => by
    by_cases hx : x ∈ Ioc (0 : ℝ) s <;> simp [boundedSizeDensity, hx]

private theorem map_scaled_sizeIntensity {s : ℝ} (hs : 0 < s) :
    sizeIntensity.map (fun x : PartSize => s * (x : ℝ)) =
      volume.withDensity (boundedSizeDensity s) := by
  change sizeIntensity.map ((s * ·) ∘ ((↑) : PartSize → ℝ)) = _
  rw [← Measure.map_map (measurable_const_mul s) embedding_size.measurable, map_sizeIntensity]
  let d : ℝ → ℝ≥0∞ := ENNReal.ofReal s • boundedSizeDensity s
  have hd : Measurable d := (measurable_boundedSizeDensity s).const_mul _
  have hcomp : d ∘ (s * ·) = realSizeDensity := by
    funext x
    have he : s * x ∈ Ioc (0 : ℝ) s ↔ x ∈ Ioc (0 : ℝ) 1 := by
      change (0 < s * x ∧ s * x ≤ s) ↔ (0 < x ∧ x ≤ 1)
      simpa using and_congr (mul_lt_mul_iff_right₀ hs : s * 0 < s * x ↔ 0 < x)
        (mul_le_mul_iff_right₀ hs : s * x ≤ s * 1 ↔ x ≤ 1)
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · simp only [Function.comp_apply, d, Pi.smul_apply, smul_eq_mul, boundedSizeDensity,
        realSizeDensity, indicator_of_mem (he.mpr hx), indicator_of_mem hx]
      rw [← ENNReal.ofReal_mul hs.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · simp [d, boundedSizeDensity, realSizeDensity, hx, he]
  rw [← hcomp, map_density _ (measurable_const_mul s) hd,
    Real.map_volume_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs),
    withDensity_smul_measure, ← withDensity_smul _ hd]
  congr 1
  funext x
  simp only [d, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

private theorem scaled_simplexIntensity (k : ℕ) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    (simplexIntensity 0 k).map (fun x i => s * x i) =
      ((Measure.pi fun _ : Fin k => sizeIntensity).map (fun x i => ((x i : PartSize) : ℝ))).restrict
        {x : Fin k → ℝ | (∑ i, x i) < s} := by
  let A : Set (Fin k → ℝ) := {x | (∑ i, x i) < s}
  let g (x : Fin k → ℝ) : Fin k → ℝ := fun i => s * x i
  have hg : Measurable g := by unfold g; fun_prop
  have hA : MeasurableSet A :=
    measurableSet_lt (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i) measurable_const
  have hpre : g ⁻¹' A = {x : Fin k → ℝ | (∑ i, x i) < 1} := by
    ext x
    change (∑ i, s * x i) < s ↔ (∑ i, x i) < 1
    rw [← Finset.mul_sum]
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ hs : s * (∑ i, x i) < s * 1 ↔ _)
  have hm : Measurable (fun (x : Fin k → PartSize) i => ((x i : PartSize) : ℝ)) :=
    measurable_pi_iff.mpr fun _ => measurable_subtype_coe.comp (measurable_pi_apply _)
  rw [← pi_sizeIntensity_simplex k, ← hpre, ← Measure.restrict_map hg hA, Measure.map_map hg hm]
  change ((Measure.pi fun _ : Fin k => sizeIntensity).map
    (fun x i => s * ((x i : PartSize) : ℝ))).restrict A = _
  let : SigmaFinite (sizeIntensity.map (fun x : PartSize => s * (x : ℝ))) := by
    rw [map_scaled_sizeIntensity hs]
    infer_instance
  let : SigmaFinite (sizeIntensity.map ((↑) : PartSize → ℝ)) := by
    simpa only [one_mul] using (show SigmaFinite
      (sizeIntensity.map (fun x : PartSize => 1 * (x : ℝ))) from by
        rw [map_scaled_sizeIntensity one_pos]
        infer_instance)
  have hm' : Measurable (fun x : PartSize => s * (x : ℝ)) :=
    (measurable_const_mul s).comp measurable_subtype_coe
  rw [Measure.pi_map_pi (fun _ : Fin k => hm'.aemeasurable),
    Measure.pi_map_pi (fun _ : Fin k => measurable_subtype_coe.aemeasurable)]
  simp_rw [map_scaled_sizeIntensity hs, map_sizeIntensity]
  change _ = (Measure.pi fun _ : Fin k => volume.withDensity (boundedSizeDensity 1)).restrict A
  rw [pi_density _ _ (measurable_boundedSizeDensity s),
    pi_density _ _ (measurable_boundedSizeDensity 1)]
  simp_rw [restrict_withDensity hA, ← withDensity_indicator hA]
  congr 1
  funext x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    by_cases hp : ∀ i, 0 < x i
    · apply Finset.prod_congr rfl
      intro i _
      have hi : x i ≤ s := (Finset.single_le_sum (f := x)
        (fun j _ => (hp j).le) (Finset.mem_univ i)).trans (le_of_lt (show ∑ i, x i < s from hx))
      simp [boundedSizeDensity, hp i, hi, hi.trans hs₁]
    · obtain ⟨i, hi⟩ := not_forall.mp hp
      have hz (t : ℝ) : ∏ j, boundedSizeDensity t (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (fun h => hi h.1) _)
      rw [hz, hz]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

theorem scaledMarkedProductIntensity : MarkKernelSpec.scaledMarkedProductIntensityStatement := by
  intro μ κ _ hμ s k hs hs₁ F hF
  let K := selectedAnglesKernel (k := k) 1 κ
  let G (x : Fin k → ℝ) := ∫⁻ y, F (x, y) ∂K x
  have hG : Measurable G := hF.lintegral_kernel_prod_right'
  have he (x : Fin k → ℝ) : K x = Measure.infinitePi (fun i => angleAtSize κ (x i)) := by
    change Measure.infinitePi (fun i => angleAtSize κ (1 * x i)) = _
    simp
  simp_rw [← he]
  change (∫⁻ x, G (fun i => s * x i) ∂simplexIntensity 0 k) = _
  rw [← lintegral_map hG (by fun_prop : Measurable (fun (x : Fin k → ℝ) i => s * x i)),
    scaled_simplexIntensity k hs hs₁]
  simpa only [G, he, mem_ofPred_eq] using productMarks_integral μ κ hμ k _ (measurableSet_lt
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i) measurable_const) F hF

end
end ComplexShiftLimits
