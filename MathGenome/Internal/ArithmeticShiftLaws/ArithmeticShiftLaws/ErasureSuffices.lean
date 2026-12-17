import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ErasureSuffices
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open MeasurableSpace (comap_comp)
open scoped ENNReal MeasureTheory ProbabilityTheory Topology
open ShiftLimits.ProcessSpec ShiftLimits.PastRateSpec
open ShiftLimits.EntropySpec (letterEntropyBits entropyRate symbolCoding processEntropy conditionalEntropyBits)
open ComplexShiftLimits.EntropySpec (completedField observedField remotePast
  kernelField finiteKernelProduct IsConditionalLaw)
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw)

namespace ArithmeticShiftLaws.ErasureSuffices

open ErasureSufficesSpecs
noncomputable section

open private translate measurePreserving_translate letterEntropy_map
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private conditionalEntropy_pullback stationary_map preserving_probMap probMap_comp
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private completionConditionalEntropy from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates

private theorem measurable_restrictSites {A : Type*} [MeasurableSpace A] (J : Set ℤ) :
    Measurable (restrictSites (A := A) J) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)

private theorem siteField_le {A : Type*} [MeasurableSpace A] (J : Set ℤ) :
    siteField (A := A) J ≤ MeasurableSpace.pi :=
  (measurable_restrictSites J).comap_le

private theorem measurable_site {A : Type*} [MeasurableSpace A] {J : Set ℤ} {i : ℤ}
    (hi : i ∈ J) : Measurable[siteField J] (fun x : Path A => x i) :=
  (measurable_pi_apply (⟨i, hi⟩ : J)).comp (comap_measurable (restrictSites (A := A) J))

private theorem siteField_le_iff {A : Type*} [MeasurableSpace A]
    {J : Set ℤ} {G : MeasurableSpace (Path A)} :
    siteField J ≤ G ↔ ∀ i ∈ J, Measurable[G] (fun x : Path A => x i) :=
  ⟨fun h _ hi => (measurable_site hi).mono h le_rfl,
    fun h => (measurable_pi_iff.mpr fun i : J => h i i.property).comap_le⟩

private theorem siteField_mono {A : Type*} [MeasurableSpace A] {I J : Set ℤ} (h : I ⊆ J) :
    siteField (A := A) I ≤ siteField J :=
  siteField_le_iff.mpr fun i hi => measurable_site (i := i) (h hi)

private theorem pastField_eq_sites {A : Type*} [MeasurableSpace A] :
    (pastField : MeasurableSpace (Path A)) = siteField (Iio 0) := by
  unfold pastField
  exact le_antisymm (iSup_le fun i => (measurable_site (J := Iio 0) (i := i) i.property).comap_le)
    (siteField_le_iff.mpr fun j hj => measurable_iff_comap_le.mpr
      (le_iSup (fun i : {i : ℤ // i < 0} => MeasurableSpace.comap (fun x : Path A => x i) inferInstance) ⟨j, hj⟩))

private theorem strictPast_sup_site {A : Type*} [MeasurableSpace A] (i : ℤ) :
    siteField (A := A) (Iio i) ⊔ MeasurableSpace.comap (fun x : Path A => x i) inferInstance =
      siteField (Iio (i + 1)) := by
  apply le_antisymm
  · exact sup_le (siteField_mono fun j hj => by simp only [mem_Iio] at *; omega)
      (measurable_site (show i ∈ Iio (i + 1) by simp)).comap_le
  · apply siteField_le_iff.mpr
    intro j hj
    by_cases he : j = i
    · subst j
      exact (comap_measurable _).mono le_sup_right le_rfl
    · exact (measurable_site (J := Iio i) (i := j) (by simp only [mem_Iio] at *; omega))
        |>.mono le_sup_left le_rfl

private theorem comap_translate_sites {A : Type*} [MeasurableSpace A]
    (J : Set ℤ) (i : ℤ) :
    (siteField (A := A) J).comap (translate i) =
      siteField {j | j - i ∈ J} := by
  rw [siteField, comap_comp]
  change MeasurableSpace.comap (fun (x : Path A) (j : J) => x (j + i)) inferInstance = _
  apply le_antisymm
  · let M := siteField (A := A) {j | j - i ∈ J}
    have hm : Measurable[M] (fun (x : Path A) (j : J) => x (j + i)) := by
      let : MeasurableSpace (Path A) := M
      exact measurable_pi_iff.mpr fun j => measurable_site
        (J := {j | j - i ∈ J}) (i := (j : ℤ) + i) (by
          change (j : ℤ) + i - i ∈ J
          rw [add_sub_cancel_right]
          exact j.property)
    exact hm.comap_le
  · apply siteField_le_iff.mpr
    intro j hj
    have hm : Measurable[MeasurableSpace.comap
        (fun (x : Path A) (k : J) => x (k + i)) inferInstance]
        (fun x : Path A => x ((j - i) + i)) :=
      (measurable_pi_apply (⟨j - i, hj⟩ : J)).comp
        (comap_measurable (fun x : Path A => fun k : J => x (k + i)))
    rwa [sub_add_cancel] at hm

private theorem entropy_translate {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw A) (hμ : Stationary μ)
    (J : Set ℤ) (i : ℤ) :
    conditionalEntropyBits (μ : Measure (Path A)) (siteField {j | j - i ∈ J}) (fun x => x i) =
      conditionalEntropyBits (μ : Measure (Path A)) (siteField J) (fun x => x 0) := by
  rw [← comap_translate_sites]
  have hx : (fun x : Path A => x i) = (fun x : Path A => x 0) ∘ translate i := by
    funext x
    exact congrArg x (zero_add i).symm
  rw [hx]
  exact
    conditionalEntropy_pullback (measurePreserving_translate μ hμ i)
      (siteField_le J) (measurable_pi_apply (0 : ℤ) : Measurable (fun x : Path A => x 0))

private theorem site_erasure_entropy {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw A) (hμ : Stationary μ)
    (he : ErasureEquality μ) (i : ℤ) :
    conditionalEntropyBits (μ : Measure (Path A)) (siteField (Iio i)) (fun x => x i) =
      conditionalEntropyBits (μ : Measure (Path A)) (siteField ({i}ᶜ)) (fun x => x i) := by
  have hp : {j : ℤ | j - i ∈ Iio (0 : ℤ)} = Iio i := by ext j; simp
  have hc : {j : ℤ | j - i ∈ ({0} : Set ℤ)ᶜ} = ({i} : Set ℤ)ᶜ := by
    ext j; simp [sub_eq_zero]
  rw [← hp, ← hc, entropy_translate μ hμ, entropy_translate μ hμ]
  exact he

/-- Erasing an earlier site leaves the posterior of a later letter unchanged. -/
private theorem deleteSite_entropy {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] (μ : ProcessLaw A) (hμ : Stationary μ) (he : ErasureEquality μ)
    {i j : ℤ} (hji : j < i) :
    conditionalEntropyBits (μ : Measure (Path A)) (siteField (Iio (j + 1))) (fun x => x i) =
      conditionalEntropyBits (μ : Measure (Path A)) (siteField (Iio j)) (fun x => x i) := by
  let P := (ProbabilityMeasure.toMeasure μ)
  let G := siteField (A := A) (Iio j)
  let C : Path A → A := fun x => x j
  let D : Path A → A := fun x => x i
  have hC : Measurable[MeasurableSpace.pi] C := measurable_pi_apply j
  have hD : Measurable[MeasurableSpace.pi] D := measurable_pi_apply i
  have hG : G ≤ MeasurableSpace.pi := siteField_le _
  have hGo : G ≤ siteField (A := A) ({j}ᶜ) := siteField_mono fun k hk => ne_of_lt hk
  -- By erasure equality, revealing the later letter leaves the earlier letter’s entropy unchanged.
  have hDout : MeasurableSpace.comap D inferInstance ≤ siteField (A := A) ({j}ᶜ) :=
    (measurable_site (show i ∈ ({j} : Set ℤ)ᶜ from ne_of_gt hji)).comap_le
  have hCD : conditionalEntropyBits (m := MeasurableSpace.pi) P (G ⊔ MeasurableSpace.comap D inferInstance) C =
      conditionalEntropyBits (m := MeasurableSpace.pi) P G C := by
    apply le_antisymm
    · exact ShiftLimits.conditionalEntropyDecreases (m := MeasurableSpace.pi) P le_sup_left
        (sup_le hG hD.comap_le) hC
    · calc
        _ = conditionalEntropyBits (m := MeasurableSpace.pi) P (siteField ({j}ᶜ)) C :=
          site_erasure_entropy μ hμ he j
        _ ≤ _ := ShiftLimits.conditionalEntropyDecreases (m := MeasurableSpace.pi)
          P (sup_le hGo hDout) (siteField_le _) hC
  have hswap := ShiftLimits.conditionalEntropyLossless (m := MeasurableSpace.pi) P hG (hC.prodMk hD)
    (f := Prod.swap) Prod.swap_injective.injOn
  change conditionalEntropyBits (m := MeasurableSpace.pi) P G (fun x => (D x, C x)) =
    conditionalEntropyBits (m := MeasurableSpace.pi) P G (fun x => (C x, D x)) at hswap
  rw [ShiftLimits.conditionalEntropyChainRule (m := MeasurableSpace.pi) P hG hD hC,
    ShiftLimits.conditionalEntropyChainRule (m := MeasurableSpace.pi) P hG hC hD, hCD] at hswap
  rw [← strictPast_sup_site]
  change conditionalEntropyBits (m := MeasurableSpace.pi) P (G ⊔ MeasurableSpace.comap C inferInstance) D = conditionalEntropyBits (m := MeasurableSpace.pi) P G D
  linarith

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] [Nonempty A]

private def siteLaw (μ : ProcessLaw A) (J : Set ℤ) (i : ℤ) (x : Path A) :
    ProbabilityMeasure A :=
  ⟨condDistrib (fun y : Path A => y i) (restrictSites J) (μ : Measure (Path A))
    (restrictSites J x), inferInstance⟩

private theorem siteLaw_measurable (μ : ProcessLaw A) (J : Set ℤ) (i : ℤ) :
    Measurable[siteField J] (siteLaw μ J i) := by
  let κ := condDistrib (fun y : Path A => y i) (restrictSites J) (μ : Measure (Path A))
  have hκ : Measurable (fun z : J → A => (⟨κ z, inferInstance⟩ : ProbabilityMeasure A)) :=
    Measurable.subtype_mk (Kernel.measurable κ)
  exact hκ.comp (comap_measurable (restrictSites (A := A) J))

private theorem siteLaw_test (μ : ProcessLaw A) (J : Set ℤ) (i : ℤ)
    (s : Set A) (hs : MeasurableSet s) (t : Set (Path A)) (ht : MeasurableSet[siteField J] t) :
    ∫⁻ x in t, (siteLaw μ J i x : Measure A) s ∂(μ : Measure (Path A)) =
      (μ : Measure (Path A)) (t ∩ (fun x : Path A => x i) ⁻¹' s) :=
  setLIntegral_condDistrib_of_measurableSet (measurable_restrictSites J)
    (measurable_pi_apply i).aemeasurable hs ht

private theorem siteLaw_condLExp (μ : ProcessLaw A) (J : Set ℤ) (i : ℤ) (s : Set A)
    (hs : MeasurableSet s) :
    (fun x => (siteLaw μ J i x : Measure A) s) =ᵐ[(μ : Measure (Path A))]
      (μ : Measure (Path A))⁻[((fun x : Path A => x i) ⁻¹' s).indicator (fun _ => 1) | siteField J] := by
  let P := (ProbabilityMeasure.toMeasure μ)
  let hJ := siteField_le (A := A) J
  let : SigmaFinite (P.trim hJ) := (isFiniteMeasure_trim hJ).toSigmaFinite
  apply ae_eq_condLExp (hm := hJ) P
  · exact (Kernel.measurable_coe _ hs).comp (comap_measurable (restrictSites (A := A) J))
  · intro t ht
    rw [siteLaw_test μ J i s hs t ht, lintegral_indicator ((measurable_pi_apply i) hs),
      setLIntegral_one, Measure.restrict_apply ((measurable_pi_apply i) hs), inter_comm]

private theorem siteLaw_eq_of_entropy (μ : ProcessLaw A) {I J : Set ℤ} (hIJ : I ⊆ J) (i : ℤ)
    (he : conditionalEntropyBits (μ : Measure (Path A)) (siteField J) (fun x => x i) =
      conditionalEntropyBits (μ : Measure (Path A)) (siteField I) (fun x => x i)) :
    siteLaw μ J i =ᵐ[(μ : Measure (Path A))] siteLaw μ I i := by
  have h := (ComplexShiftLimits.EntropyFacts.conditioningEquality (μ : Measure (Path A))
    (siteField_mono hIJ) (siteField_le J) (measurable_pi_apply i)).mp he
  have hm (a : A) := siteLaw_condLExp μ J i {a} (measurableSet_singleton a)
  have hn (a : A) := siteLaw_condLExp μ I i {a} (measurableSet_singleton a)
  filter_upwards [h, ae_all_iff.mpr hm, ae_all_iff.mpr hn] with x hx hm hn
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro a
  have : IsProbabilityMeasure ((siteLaw μ J i x : ProbabilityMeasure A) : Measure A) := inferInstance
  have : IsProbabilityMeasure ((siteLaw μ I i x : ProbabilityMeasure A) : Measure A) := inferInstance
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (siteLaw μ J i x : Measure A) _)
    (measure_ne_top (siteLaw μ I i x : Measure A) _)).mp
  exact (congrArg ENNReal.toReal (hm a)).trans
    ((congrFun hx a).trans (congrArg ENNReal.toReal (hn a)).symm)

open private completed_mono completed_idem measurable_probEval map_completion
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

omit [MeasurableSingletonClass A] [Finite A] [Nonempty A] in
private theorem comap_translate_past (i : ℤ) :
    (siteField (A := A) (Iio 0)).comap (translate i) = siteField (Iio i) := by
  rw [comap_translate_sites]
  congr 1
  ext j
  simp

private theorem pastKernel_measurable_site (μ : ProcessLaw A) (i : ℤ) :
    Measurable[siteField (Iio i)] (fun x => pastKernel μ x i) := by
  rw [← comap_translate_past]
  exact (siteLaw_measurable μ (Iio 0) 0).comp (comap_measurable (translate i))

private theorem pastKernel_measurable (μ : ProcessLaw A) : Measurable (pastKernel μ) :=
  measurable_pi_iff.mpr fun i => (pastKernel_measurable_site μ i).mono (siteField_le _) le_rfl

private theorem pastKernel_test (μ : ProcessLaw A) (hμ : Stationary μ) (i : ℤ)
    (s : Set A) (hs : MeasurableSet s) (t : Set (Path A))
    (ht : MeasurableSet[siteField (Iio i)] t) :
    ∫⁻ x in t, (pastKernel μ x i : Measure A) s ∂(μ : Measure (Path A)) =
      (μ : Measure (Path A)) (t ∩ (fun x : Path A => x i) ⁻¹' s) := by
  rw [← comap_translate_past] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  let T := translate (A := A) i
  let P := (ProbabilityMeasure.toMeasure μ)
  have hp := measurePreserving_translate μ hμ i
  have hm : Measurable (fun x => (siteLaw μ (Iio 0) 0 x : Measure A) s) :=
    measurable_probEval ((siteLaw_measurable μ (Iio 0) 0).mono (siteField_le _) le_rfl) hs
  have hx : (fun x : Path A => x i) = (fun x : Path A => x 0) ∘ T := by
    funext x
    exact congrArg x (zero_add i).symm
  change ∫⁻ x in T ⁻¹' u, (siteLaw μ (Iio 0) 0 (T x) : Measure A) s ∂P = _
  rw [hp.setLIntegral_comp_preimage (siteField_le _ u hu) hm,
    siteLaw_test μ (Iio 0) 0 s hs u hu, hx, preimage_comp, ← preimage_inter]
  exact (hp.measure_preimage
    ((siteField_le _ u hu).inter ((measurable_pi_apply (0 : ℤ)) hs)).nullMeasurableSet).symm

private theorem pastKernel_ae_siteLaw (μ : ProcessLaw A) (hμ : Stationary μ) (i : ℤ) :
    (fun x => pastKernel μ x i) =ᵐ[(μ : Measure (Path A))] siteLaw μ (Iio i) i := by
  let P := (ProbabilityMeasure.toMeasure μ)
  let G := siteField (A := A) (Iio i)
  have hG : G ≤ MeasurableSpace.pi := siteField_le _
  let : SigmaFinite (P.trim hG) := (isFiniteMeasure_trim hG).toSigmaFinite
  have hp (a : A) :
      (fun x => (pastKernel μ x i : Measure A) {a}) =ᵐ[P]
        P⁻[((fun x : Path A => x i) ⁻¹' {a}).indicator (fun _ => 1) | G] := by
    apply ae_eq_condLExp (hm := hG) P
    · exact measurable_probEval (pastKernel_measurable_site μ i) (measurableSet_singleton a)
    · intro t ht
      rw [pastKernel_test μ hμ i _ (measurableSet_singleton a) t ht,
        lintegral_indicator ((measurable_pi_apply i) (measurableSet_singleton a)),
        setLIntegral_one, Measure.restrict_apply ((measurable_pi_apply i) (measurableSet_singleton a)),
        inter_comm]
  filter_upwards [ae_all_iff.mpr hp, ae_all_iff.mpr
    (fun a : A => siteLaw_condLExp μ (Iio i) i {a} (measurableSet_singleton a))] with x hx hy
  apply Subtype.ext
  exact Measure.ext_of_singleton fun a => (hx a).trans (hy a).symm

private abbrev pastInfo (μ : ProcessLaw A) (j : ℤ) :=
  @observedField (Path A) A MeasurableSpace.pi _ (ProbabilityMeasure.toMeasure μ) id (Iio j)

private abbrev kernelInfo (μ : ProcessLaw A) :=
  @kernelField (Path A) A MeasurableSpace.pi _ (ProbabilityMeasure.toMeasure μ) (pastKernel μ)

private abbrev completionSpace (μ : ProcessLaw A) : MeasurableSpace (Path A) :=
  @NullMeasurableSpace.instMeasurableSpace (Path A) MeasurableSpace.pi (ProbabilityMeasure.toMeasure μ)

private abbrev completionMeasure (μ : ProcessLaw A) : @Measure (Path A) (completionSpace μ) :=
  (ProbabilityMeasure.toMeasure μ).completion

private theorem pastKernel_completed_law (μ : ProcessLaw A) (hμ : Stationary μ) (i : ℤ) :
    IsConditionalLaw (μ : Measure (Path A))
      (pastInfo μ i)
      (fun x => x i) (fun x => pastKernel μ x i) := by
  let P := (ProbabilityMeasure.toMeasure μ)
  have hpres : @MeasurePreserving (NullMeasurableSpace (Path A) P) (Path A)
      _ MeasurableSpace.pi id P.completion P :=
    ⟨fun _ hs => hs.nullMeasurableSet, (map_completion P measurable_id).trans Measure.map_id⟩
  refine ⟨(pastKernel_measurable_site μ i).mono le_eventuallyMeasurableSpace le_rfl, ?_⟩
  rintro s hs t ⟨u, hu, he⟩
  change MeasurableSet[siteField (A := A) (Iio i)] u at hu
  rw [Measure.restrict_congr_set (show t =ᵐ[P.completion] u from he)]
  have hm : Measurable (fun x => (pastKernel μ x i : Measure A) s) :=
    measurable_probEval ((pastKernel_measurable_site μ i).mono (siteField_le _) le_rfl) hs
  calc
    _ = ∫⁻ x in u, (pastKernel μ x i : Measure A) s ∂P :=
      hpres.setLIntegral_comp_preimage (siteField_le _ u hu) hm
    _ = P (u ∩ (fun x : Path A => x i) ⁻¹' s) := pastKernel_test μ hμ i s hs u hu
    _ = _ := ?_
  change P (u ∩ _) = P (t ∩ _)
  exact measure_congr (he.symm.inter EventuallyEq.rfl)

private theorem pastKernel_ae_earlier (μ : ProcessLaw A) (hμ : Stationary μ)
    (he : ErasureEquality μ) (i : ℤ) (n : ℕ) :
    (fun x => pastKernel μ x i) =ᵐ[(μ : Measure (Path A))] siteLaw μ (Iio (i - n)) i := by
  induction n with
  | zero => simpa using pastKernel_ae_siteLaw μ hμ i
  | succ n ih =>
    let j : ℤ := i - (n + 1 : ℕ)
    have hj : j < i := by dsimp [j]; omega
    have hji : j + 1 = i - (n : ℤ) := by dsimp [j]; omega
    have h := siteLaw_eq_of_entropy μ (Iio_subset_Iio (show j ≤ j + 1 by omega))
      i (deleteSite_entropy μ hμ he hj)
    rw [hji] at h
    exact ih.trans h

private theorem pastKernel_in_earlier (μ : ProcessLaw A) (hμ : Stationary μ)
    (he : ErasureEquality μ) (j : ℤ) :
    Measurable[pastInfo μ j] (pastKernel μ) := by
  have h (i : ℤ) : Measurable[pastInfo μ j] (fun x => pastKernel μ x i) := by
    let n := (i - j).toNat
    have hle : i - (n : ℤ) ≤ j := by dsimp [n]; omega
    exact (siteLaw_measurable μ _ i).eventuallyMeasurable_of_eventuallyEq
      (pastKernel_ae_earlier μ hμ he i n) |>.mono
        (@completed_mono (Path A) MeasurableSpace.pi (ProbabilityMeasure.toMeasure μ) _ _ (siteField_mono (Iio_subset_Iio hle))) le_rfl
  let : MeasurableSpace (Path A) := pastInfo μ j
  exact measurable_pi_iff.mpr h

theorem remotePrediction : RemotePrediction := by
  intro A _ _ _ μ hμ he
  let : Nonempty (Path A) := nonempty_of_isProbabilityMeasure μ.toMeasure
  let : Nonempty A := Nonempty.map (fun y : Path A => y 0) inferInstance
  refine ⟨pastKernel_completed_law μ hμ, ?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have hj := pastKernel_in_earlier μ hμ he (-((n : ℕ) : ℤ) + 1)
  have hJ : Iio (-((n : ℕ) : ℤ) + 1) = {i : ℤ | i ≤ -((n : ℕ) : ℤ)} := by
    ext i
    change i < -((n : ℕ) : ℤ) + 1 ↔ i ≤ -((n : ℕ) : ℤ)
    omega
  rw [← hJ]
  exact hj hs

private theorem kernelField_le_past (μ : ProcessLaw A) (hμ : Stationary μ)
    (he : ErasureEquality μ) (j : ℤ) :
    kernelInfo μ ≤
      pastInfo μ j := by
  let P := (ProbabilityMeasure.toMeasure μ)
  let G := siteField (A := A) (Iio j)
  let R : Path (ProbabilityMeasure A) → (↑(Set.univ : Set ℤ) → ProbabilityMeasure A) :=
    fun v i => v i
  have hR : Measurable R := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℤ)
  have hm : Measurable[@completedField (Path A) MeasurableSpace.pi P G] (fun x => R (pastKernel μ x)) :=
    hR.comp (pastKernel_in_earlier μ hμ he j)
  exact (@completed_mono (Path A) MeasurableSpace.pi P _ _ hm.comap_le).trans (le_of_eq (@completed_idem (Path A) MeasurableSpace.pi P G))

/-- A conditional mass can replace the indicator of its event against any
nonnegative measurable test in the conditioning field. -/
private theorem weighted_event {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Measure Ω) {G : MeasurableSpace Ω} (hG : G ≤ m)
    {e : Set Ω} {p w : Ω → ℝ≥0∞}
    (hp : Measurable[G] p) (hw : Measurable[G] w)
    (htest : ∀ t, MeasurableSet[G] t → ∫⁻ x in t, p x ∂M = M (t ∩ e))
    {t : Set Ω} (ht : MeasurableSet[G] t) :
    ∫⁻ x in t, w x * p x ∂M = ∫⁻ x in t ∩ e, w x ∂M := by
  let ν := M.withDensity p
  let ρ := M.restrict e
  have hν : ν.trim hG = ρ.trim hG := by
    apply Measure.ext
    intro s hs
    rw [trim_measurableSet_eq hG hs, trim_measurableSet_eq hG hs,
      withDensity_apply _ (hG s hs), Measure.restrict_apply (hG s hs)]
    exact htest s hs
  have h := calc
    ∫⁻ x in t, w x ∂ν = ∫⁻ x in t, w x ∂(ν.trim hG) :=
      (setLIntegral_trim hG hw ht).symm
    _ = ∫⁻ x in t, w x ∂(ρ.trim hG) := by rw [hν]
    _ = ∫⁻ x in t, w x ∂ρ := setLIntegral_trim hG hw ht
  rw [show ν = M.withDensity p from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul M (hp.mono hG le_rfl)
      (hw.mono hG le_rfl) (hG t ht),
    show ρ = M.restrict e from rfl, Measure.restrict_restrict (hG t ht)] at h
  simpa only [Pi.mul_apply, mul_comm] using h

omit [MeasurableSingletonClass A] [Finite A] [Nonempty A] in
private theorem pastField_le_completion (μ : ProcessLaw A) (j : ℤ) :
    pastInfo μ j ≤
      NullMeasurableSpace.instMeasurableSpace (μ := (μ : Measure (Path A))) :=
  fun _ ⟨u, hu, h⟩ => ⟨u, siteField_le _ u hu, h⟩

private def letterEvent (i : ℤ) (a : A) : Set (Path A) := (fun x : Path A => x i) ⁻¹' {a}

private def blockEvent (J : Finset ℤ) (a : ℤ → A) : Set (Path A) :=
  {x | ∀ i ∈ J, x i = a i}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] [Nonempty A] in
private theorem blockEvent_insert {j : ℤ} {J : Finset ℤ} {a : ℤ → A} :
    blockEvent (insert j J) a = blockEvent J a ∩ letterEvent j (a j) := by
  ext x
  simp only [blockEvent, letterEvent, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff, Finset.forall_mem_insert, and_comm]

omit [Finite A] [Nonempty A] in
private theorem blockEvent_measurable {J : Finset ℤ} {G : MeasurableSpace (Path A)}
    (h : ∀ i ∈ J, Measurable[G] (fun x : Path A => x i)) (a : ℤ → A) :
    MeasurableSet[G] (blockEvent J a) := by
  have heq : blockEvent J a = ⋂ (i : J), letterEvent i (a i) := by
    ext x
    simp [blockEvent, letterEvent]
  rw [heq]
  exact MeasurableSet.iInter fun i => h i i.property (measurableSet_singleton _)

omit [Nonempty A] in
private theorem kernelField_measurable (μ : ProcessLaw A) :
    Measurable[kernelInfo μ] (pastKernel μ) := by
  let P := (ProbabilityMeasure.toMeasure μ)
  let U := (Set.univ : Set ℤ)
  let R : Path A → (U → ProbabilityMeasure A) := fun x i => pastKernel μ x i
  have hm : Measurable[MeasurableSpace.comap R inferInstance] (pastKernel μ) := by
    let : MeasurableSpace (Path A) := MeasurableSpace.comap R inferInstance
    exact (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (⟨i, mem_univ i⟩ : U)).comp (comap_measurable R))
  exact hm.mono le_eventuallyMeasurableSpace le_rfl

/-- The weighted form permits peeling off the largest site and retaining its
  conditional mass as a test function for the preceding sites. -/
private theorem product_test_weighted (μ : ProcessLaw A) (hμ : Stationary μ)
    (he : ErasureEquality μ) (J : Finset ℤ) (a : ℤ → A)
    (t : Set (Path A)) (ht : MeasurableSet[kernelInfo μ] t)
    {w : Path A → ℝ≥0∞} (hw : Measurable[kernelInfo μ] w) :
    ∫⁻ x in t, w x * ∏ i ∈ J, (pastKernel μ x i : Measure A) {a i}
        ∂(completionMeasure μ) =
      ∫⁻ x in t ∩ blockEvent J a, w x ∂(completionMeasure μ) := by
  classical
  let P := (ProbabilityMeasure.toMeasure μ)
  let M := completionMeasure μ
  induction J using Finset.induction_on_max generalizing w with
  | empty =>
    have heq : blockEvent (∅ : Finset ℤ) a = Set.univ := by ext x; simp [blockEvent]
    simp [heq]
  | insert j J hj ih =>
    let G := pastInfo μ j
    let D := kernelInfo μ
    let p (x : Path A) := (pastKernel μ x j : Measure A) {a j}
    have hG : G ≤ NullMeasurableSpace.instMeasurableSpace (μ := P) :=
      pastField_le_completion μ j
    have hDG : D ≤ G := kernelField_le_past μ hμ he j
    have htG : MeasurableSet[G] t := hDG t ht
    have hb : MeasurableSet[G] (blockEvent J a) := blockEvent_measurable (fun i hi =>
      (measurable_site (J := Iio j) (i := i) (hj i hi)).mono le_eventuallyMeasurableSpace le_rfl) a
    let e := letterEvent j (a j)
    have hp : Measurable[D] p :=
      measurable_probEval ((measurable_pi_apply j).comp (kernelField_measurable μ))
        (measurableSet_singleton _)
    have htest (r : Set (Path A)) (hr : MeasurableSet[G] r) :
        ∫⁻ x in r, p x ∂M = M (r ∩ e) :=
      (pastKernel_completed_law μ hμ j).2 {a j} (measurableSet_singleton _) r hr
    have htE : t ∩ blockEvent (insert j J) a = (t ∩ blockEvent J a) ∩ e := by
      rw [blockEvent_insert, inter_assoc]
    change (∫⁻ x in t, _ ∂M) = ∫⁻ x in t ∩ blockEvent (insert j J) a, w x ∂M
    rw [htE]
    calc
      _ = ∫⁻ x in t, (w x * p x) * ∏ i ∈ J, (pastKernel μ x i : Measure A) {a i} ∂M := by
        apply lintegral_congr
        intro x
        rw [Finset.prod_insert (fun hm => lt_irrefl j (hj j hm)), mul_assoc]
      _ = ∫⁻ x in t ∩ blockEvent J a, w x * p x ∂M := ih (hw.mul hp)
      _ = _ := weighted_event (m := completionSpace μ) M hG (e := e) (hp.mono hDG le_rfl) (hw.mono hDG le_rfl) htest (htG.inter hb)

open private measurable_window from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private entropyRate_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy

omit [Nonempty A] in
private theorem pastKernel_shift (μ : ProcessLaw A) (x : Path A) :
    pastKernel μ (shift x) = shift (pastKernel μ x) := by
  funext i
  simp only [pastKernel, shift, ← add_assoc]
  rfl

private abbrev CompletedPath (μ : ProcessLaw A) :=
  NullMeasurableSpace (Path A) (ProbabilityMeasure.toMeasure μ)

omit [MeasurableSingletonClass A] [Finite A] [Nonempty A] in
private theorem sample_preserving (μ : ProcessLaw A) :
    @MeasurePreserving (CompletedPath μ) (Path A) NullMeasurableSpace.instMeasurableSpace
      MeasurableSpace.pi id (ProbabilityMeasure.toMeasure μ).completion (ProbabilityMeasure.toMeasure μ) :=
  ⟨fun _ hs => hs.nullMeasurableSet, (map_completion (ProbabilityMeasure.toMeasure μ) measurable_id).trans Measure.map_id⟩

omit [MeasurableSingletonClass A] [Finite A] [Nonempty A] in
private theorem completion_measurable {B : Type*} [MeasurableSpace B] (μ : ProcessLaw A)
    {f : Path A → B} (hf : Measurable[MeasurableSpace.pi] f) : Measurable[completionSpace μ] f :=
  fun _ hs => (hf hs).nullMeasurableSet

omit [Nonempty A] in
private theorem entropy_site_completed (μ : ProcessLaw A) (hμ : Stationary μ) (i : ℤ) :
    conditionalEntropyBits (m := completionSpace μ) (completionMeasure μ)
      (pastInfo μ i) (fun x : Path A => x i) =
        entropyRate μ := by
  refine (completionConditionalEntropy (m := MeasurableSpace.pi) (ProbabilityMeasure.toMeasure μ) (siteField_le (Iio i))
    (fun x : Path A => x i) (measurable_pi_apply i)).symm.trans ?_
  have hI : {j : ℤ | j - i ∈ Iio (0 : ℤ)} = Iio i := by ext j; simp
  rw [← hI, entropy_translate μ hμ, ← pastField_eq_sites]
  exact (EntropyRates.rateEqPast μ hμ).symm

omit [Nonempty A] in
/-- The conditional entropy of the subsequent window is at least its
length times the entropy rate when the conditioning field lies in the completed past. -/
private theorem conditional_block_lower (μ : ProcessLaw A) (hμ : Stationary μ)
    (G : MeasurableSpace (Path A))
    (hG : G ≤ pastInfo μ 1) (n : ℕ) :
    (n : ℝ) * entropyRate μ ≤
      conditionalEntropyBits (m := completionSpace μ) (completionMeasure μ) G (window 1 n) := by
  let P := (@ProbabilityMeasure.toMeasure (Path A) MeasurableSpace.pi μ)
  let M := completionMeasure μ
  have : IsProbabilityMeasure M := ⟨measure_univ (μ := (@ProbabilityMeasure.toMeasure (Path A) MeasurableSpace.pi μ))⟩
  have hGm : G ≤ completionSpace μ :=
    hG.trans (pastField_le_completion μ 1)
  induction n with
  | zero => simpa using (ComplexShiftLimits.EntropyFacts.conditionalRangeBound (m := completionSpace μ) M hGm
      (show Measurable[completionSpace μ] (window 1 0) from
        completion_measurable μ (measurable_window 1 0))).1
  | succ n ih =>
    let X : Path A → Fin n → A := window 1 n
    let Y : Path A → A := fun x => x (1 + (n : ℤ))
    have hX : Measurable[completionSpace μ] X := completion_measurable μ (measurable_window 1 n)
    have hY : Measurable[completionSpace μ] Y := completion_measurable μ (measurable_pi_apply _)
    let f : (Fin n → A) × A → (Fin (n + 1) → A) := fun p => Fin.snoc p.1 p.2
    have hf : Function.Injective f := by
      intro p q he
      apply Prod.ext
      · funext i
        exact (Fin.snoc_castSucc _ _ _).symm.trans
          ((congrFun he i.castSucc).trans (Fin.snoc_castSucc _ _ _))
      · exact (Fin.snoc_last _ _).symm.trans ((congrFun he (Fin.last n)).trans (Fin.snoc_last _ _))
    have hXY : f ∘ (fun x => (X x, Y x)) = window 1 (n + 1) := by
      funext x i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [f, X, Y, window]
      · simp [f, X, window]
    rw [← hXY, ShiftLimits.conditionalEntropyLossless (m := completionSpace μ) M hGm (hX.prodMk hY) hf.injOn,
      ShiftLimits.conditionalEntropyChainRule (m := completionSpace μ) M hGm hX hY]
    have hF : G ⊔ MeasurableSpace.comap X inferInstance ≤
        pastInfo μ (1 + (n : ℤ)) := by
      apply sup_le
      · exact hG.trans (@completed_mono (Path A) MeasurableSpace.pi P _ _
          (siteField_mono (Iio_subset_Iio (show (1 : ℤ) ≤ 1 + (n : ℤ) by omega))))
      · have h : Measurable[siteField (Iio (1 + (n : ℤ)))] X := by
          let : MeasurableSpace (Path A) := siteField (Iio (1 + (n : ℤ)))
          apply measurable_pi_iff.mpr
          intro i
          change Measurable[siteField (Iio (1 + (n : ℤ)))] (fun x : Path A => x (1 + (i : ℕ)))
          exact measurable_site (show (1 + ((i : ℕ) : ℤ)) ∈ Iio (1 + (n : ℤ)) from by
            simp only [mem_Iio]; have := i.isLt; omega)
        exact h.comap_le.trans le_eventuallyMeasurableSpace
    have hlast := ShiftLimits.conditionalEntropyDecreases (m := completionSpace μ) M hF
      (pastField_le_completion μ (1 + (n : ℤ))) hY
    rw [entropy_site_completed μ hμ] at hlast
    push_cast
    linarith

omit [Nonempty A] in
private theorem quantized_block_bound {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    [Finite B] (μ : ProcessLaw A) (hμ : Stationary μ)
    {Y : Path A → Path B} (hy : Measurable Y)
    (hY : Measurable[pastInfo μ 1] Y) (n : ℕ) :
    letterEntropyBits (μ : Measure (Path A)) (window 1 n ∘ Y) + (n : ℝ) * entropyRate μ ≤
      letterEntropyBits (μ : Measure (Path A)) (window 1 n ∘ fun x => pairPaths x (Y x)) := by
  let P := (ProbabilityMeasure.toMeasure μ)
  let M := completionMeasure μ
  have : IsProbabilityMeasure M := ⟨measure_univ (μ := (ProbabilityMeasure.toMeasure μ))⟩
  let Xn : Path A → Fin n → A := window 1 n
  let Yn : Path A → Fin n → B := window 1 n ∘ Y
  let Z : Path A → Path (A × B) := fun x => pairPaths x (Y x)
  have hp := sample_preserving μ
  have hx : Measurable[completionSpace μ] Xn := completion_measurable μ (measurable_window 1 n)
  have hyn : Measurable[completionSpace μ] Yn := completion_measurable μ ((measurable_window 1 n).comp hy)
  have hz : Measurable Z := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i).prodMk ((measurable_pi_apply i).comp hy)
  have hZ : Measurable (window 1 n ∘ Z) := (measurable_window 1 n).comp hz
  have hG : MeasurableSpace.comap Yn inferInstance ≤ observedField P id (Iio 1) :=
    ((measurable_window 1 n).comp hY).comap_le
  have hb := conditional_block_lower μ hμ _ hG n
  let f : (Fin n → B) × (Fin n → A) → (Fin n → A × B) := fun p i => (p.2 i, p.1 i)
  have hf : Function.Injective f := by
    intro p q h
    exact Prod.ext (funext fun i => congrArg Prod.snd (congrFun h i))
      (funext fun i => congrArg Prod.fst (congrFun h i))
  have hpair : @letterEntropyBits _ _ (completionSpace μ) _ M (window 1 n ∘ Z) =
      @letterEntropyBits _ _ (completionSpace μ) _ M (fun x => (Yn x, Xn x)) := by
    have heq := ShiftLimits.conditionalEntropyLossless (m := completionSpace μ)
      M (G := ⊥) bot_le (hyn.prodMk hx) (f := f) hf.injOn
    have hcomp : f ∘ (fun x => (Yn x, Xn x)) = window 1 n ∘ Z := rfl
    simpa only [ShiftLimits.conditionalEntropyBot (m := completionSpace μ) M (hyn.prodMk hx),
      ShiftLimits.conditionalEntropyBot (m := completionSpace μ) M (completion_measurable μ hZ), hcomp] using heq
  have hYmap := letterEntropy_map hp ((measurable_window 1 n).comp hy)
  have hZmap := letterEntropy_map hp hZ
  calc
    _ = @letterEntropyBits _ _ (completionSpace μ) _ M Yn + (n : ℝ) * entropyRate μ :=
      congrArg (· + (n : ℝ) * entropyRate μ) hYmap.symm
    _ ≤ @letterEntropyBits _ _ (completionSpace μ) _ M (fun x => (Yn x, Xn x)) := by
      have hpair' : @letterEntropyBits _ _ (completionSpace μ) _ M (fun x => (Yn x, Xn x)) =
          @letterEntropyBits _ _ (completionSpace μ) _ M Yn +
            conditionalEntropyBits (m := completionSpace μ) M (MeasurableSpace.comap Yn inferInstance) Xn := by
        have hc := ShiftLimits.conditionalEntropyChainRule (m := completionSpace μ) M
          (G := ⊥) bot_le hyn hx
        simpa only [ShiftLimits.conditionalEntropyBot (m := completionSpace μ) M hyn,
          ShiftLimits.conditionalEntropyBot (m := completionSpace μ) M (hyn.prodMk hx), bot_sup_eq] using hc
      rw [hpair']
      exact add_le_add_right hb _
    _ = _ := hpair.symm.trans hZmap

omit [MeasurableSingletonClass A] [Finite A] [Nonempty A] in
private theorem blockRate_on_path {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    [Finite B] (μ : ProcessLaw A) {Y : Path A → Path B} (hY : Measurable Y)
    (hs : Stationary (μ.map Y)) :
    Tendsto (fun n : ℕ => letterEntropyBits (ProbabilityMeasure.toMeasure μ) (window 1 n ∘ Y) / (n : ℝ))
      atTop (𝓝 (entropyRate (μ.map Y))) :=
  (EntropyRates.blockRateLimit (μ.map Y) hs).congr fun n =>
    congrArg (· / (n : ℝ)) (letterEntropy_map (preserving_probMap μ hY) (measurable_window 1 n)).symm

private theorem quantization_entropy_zero (μ : ProcessLaw A) (hμ : Stationary μ)
    (he : ErasureEquality μ) (b : ℕ+) (q : ProbabilityMeasure A → Fin (b : ℕ))
    (hq : Measurable q) : entropyRate ((μ.map (pastKernel μ)).map (symbolCoding q)) = 0 := by
  let Y : Path A → Path (Fin (b : ℕ)) := symbolCoding q ∘ pastKernel μ
  let Z : Path A → Path (A × Fin (b : ℕ)) := fun x => pairPaths x (Y x)
  have hq' : Measurable (symbolCoding q) := measurable_pi_iff.mpr fun i =>
    hq.comp (measurable_pi_apply i)
  have hy : Measurable Y := hq'.comp (pastKernel_measurable μ)
  have hpy : Measurable[pastInfo μ 1] Y := hq'.comp (pastKernel_in_earlier μ hμ he 1)
  have hz : Measurable Z := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i).prodMk ((measurable_pi_apply i).comp hy)
  have hy_shift (x : Path A) : Y (shift x) = shift (Y x) := by
    change symbolCoding q (pastKernel μ (shift x)) = _
    rw [pastKernel_shift]
    rfl
  have hz_shift (x : Path A) : Z (shift x) = shift (Z x) := by
    change pairPaths (shift x) (Y (shift x)) = _
    rw [hy_shift]
    rfl
  have hys := stationary_map hμ hy (Eventually.of_forall hy_shift)
  have hzs := stationary_map hμ hz (Eventually.of_forall hz_shift)
  have hbound : entropyRate (μ.map Y) + entropyRate μ ≤ entropyRate (μ.map Z) := by
    apply le_of_tendsto_of_tendsto ((blockRate_on_path μ hy hys).add tendsto_const_nhds)
      (blockRate_on_path μ hz hzs)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := quantized_block_bound μ hμ hy hpy n
    apply (le_div_iff₀ hn').mpr
    rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm (entropyRate μ)]
    exact h
  have hf := EntropyRates.factorRateLe μ hμ Z hz (Eventually.of_forall hz_shift)
  change processEntropy (μ.map Z) ≤ processEntropy μ at hf
  rw [ShiftLimits.processEntropyFinite, ShiftLimits.processEntropyFinite] at hf
  have hrate : entropyRate (μ.map Z) ≤ entropyRate μ :=
    (ENNReal.ofReal_le_ofReal_iff (entropyRate_nonneg μ)).mp hf
  rw [probMap_comp μ (pastKernel_measurable μ) hq']
  exact le_antisymm (by change entropyRate (μ.map Y) ≤ 0; linarith) (entropyRate_nonneg _)

theorem predictionEntropy : PredictionEntropy := by
  intro A _ _ _ μ hμ he
  let : Nonempty (Path A) := nonempty_of_isProbabilityMeasure μ.toMeasure
  let : Nonempty A := Nonempty.map (fun y : Path A => y 0) inferInstance
  refine ⟨stationary_map hμ (pastKernel_measurable μ) (Eventually.of_forall (pastKernel_shift μ)), ?_⟩
  apply le_antisymm _ bot_le
  change (⨆ (b : ℕ+) (q : {q : ProbabilityMeasure A → Fin (b : ℕ) // Measurable q}),
    ENNReal.ofReal (entropyRate ((μ.map (pastKernel μ)).map (symbolCoding q.val)))) ≤ 0
  exact iSup_le fun b => iSup_le fun q => by
    rw [quantization_entropy_zero μ hμ he b q.val q.property, ENNReal.ofReal_zero]

omit [Nonempty A] in
private theorem product_atom (μ : ProcessLaw A) (J : Finset ℤ) (x : Path A) (a : J → A) :
    (finiteKernelProduct (pastKernel μ) J x : Measure (J → A)) {a} =
      ∏ i : J, (pastKernel μ x i : Measure A) {a i} := by
  have h : ({a} : Set (J → A)) = Set.pi Set.univ (fun i => {a i}) := by
    ext z
    simp [funext_iff]
  change Measure.pi (fun i : J => (pastKernel μ x i : Measure A)) {a} = _
  rw [h, Measure.pi_pi]

private theorem product_test_atom (μ : ProcessLaw A) (hμ : Stationary μ)
    (he : ErasureEquality μ) (J : Finset ℤ) (a : J → A)
    (t : Set (Path A)) (ht : MeasurableSet[kernelInfo μ] t) :
    ∫⁻ x in t, (finiteKernelProduct (pastKernel μ) J x : Measure (J → A)) {a}
        ∂(completionMeasure μ) =
      completionMeasure μ (t ∩ finiteProjection J ⁻¹' {a}) := by
  classical
  let a' (i : ℤ) : A := if hi : i ∈ J then a ⟨i, hi⟩ else Classical.choice ‹Nonempty A›
  have ha' (i : J) : a' i = a i := dite_eq_left i.property
  have ha : blockEvent J a' = finiteProjection J ⁻¹' {a} := by
    ext x
    change (∀ i ∈ J, x i = a' i) ↔ (fun i : J => x i) = a
    rw [funext_iff]
    exact ⟨fun h i => (h i i.property).trans (ha' i),
      fun h i hi => (h ⟨i, hi⟩).trans (ha' ⟨i, hi⟩).symm⟩
  have h := product_test_weighted μ hμ he J a' t ht (w := fun _ => 1) measurable_const
  simp only [one_mul, setLIntegral_one, ha] at h
  calc
    _ = ∫⁻ x in t, ∏ i ∈ J, (pastKernel μ x i : Measure A) {a' i}
        ∂(completionMeasure μ) := by
      apply lintegral_congr
      intro x
      rw [product_atom]
      calc
        _ = ∏ i : J, (pastKernel μ x i : Measure A) {a' i} :=
          Finset.prod_congr rfl fun i _ =>
            congrArg (fun v : A => (pastKernel μ x i : Measure A) {v}) (ha' i).symm
        _ = _ := Finset.prod_coe_sort J (fun i : ℤ => (pastKernel μ x i : Measure A) {a' i})
    _ = _ := h

theorem predictionProduct : PredictionProduct := by
  intro A _ _ _ μ hμ he J
  let : Nonempty (Path A) := nonempty_of_isProbabilityMeasure μ.toMeasure
  let : Nonempty A := Nonempty.map (fun y : Path A => y 0) inferInstance
  let P := (ProbabilityMeasure.toMeasure μ)
  let M := completionMeasure μ
  let D := kernelInfo μ
  let K := finiteKernelProduct (pastKernel μ) J
  have hp (a : J → A) : Measurable[D] (fun x => (K x : Measure (J → A)) {a}) := by
    simp only [K, product_atom]
    have hm (i : J) : Measurable[D] (fun x => (pastKernel μ x i : Measure A) {a i}) :=
      measurable_probEval ((measurable_pi_apply (i : ℤ)).comp (kernelField_measurable μ))
        (measurableSet_singleton _)
    let : MeasurableSpace (Path A) := D
    exact Finset.measurable_fun_prod _ fun i _ => hm i
  have hsum (s : Set (J → A)) (x : Path A) :
      (K x : Measure (J → A)) s = ∑' a : s, (K x : Measure (J → A)) {a.val} :=
    (tsum_measure_preimage_singleton (to_countable s)
      (fun a _ => measurableSet_singleton a) (μ := (K x : Measure (J → A))) (f := id)).symm
  refine ⟨?_, ?_⟩
  · let : MeasurableSpace (Path A) := D
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro s _
    change Measurable[D] (fun x => (K x : Measure (J → A)) s)
    rw [show (fun x => (K x : Measure (J → A)) s) =
      (fun x => ∑' a : s, (K x : Measure (J → A)) {a.val}) from funext (hsum s)]
    exact Measurable.tsum fun a : s => hp a.val
  · intro s _ t ht
    have hD : D ≤ completionSpace μ :=
      (kernelField_le_past μ hμ he 0).trans (pastField_le_completion μ 0)
    have htM : MeasurableSet[completionSpace μ] t := hD t ht
    have hproj : Measurable[completionSpace μ] (finiteProjection J : Path A → J → A) :=
      completion_measurable μ (by
        let : MeasurableSpace (Path A) := MeasurableSpace.pi
        exact measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℤ))
    have hpre (a : J → A) : MeasurableSet[completionSpace μ] ((finiteProjection J : Path A → J → A) ⁻¹' {a}) :=
      hproj (measurableSet_singleton a)
    change ∫⁻ x in t, (K x : Measure (J → A)) s ∂M =
      M (t ∩ (finiteProjection J : Path A → J → A) ⁻¹' s)
    calc
      _ = ∫⁻ x in t, ∑' a : s, (K x : Measure (J → A)) {a.val} ∂M :=
        lintegral_congr (hsum s)
      _ = ∑' a : s, M (t ∩ (finiteProjection J : Path A → J → A) ⁻¹' {a.val}) := by
        rw [lintegral_tsum (fun a : s => ((hp a.val).mono hD le_rfl).aemeasurable.restrict)]
        exact tsum_congr fun a => product_test_atom μ hμ he J a.val t ht
      _ = _ := by
        simpa only [Measure.restrict_apply' htM, inter_comm] using
          (tsum_measure_preimage_singleton (μ := M.restrict t) (to_countable s)
            (fun a _ => hpre a))

end
end ArithmeticShiftLaws.ErasureSuffices
