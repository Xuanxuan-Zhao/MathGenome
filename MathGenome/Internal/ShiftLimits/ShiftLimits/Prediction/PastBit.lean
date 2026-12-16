import Mathlib.MeasureTheory.Function.Floor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSingle
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Structure
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.BinaryConcavity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.PastBit
import Mathlib.Probability.Independence.InfinitePi
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace ShiftLimits

noncomputable section

set_option linter.style.haveILetI false

open PastBitSpec (Realization patternEvent backgroundField)

abbrev arcBits := PastBitSpec.arcBits
abbrev arcSuccessProbability := PastBitSpec.arcProbability

private theorem measurable_arcTest {D : Set Circle} (hD : MeasurableSet D) :
    Measurable (fun z => @decide (z ∈ D) (Classical.propDecidable _)) := by
  classical
  apply measurable_to_bool
  convert hD using 1
  ext z
  change (decide (z ∈ D) = true) ↔ z ∈ D
  exact decide_eq_true_iff

private theorem measurable_arcBits {D : Set Circle} (hD : MeasurableSet D) :
    Measurable (arcBits D) :=
  measurable_pi_iff.mpr fun _ => (measurable_arcTest hD).comp (measurable_pi_apply _)

private theorem measurable_rotationProbability (ν : ProbabilityMeasure Circle) {D : Set Circle}
    (hD : MeasurableSet D) :
    Measurable (fun v : Circle => ((rotateLaw v ν : Measure Circle) D).toReal) := by
  have he : ∀ v : Circle, (rotateLaw v ν : Measure Circle) D =
      (ν : Measure Circle) (Prod.mk v ⁻¹' ((fun p : Circle × Circle => p.1 * p.2) ⁻¹' D)) :=
    fun v => (ProbabilityMeasure.map_apply' _ ((measurable_const.mul measurable_id).aemeasurable) hD)
  simp_rw [he]
  exact (measurable_measure_prodMk_left (ν := (ν : Measure Circle))
    ((measurable_fst.mul measurable_snd) hD)).ennreal_toReal

private theorem measurable_arcProbability_background (ν : ProbabilityMeasure Circle) {D : Set Circle}
    (hD : MeasurableSet D) (i : ℤ) :
    Measurable[backgroundField] (arcSuccessProbability ν D i) := by
  let f : Path Circle → ℝ := fun y => ((rotateLaw (y i) ν : Measure Circle) D).toReal
  have hf : Measurable f := (measurable_rotationProbability ν hD).comp (measurable_pi_apply i)
  change Measurable[backgroundField] (f ∘ Prod.fst)
  have hp : Measurable[backgroundField] (Prod.fst : Realization → Path Circle) :=
    measurable_iff_comap_le.mpr le_rfl
  exact hf.comp hp

private theorem arcProbability_mem (ν : ProbabilityMeasure Circle) (D : Set Circle)
    (i : ℤ) (p : Realization) : arcSuccessProbability ν D i p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

private theorem patternEvent_measurable {D : Set Circle} (hD : MeasurableSet D)
    (s : Finset ℤ) (a : ℤ → Bool) : MeasurableSet (patternEvent D s a) := by
  classical
  have he : patternEvent D s a =
      ⋂ j : s, (fun p => arcBits D (multiplyPaths p) (j : ℤ)) ⁻¹' {a j} := by
    ext p
    simp [patternEvent]
  rw [he]
  exact MeasurableSet.iInter fun j =>
    ((measurable_pi_apply (j : ℤ)).comp ((measurable_arcBits hD).comp measurable_multiplyPaths))
      (measurableSet_singleton _)

private theorem integral_indicator_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫ x, E.indicator (1 : Ω → ℝ) x ∂μ = (μ E).toReal := by
  rw [integral_indicator hE]
  simp [Measure.real]

/-- Verify a conditional probability by integrating the sections of the test events. -/
private theorem condExp_indicator_prod_of_section {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ρ : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {E : Set (U × V)} (hE : MeasurableSet E) {G : MeasurableSpace (U × V)}
    (hG : G ≤ (Prod.instMeasurableSpace : MeasurableSpace (U × V))) {b : U → ℝ}
    (hb : Measurable[G] (b ∘ Prod.fst)) (hbnd : ∀ y, ‖b y‖ ≤ 1)
    (hsec : ∀ s, MeasurableSet[G] s → ∀ y,
      (ρ (Prod.mk y ⁻¹' (s ∩ E))).toReal = (ρ (Prod.mk y ⁻¹' s)).toReal * b y) :
    (μ.prod ρ)[E.indicator (1 : U × V → ℝ) | G] =ᵐ[μ.prod ρ] b ∘ Prod.fst := by
  have hbi : Integrable (b ∘ (Prod.fst : U × V → U)) (μ.prod ρ) :=
    Integrable.of_bound ((hb.mono hG le_rfl).aestronglyMeasurable) 1
      (ae_of_all _ fun p => hbnd p.1)
  have hei : Integrable (E.indicator (1 : U × V → ℝ)) (μ.prod ρ) :=
    (integrable_const (1 : ℝ)).indicator hE
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hG hei (fun _ _ _ => hbi.integrableOn)
    (fun s hs _ => ?_) hb.stronglyMeasurable.aestronglyMeasurable
  have hsm := hG s hs
  rw [← integral_indicator hsm, ← integral_indicator hsm,
    integral_prod _ (hbi.indicator hsm), integral_prod _ (hei.indicator hsm)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [Set.indicator_indicator]
  change (∫ z, (Prod.mk y ⁻¹' s).indicator (fun _ => b y) z ∂ρ) =
    ∫ z, (Prod.mk y ⁻¹' (s ∩ E)).indicator (1 : V → ℝ) z ∂ρ
  rw [integral_indicator (measurable_prodMk_left hsm), setIntegral_const, smul_eq_mul,
    integral_indicator_one ρ (measurable_prodMk_left (hsm.inter hE)), hsec s hs y]
  rfl

private theorem condExp_indicator_prod_fst {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ρ : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {E : Set (U × V)} (hE : MeasurableSet E) :
    (μ.prod ρ)[E.indicator (1 : U × V → ℝ) | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[μ.prod ρ] fun p => (ρ (Prod.mk p.1 ⁻¹' E)).toReal := by
  let b : U → ℝ := fun y => (ρ (Prod.mk y ⁻¹' E)).toReal
  have hb : Measurable b := (measurable_measure_prodMk_left hE).ennreal_toReal
  refine condExp_indicator_prod_of_section μ ρ hE measurable_fst.comap_le
    (b := b) (hb.comp (measurable_iff_comap_le.mpr le_rfl)) (fun y => ?_) ?_
  · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  · rintro _ ⟨t, ht, rfl⟩ y
    by_cases hy : y ∈ t <;> simp [Set.preimage, hy, b]

theorem arcBitsConditionallyIndependent : PastBitSpec.arcBitsConditionallyIndependentStatement := by
  classical
  intro Y ν D hD s a
  dsimp only
  refine (condExp_indicator_prod_fst (Y : Measure _) (iid ν : Measure _)
    (patternEvent_measurable hD s a)).trans (ae_of_all _ fun p => ?_)
  let T (j : ℤ) : Set Circle :=
    (fun z => p.1 j * z) ⁻¹' (if a j then D else Dᶜ)
  have ht (j : ℤ) : MeasurableSet (T j) :=
    (measurable_const.mul measurable_id) (by split; exact hD; exact hD.compl)
  have he : Prod.mk p.1 ⁻¹' patternEvent D s a = Set.pi (↑s : Set ℤ) T := by
    ext z
    simp only [Set.mem_preimage, patternEvent, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
    apply forall_congr'
    intro j
    by_cases hz : p.1 j * z j ∈ D <;> cases h : a j <;>
      simp [T, h, hz, PastBitSpec.arcBits, EntropySpec.symbolCoding, StructureSpec.multiplyPaths]
  dsimp only
  rw [he]
  change (Measure.infinitePi (fun _ : ℤ => (ν : Measure Circle)) (Set.pi (↑s : Set ℤ) T)).toReal = _
  rw [Measure.infinitePi_pi _ (fun j _ => ht j), ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  have hm : Measurable (fun z : Circle => p.1 j * z) := measurable_const.mul measurable_id
  cases h : a j
  · simp only [T, h, Bool.false_eq_true, ↓reduceIte]
    rw [Set.preimage_compl, measure_compl (hm hD) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_sub_of_le (prob_le_one : (ν : Measure Circle) _ ≤ 1) (by simp)]
    congr 1
    exact congrArg ENNReal.toReal
      (ProbabilityMeasure.map_apply' _ hm.aemeasurable hD).symm
  · simp only [T, h, ↓reduceIte]
    exact congrArg ENNReal.toReal
      (ProbabilityMeasure.map_apply' _ hm.aemeasurable hD).symm

private theorem noiseSite_indep_other (ν : ProbabilityMeasure Circle) (i : ℤ) :
    IndepFun (fun z : Path Circle => z i)
      (fun z (j : {j : ℤ // j ≠ i}) => z j) (iid ν : Measure (Path Circle)) := by
  have hind : iIndepFun (fun j (z : Path Circle) => z j) (iid ν : Measure (Path Circle)) :=
    iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id)
  have hd : Disjoint ({i} : Set ℤ) {j | j ≠ i} := by simp
  exact (iIndepFun.indepFun_set _ _ hd hind (fun j => measurable_pi_apply j)).comp
    (measurable_pi_apply ⟨i, Set.mem_singleton i⟩) measurable_id

private theorem arcEvent_measurable {D : Set Circle} (hD : MeasurableSet D) (i : ℤ) :
    MeasurableSet {p : Realization | multiplyPaths p i ∈ D} :=
  ((measurable_pi_apply i).comp measurable_multiplyPaths) hD

theorem arcBitCondExpGivenBackgroundAndOthers :
    PastBitSpec.arcBitCondExpGivenBackgroundAndOthersStatement := by
  intro Y ν D hD i
  have hback : backgroundField ≤ (Prod.instMeasurableSpace : MeasurableSpace Realization) :=
    (measurable_fst : Measurable (Prod.fst : Realization → Path Circle)).comap_le
  have hother : otherField multiplyPaths i ≤ (Prod.instMeasurableSpace : MeasurableSpace Realization) :=
    (measurable_observedPath measurable_multiplyPaths).comap_le
  let ρ : Measure (Path Circle) := iid ν
  let field := backgroundField ⊔ otherField multiplyPaths i
  let E : Set Realization := {p | multiplyPaths p i ∈ D}
  let b : Path Circle → ℝ := fun y => ((rotateLaw (y i) ν : Measure Circle) D).toReal
  have hG : field ≤ (Prod.instMeasurableSpace : MeasurableSpace Realization) :=
    sup_le hback hother
  change ((Y : Measure _).prod (iid ν : Measure _))[E.indicator (1 : Realization → ℝ) | field]
    =ᵐ[((Y : Measure _).prod (iid ν : Measure _))] b ∘ Prod.fst
  refine condExp_indicator_prod_of_section _ _ (arcEvent_measurable hD i) hG
    (b := b) ((measurable_arcProbability_background ν hD i).mono le_sup_left le_rfl)
    (fun y => ?_) ?_
  · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  · intro s hs y
    let R : Path Circle → ({j : ℤ // j ≠ i} → Circle) := fun z j => z j
    let V := MeasurableSpace.comap R MeasurableSpace.pi
    have hsm : MeasurableSet[V] (Prod.mk y ⁻¹' s) := by
      suffices hm : @Measurable (Path Circle) Realization V field (Prod.mk y) from hm hs
      apply measurable_iff_comap_le.mpr
      change (backgroundField ⊔ otherField multiplyPaths i).comap (Prod.mk y) ≤ V
      rw [MeasurableSpace.comap_sup]
      apply sup_le
      · change (MeasurableSpace.comap (Prod.fst : Realization → Path Circle)
          MeasurableSpace.pi).comap (Prod.mk y) ≤ V
        rw [MeasurableSpace.comap_comp]
        exact measurable_iff_comap_le.mp (measurable_const (a := y))
      · change (MeasurableSpace.comap (observedPath {j | j ≠ i} multiplyPaths)
          MeasurableSpace.pi).comap (Prod.mk y) ≤ V
        rw [MeasurableSpace.comap_comp]
        apply MeasurableSpace.comap_le_comap_of_eq_comp
          (fun (z : {j : ℤ // j ≠ i} → Circle) (j : {j : ℤ // j ≠ i}) => y j * z j)
        · exact measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j)
        · rfl
    let T : Set Circle := (fun z => y i * z) ⁻¹' D
    have ht : MeasurableSet T := (measurable_const.mul measurable_id) hD
    have hinter := (noiseSite_indep_other ν i).symm.meas_inter hsm
      (show MeasurableSet[MeasurableSpace.comap (fun z : Path Circle => z i) inferInstance]
        (Prod.mk y ⁻¹' E) from ⟨T, ht, rfl⟩)
    rw [Set.preimage_inter, hinter, ENNReal.toReal_mul]
    congr 1
    clear hsm V
    change (ρ ((fun z : Path Circle => z i) ⁻¹' T)).toReal = b y
    rw [← Measure.map_apply (measurable_pi_apply i) ht]
    change ((Measure.infinitePi (fun _ : ℤ => (ν : Measure Circle))).map
      (fun z : Path Circle => z i) T).toReal = b y
    rw [Measure.infinitePi_map_eval]
    exact congrArg ENNReal.toReal
      (ProbabilityMeasure.map_apply' _ (measurable_const.mul measurable_id).aemeasurable hD).symm

open private entropy_pullback from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSingle
open private translate measurePreserving_translate from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem pastField_comap {Ω A : Type*} [MeasurableSpace A] (F : Ω → Path A) :
    (PastRate.pastField : MeasurableSpace (Path A)).comap F = pastField F 0 := by
  change (⨆ i : {j : ℤ // j < 0}, MeasurableSpace.comap
    (fun x : Path A => x i) (inferInstance : MeasurableSpace A)).comap F = _
  rw [MeasurableSpace.comap_iSup]
  change _ = (MeasurableSpace.pi : MeasurableSpace ({j : ℤ // j < 0} → A)).comap
    (observedPath {j | j < 0} F)
  rw [MeasurableSpace.comap_process_pi]
  simp only [MeasurableSpace.comap_comp]
  rfl

private theorem entropyRate_on_realization {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {law : ProcessLaw A} {F : Ω → Path A} (hF : MeasurePreserving F μ law) (hLaw : Stationary law) :
    entropyRate law = conditionalEntropyBits μ (pastField F 0) (fun ω => F ω 0) := by
  have hle : (PastRate.pastField : MeasurableSpace (Path A)) ≤
      (MeasurableSpace.pi : MeasurableSpace (Path A)) := by
    exact iSup_le fun i : {j : ℤ // j < 0} => (measurable_pi_apply (i : ℤ)).comap_le
  refine (entropyRateEqPast law hLaw).trans ?_
  rw [← pastField_comap]
  change _ / Real.log 2 = _ / Real.log 2
  exact congrArg (fun H : ℝ => H / Real.log 2)
    (entropy_pullback hF hle (measurable_pi_apply 0)).symm

private theorem pastField_coding_le {Ω A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {F : Ω → Path A} {q : A → B} (hq : Measurable q) (i : ℤ) :
    pastField (symbolCoding q ∘ F) i ≤ pastField F i :=
  MeasurableSpace.comap_le_comap_of_eq_comp (fun z : {j : ℤ // j < i} → A => fun j => q (z j))
    (measurable_pi_iff.mpr fun j => hq.comp (measurable_pi_apply j)) rfl

private theorem field_past_le {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {F : Ω → Path A} (hF : Measurable F) (i : ℤ) :
    pastField F i ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_observedPath (I := {j | j < i}) hF).comap_le

private theorem measurePreserving_map_probability {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] (μ : ProbabilityMeasure Ω) {F : Ω → A} (hF : Measurable F) :
    MeasurePreserving F (μ : Measure Ω) (μ.map F : Measure A) :=
  ⟨hF, rfl⟩

private theorem arc_past_condExp (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    {D : Set Circle} (hD : MeasurableSet D) (i : ℤ) :
    let μ := (productRealization Y ν : Measure Realization)
    let E := {p : Realization | multiplyPaths p i ∈ D}
    μ[E.indicator (1 : Realization → ℝ) | pastField (arcBits D ∘ multiplyPaths) i] =ᵐ[μ]
      μ[arcSuccessProbability ν D i | pastField (arcBits D ∘ multiplyPaths) i] := by
  dsimp only
  have hsub := (pastField_coding_le (F := multiplyPaths) (measurable_arcTest hD) i).trans
    ((pastField_le_otherField multiplyPaths i).trans
      (le_sup_right : otherField multiplyPaths i ≤ backgroundField ⊔ otherField multiplyPaths i))
  have hsup : backgroundField ⊔ otherField multiplyPaths i ≤
      (Prod.instMeasurableSpace : MeasurableSpace Realization) :=
    sup_le (measurable_fst : Measurable (Prod.fst : Realization → Path Circle)).comap_le
      (measurable_observedPath measurable_multiplyPaths).comap_le
  exact (condExp_condExp_of_le hsub hsup).symm.trans
    (condExp_congr_ae (arcBitCondExpGivenBackgroundAndOthers Y ν hD i))

private theorem conditionalEntropy_arcBit (μ : Measure Realization) [IsProbabilityMeasure μ]
    {D : Set Circle} (hD : MeasurableSet D) (i : ℤ) {G : MeasurableSpace Realization}
    (hG : G ≤ Prod.instMeasurableSpace) :
    letI : MeasurableSpace Realization := Prod.instMeasurableSpace
    conditionalEntropyBits μ G (fun p => arcBits D (multiplyPaths p) i) =
      ∫ p, binaryEntropy (μ[({p : Realization | multiplyPaths p i ∈ D}).indicator
        (1 : Realization → ℝ) | G] p) ∂μ :=
  letI : MeasurableSpace Realization := Prod.instMeasurableSpace
  conditionalBinaryEntropy μ hG (arcEvent_measurable hD i)

private theorem arcBitRate_past {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    {D : Set Circle} (h : IsNoiseRepresentation X Y ν) (hD : MeasurableSet D) :
    let μ := (productRealization Y ν : Measure Realization)
    entropyRate (X.map (arcBits D)) =
      ∫ p, binaryEntropy
        (μ[arcSuccessProbability ν D 0 | pastField (arcBits D ∘ multiplyPaths) 0] p) ∂μ := by
  let U := productRealization Y ν
  have hX := h.stationary
  have hmap : MeasurePreserving multiplyPaths (U : Measure Realization) (X : Measure (Path Circle)) := by
    rw [h.2.2]
    exact measurePreserving_map_probability U measurable_multiplyPaths
  let A := arcBits D ∘ multiplyPaths
  have hA : MeasurePreserving A (U : Measure Realization) (X.map (arcBits D) : Measure (Path Bool)) :=
    (measurePreserving_map_probability X (measurable_arcBits hD)).comp hmap
  have hstat : Stationary (X.map (arcBits D)) :=
    stationary_symbolCoding hX (measurable_arcTest hD)
  dsimp only
  refine (entropyRate_on_realization hA hstat).trans
    ((conditionalEntropy_arcBit (U : Measure Realization) hD 0
      (field_past_le hA.measurable 0)).trans ?_)
  exact integral_congr_ae ((arc_past_condExp Y ν hD 0).mono fun p hp => congrArg binaryEntropy hp)

private theorem arcBitRate_lower {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    {D : Set Circle} (h : IsNoiseRepresentation X Y ν) (hD : MeasurableSet D) :
    (∫ p, binaryEntropy (arcSuccessProbability ν D 0 p) ∂(productRealization Y ν : Measure Realization)) ≤
      entropyRate (X.map (arcBits D)) := by
  rw [arcBitRate_past h hD]
  have hG := field_past_le ((measurable_arcBits hD).comp measurable_multiplyPaths) 0
  have hb : Measurable (arcSuccessProbability ν D 0) :=
    (measurable_arcProbability_background ν hD 0).mono
      (measurable_fst : Measurable (Prod.fst : Realization → Path Circle)).comap_le le_rfl
  have hgap := binaryEntropy_condExp_gap (productRealization Y ν : Measure Realization)
    hG hb.aemeasurable (ae_of_all _ (arcProbability_mem ν D 0))
  have hnonneg : 0 ≤ (2 / Real.log 2) *
      (∫ p, (arcSuccessProbability ν D 0 p -
        (productRealization Y ν : Measure Realization)[arcSuccessProbability ν D 0 |
          pastField (arcBits D ∘ multiplyPaths) 0] p) ^ 2
        ∂(productRealization Y ν : Measure Realization)) :=
    mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (integral_nonneg fun _ => sq_nonneg _)
  exact sub_nonneg.mp (hnonneg.trans hgap)

private theorem pair_shift_preserving (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    (hY : Stationary Y) :
    MeasurePreserving (Prod.map shift shift)
      (productRealization Y ν : Measure Realization) (productRealization Y ν : Measure Realization) :=
  ((stationary_iff_measurePreserving Y).mp hY).prod
    ((stationary_iff_measurePreserving (iid ν)).mp (stationary_iid ν))

/-- The past formula for the pair of the background label and the observation bit gives the
rate bound by the conditional entropy of the bit given the current label. -/
private theorem quantized_arcBit_upper {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    {D : Set Circle} (h : IsNoiseRepresentation X Y ν) (hD : MeasurableSet D)
    {n : ℕ+} {Q : Circle → Fin (n : ℕ)} (hQ : Measurable Q) :
    let μ := (productRealization Y ν : Measure Realization)
    let G := MeasurableSpace.comap (fun p : Realization => Q (p.1 0))
      (inferInstance : MeasurableSpace (Fin (n : ℕ)))
    entropyRate (X.map (arcBits D)) ≤ ∫ p, binaryEntropy (μ[arcSuccessProbability ν D 0 | G] p) ∂μ := by
  dsimp only
  let U := productRealization Y ν
  let A := arcBits D ∘ multiplyPaths
  let B : Realization → Path (Fin (n : ℕ)) := symbolCoding Q ∘ Prod.fst
  let J : Realization → Path (Fin (n : ℕ) × Bool) := fun p i => (B p i, A p i)
  have hA : Measurable A := (measurable_arcBits hD).comp measurable_multiplyPaths
  have hcoding : Measurable (symbolCoding Q) := measurable_symbolCoding hQ
  have hB : Measurable B := hcoding.comp measurable_fst
  have hJ : Measurable J := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp hB).prodMk ((measurable_pi_apply i).comp hA)
  have hJmp := measurePreserving_map_probability U hJ
  have hJstat : Stationary (U.map J) :=
    (stationary_iff_measurePreserving _).mpr
      (hJmp.of_semiconj (pair_shift_preserving Y ν h.1) (fun _ => rfl) measurable_shift)
  have hBstat : Stationary (Y.map (symbolCoding Q)) := stationary_symbolCoding h.1 hQ
  have hBmap : MeasurePreserving B (U : Measure Realization)
      (Y.map (symbolCoding Q) : Measure (Path (Fin (n : ℕ)))) :=
    (measurePreserving_map_probability Y hcoding).comp
      (measurePreserving_fst (μ := (Y : Measure (Path Circle))) (ν := (iid ν : Measure (Path Circle))))
  have hXmap : MeasurePreserving multiplyPaths (U : Measure Realization) (X : Measure (Path Circle)) := by
    rw [h.2.2]
    exact measurePreserving_map_probability U measurable_multiplyPaths
  have hAmap : MeasurePreserving A (U : Measure Realization) (X.map (arcBits D) : Measure (Path Bool)) :=
    (measurePreserving_map_probability X (measurable_arcBits hD)).comp
      hXmap
  have hproj : (U.map J).map (symbolCoding Prod.snd) = X.map (arcBits D) :=
    ProbabilityMeasure.toMeasure_injective
      (((measurePreserving_map_probability (U.map J)
        (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))).comp
          hJmp).map_eq.symm.trans hAmap.map_eq)
  have hle : entropyRate (X.map (arcBits D)) ≤ entropyRate (U.map J) := by
    rw [← hproj]
    exact entropyRateSymbolCodingLe _ _ measurable_snd
  have hzero : entropyRate (Y.map (symbolCoding Q)) ≤ 0 := by
    have hleProc : ENNReal.ofReal (entropyRate (Y.map (symbolCoding Q))) ≤ processEntropy Y := by
      unfold processEntropy EntropySpec.processEntropy
      exact le_iSup_of_le n (le_iSup_of_le ⟨Q, hQ⟩ le_rfl)
    exact ENNReal.ofReal_eq_zero.mp (le_antisymm (hleProc.trans h.2.1.le) bot_le)
  let μ : Measure Realization := U
  let F := pastField J 0
  let G := MeasurableSpace.comap (fun p : Realization => B p 0)
    (inferInstance : MeasurableSpace (Fin (n : ℕ)))
  letI : MeasurableSpace Realization := Prod.instMeasurableSpace
  have hF : F ≤ Prod.instMeasurableSpace := field_past_le hJ 0
  have hG : G ≤ Prod.instMeasurableSpace :=
    ((measurable_pi_apply 0).comp hB).comap_le
  have hBG : pastField B 0 ≤ F := pastField_coding_le (F := J) measurable_fst 0
  have hchain := conditionalEntropyChainRule μ hF
    ((measurable_pi_apply (0 : ℤ)).comp hB) ((measurable_pi_apply (0 : ℤ)).comp hA)
  have hfirst : conditionalEntropyBits μ F (fun p => B p 0) ≤ 0 :=
    (conditionalEntropyDecreases μ hBG hF ((measurable_pi_apply (0 : ℤ)).comp hB)).trans
      ((entropyRate_on_realization hBmap hBstat).ge.trans hzero)
  have hsecond := conditionalEntropyDecreases μ (le_sup_right : G ≤ F ⊔ G)
    (sup_le hF hG) ((measurable_pi_apply (0 : ℤ)).comp hA)
  have hupper : entropyRate (U.map J) ≤ conditionalEntropyBits μ G (fun p => A p 0) := by
    rw [entropyRate_on_realization hJmp hJstat]
    change conditionalEntropyBits μ F (fun p => (B p 0, A p 0)) ≤ _
    exact hchain.le.trans ((add_le_add hfirst hsecond).trans_eq (zero_add _))
  refine (hle.trans hupper).trans_eq ?_
  refine (conditionalEntropy_arcBit μ hD 0 hG).trans ?_
  have hsub : G ≤ backgroundField :=
    MeasurableSpace.comap_le_comap_of_eq_comp (fun y : Path Circle => Q (y 0))
      (hQ.comp (measurable_pi_apply 0)) rfl
  have hsup : backgroundField ⊔ otherField multiplyPaths 0 ≤ Prod.instMeasurableSpace :=
    sup_le (measurable_fst : Measurable (Prod.fst : Realization → Path Circle)).comap_le
      (measurable_observedPath measurable_multiplyPaths).comap_le
  exact integral_congr_ae (((condExp_condExp_of_le (hsub.trans le_sup_left) hsup).symm.trans
    (condExp_congr_ae (arcBitCondExpGivenBackgroundAndOthers Y ν hD 0))).mono
      fun p hp => congrArg binaryEntropy hp)

open private integrable_comp_of_ae_unitInterval from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.BinaryConcavity

private theorem condExp_close_of_approx {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {b r : Ω → ℝ} (hb : Integrable b μ) (hr : Integrable r μ) (hm : Measurable[G] r)
    {δ : ℝ} (hl : r ≤ b) (hu : ∀ x, b x ≤ r x + δ) :
    ∀ᵐ x ∂μ, dist (μ[b | G] x) (b x) ≤ δ := by
  have h1 := condExp_mono (m := G) hr hb (ae_of_all _ hl)
  have h2 := condExp_mono (m := G) hb (hr.add (integrable_const δ)) (ae_of_all _ hu)
  rw [condExp_of_stronglyMeasurable hG hm.stronglyMeasurable hr] at h1
  rw [condExp_of_stronglyMeasurable hG (hm.add measurable_const).stronglyMeasurable
    (hr.add (integrable_const δ))] at h2
  filter_upwards [h1, h2] with x hx hy
  change r x ≤ _ at hx
  change _ ≤ r x + δ at hy
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hu x], by linarith [hl x]⟩

private theorem exists_mesh_coding {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (hfu : ∀ v, f v ∈ Set.Icc 0 1)
    {n : ℕ} (hn : 0 < (n : ℝ)) :
    ∃ Q : α → Fin (n+1), Measurable Q ∧ ∀ v,
      (Q v).val = ⌊(n : ℝ) * f v⌋₊ := by
  let Q : α → Fin (n+1) := fun v =>
    ⟨⌊(n : ℝ) * f v⌋₊, Nat.lt_succ_of_le (by
      simpa using Nat.floor_mono (mul_le_of_le_one_right hn.le (hfu v).2))⟩
  refine ⟨Q, measurable_to_countable' (fun j => ?_), fun _ => rfl⟩
  have he : Q ⁻¹' {j} = (fun v => ⌊(n : ℝ) * f v⌋₊) ⁻¹' {(j : ℕ)} := by
    ext v
    exact Fin.ext_iff
  rw [he]
  exact (hf.const_mul (n : ℝ)).nat_floor (measurableSet_singleton _)

private theorem integral_binaryEntropy_condExp_le_add {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {b r : Ω → ℝ} (hb : Measurable[m] b) (hbmem : ∀ p, b p ∈ Set.Icc 0 1)
    (hr : Measurable[G] r) (hr0 : ∀ p, 0 ≤ r p)
    {d δ ε : ℝ} (hd : d < δ)
    (hclose : ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, dist x y < δ →
      dist (binaryEntropy x) (binaryEntropy y) < ε)
    (hrl : r ≤ b) (hru : ∀ p, b p ≤ r p + d) :
    (∫ p, binaryEntropy (μ[b | G] p) ∂μ) ≤ (∫ p, binaryEntropy (b p) ∂μ) + ε := by
  letI : MeasurableSpace Ω := m
  have hrmem : ∀ p, r p ∈ Set.Icc (0 : ℝ) 1 :=
    fun p => ⟨hr0 p, (hrl p).trans (hbmem p).2⟩
  have hbi : Integrable b μ :=
    integrable_comp_of_ae_unitInterval hb.aemeasurable (ae_of_all _ hbmem) continuous_id
  have hri : Integrable r μ :=
    integrable_comp_of_ae_unitInterval (hr.mono hG le_rfl).aemeasurable
      (ae_of_all _ hrmem) continuous_id
  have hcemem : ∀ᵐ p ∂μ, μ[b | G] p ∈ Set.Icc (0 : ℝ) 1 :=
    Convex.condExp_mem hG hbi isClosed_Icc (convex_Icc 0 1) (ae_of_all _ hbmem)
  have hci : Integrable (fun p => binaryEntropy (μ[b | G] p)) μ :=
    integrable_comp_of_ae_unitInterval integrable_condExp.aemeasurable hcemem continuous_binaryEntropy
  have hbb : Integrable (fun p => binaryEntropy (b p)) μ :=
    integrable_comp_of_ae_unitInterval hb.aemeasurable (ae_of_all _ hbmem) continuous_binaryEntropy
  calc
    _ ≤ ∫ p, binaryEntropy (b p) + ε ∂μ := by
      apply integral_mono_ae hci (hbb.add (integrable_const ε))
      filter_upwards [condExp_close_of_approx μ hG hbi hri hr hrl hru, hcemem] with p hp hc
      have he := hclose _ hc _ (hbmem p) (hp.trans_lt hd)
      rw [Real.dist_eq, abs_lt] at he
      change binaryEntropy (μ[b | G] p) ≤ binaryEntropy (b p) + ε
      linarith [he.2]
    _ = _ := by rw [integral_add hbb (integrable_const ε)]; simp

theorem arcBitEntropyRate : PastBitSpec.arcBitEntropyRateStatement := by
  intro X Y ν D h hD
  apply le_antisymm _ (arcBitRate_lower h hD)
  refine le_iff_forall_pos_lt_add.mpr (fun η hη => ?_)
  let ε := η / 2
  have hε : 0 < ε := half_pos hη
  suffices hle : entropyRate (X.map (arcBits D)) ≤
      (∫ p, binaryEntropy (arcSuccessProbability ν D 0 p)
        ∂(productRealization Y ν : Measure Realization)) + ε from
    hle.trans_lt (add_lt_add_of_le_of_lt le_rfl (half_lt_self hη))

  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) 1) continuous_binaryEntropy.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (1 / δ))
  have hn0 : 0 < (n : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn)
  have hmesh : 1 / (n : ℝ) < δ := by
    have hh := (div_lt_iff₀ hδ).mp ((le_max_right 1 (1 / δ)).trans_lt hn)
    exact (div_lt_iff₀ hn0).mpr (by linarith [mul_comm δ (n : ℝ)])
  let k : ℕ+ := ⟨n+1, Nat.succ_pos n⟩
  let f : Circle → ℝ := fun v => ((rotateLaw v ν : Measure Circle) D).toReal
  have hf : Measurable f := measurable_rotationProbability ν hD
  have hfu (v : Circle) : f v ∈ Set.Icc (0 : ℝ) 1 := by
    change (rotateLaw v ν : Measure Circle).real D ∈ Set.Icc (0 : ℝ) 1
    exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  obtain ⟨Q, hQ, hQval⟩ := exists_mesh_coding hf hfu hn0
  change Circle → Fin (k : ℕ) at Q
  let μ : Measure Realization := (productRealization Y ν : Measure Realization)
  let b := arcSuccessProbability ν D 0
  let q0 : Realization → Fin (k : ℕ) := fun p => Q (p.1 0)
  let G := MeasurableSpace.comap q0 (inferInstance : MeasurableSpace (Fin (k : ℕ)))
  letI : MeasurableSpace Realization := Prod.instMeasurableSpace
  let r : Realization → ℝ := fun p => ((q0 p).val : ℝ) / n
  have heval : Measurable (fun y : Path Circle => y 0) := measurable_pi_apply (0 : ℤ)
  have hfst : Measurable (Prod.fst : Realization → Path Circle) := measurable_fst
  have hq0 : Measurable q0 := hQ.comp (heval.comp hfst)
  have hG : G ≤ Prod.instMeasurableSpace := hq0.comap_le
  have hr : Measurable[G] r :=
    (measurable_of_finite (fun j : Fin (k : ℕ) => (j.val : ℝ) / n)).comp
      (measurable_iff_comap_le.mpr le_rfl)
  have hb : Measurable b := hf.comp (heval.comp hfst)
  have hbmem : ∀ p, b p ∈ Set.Icc (0 : ℝ) 1 := arcProbability_mem ν D 0
  have hrl : r ≤ b := by
    intro p
    change ((Q (p.1 0)).val : ℝ) / n ≤ b p
    rw [hQval, div_le_iff₀ hn0, mul_comm (b p)]
    exact Nat.floor_le (mul_nonneg hn0.le (hbmem p).1)
  have hru (p : Realization) : b p ≤ r p + 1 / (n : ℝ) := by
    change b p ≤ ((Q (p.1 0)).val : ℝ) / n + 1 / (n : ℝ)
    rw [hQval, ← add_div, le_div_iff₀ hn0, mul_comm (b p)]
    exact (Nat.lt_floor_add_one _).le
  refine (quantized_arcBit_upper h hD (n := k) hQ).trans ?_
  exact integral_binaryEntropy_condExp_le_add μ hG hb hbmem hr
    (fun p => div_nonneg (Nat.cast_nonneg _) hn0.le) hmesh hclose hrl hru

theorem arcProbabilityPastMeasurable : PastBitSpec.arcProbabilityPastMeasurableStatement := by
  intro X Y ν D h hD i
  let U := productRealization Y ν
  let A := arcBits D ∘ multiplyPaths
  have hA : Measurable A := (measurable_arcBits hD).comp measurable_multiplyPaths
  have hb : Measurable (arcSuccessProbability ν D 0) :=
    (measurable_arcProbability_background ν hD 0).mono
      (measurable_fst : Measurable (Prod.fst : Realization → Path Circle)).comap_le le_rfl
  obtain ⟨b, hbm, hbe⟩ := binaryEntropy_condExp_eq_of_integral_eq (U : Measure Realization)
    (field_past_le hA 0) hb.aemeasurable (ae_of_all _ (arcProbability_mem ν D 0))
    ((arcBitRate_past h hD).symm.trans (arcBitEntropyRate h hD))
  let T : Realization → Realization := Prod.map (translate i) (translate i)
  have hT : MeasurePreserving T (U : Measure Realization) (U : Measure Realization) :=
    (measurePreserving_translate Y h.1 i).prod
      (measurePreserving_translate (iid ν) (stationary_iid ν) i)
  refine ⟨b ∘ T, ?_, ?_⟩
  · have hcomp : @Measurable Realization Realization (pastField A i) (pastField A 0) T := by
      apply measurable_iff_comap_le.mpr
      change (MeasurableSpace.comap (observedPath {j : ℤ | j < 0} A) MeasurableSpace.pi).comap T ≤
        MeasurableSpace.comap (observedPath {j : ℤ | j < i} A) MeasurableSpace.pi
      rw [MeasurableSpace.comap_comp]
      let restrict (z : {j : ℤ // j < i} → Bool) (j : {j : ℤ // j < 0}) : Bool :=
        z ⟨j.val + i, by omega⟩
      exact MeasurableSpace.comap_le_comap_of_eq_comp restrict
        (measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨j.val + i, by omega⟩ : {j : ℤ // j < i}))
        rfl
    exact hbm.comp hcomp
  · have he : arcSuccessProbability ν D 0 ∘ T = arcSuccessProbability ν D i := by
      funext p
      change ((rotateLaw (p.1 (0 + i)) ν : Measure Circle) D).toReal =
          ((rotateLaw (p.1 i) ν : Measure Circle) D).toReal
      rw [zero_add]
    change arcSuccessProbability ν D i =ᵐ[(U : Measure Realization)] b ∘ T
    exact (Filter.EventuallyEq.of_eq he.symm).trans (hT.quasiMeasurePreserving.ae_eq_comp hbe)

end

end ShiftLimits
