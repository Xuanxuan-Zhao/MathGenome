import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingChainCharge
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import Mathlib.MeasureTheory.Function.Floor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFactor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPinsker
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingChainCharge

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingDrawsSpec CodingRiskSpec
  CodingSelectionsSpec CodingVersionsSpec CodingChainChargeSpec
open ApEntropyDefsSpec ApInformation.Specs
open private exists_measurable_version from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFactor
open private law_eq_condExp from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
open private posteriorEntropy_integrable divergence_data from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation
open private sum_level_drops from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem lowerInformation_mono {Ω : Type*} [MeasurableSpace Ω]
    {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (a : ℕ+) {A B : Finset ℤ} (h : A ⊆ B) :
    lowerInformation O H a A ≤ lowerInformation O H a B := by
  apply sup_le_sup le_rfl
  refine iSup_le fun j => ?_
  exact le_iSup (fun k : B => MeasurableSpace.comap (letter O k.val ∘ P.D a) inferInstance)
    ⟨j.val, h j.prop⟩

private theorem lowerInformation_le_completed {Ω : Type*} [MeasurableSpace Ω]
    {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (a : ℕ+) (A : Finset ℤ) :
    lowerInformation O H a A ≤ P.toPrefixData.completedSpace := by
  refine sup_le (CodingModel.information_le_completed P.toPrefixData H) (iSup_le fun j => ?_)
  exact measurable_iff_comap_le.mp
    (((CodingObservable.letter_properties O j.val).1.comp_quasiMeasurePreserving
      (CodingObservable.dilation_nonsingular P a)).measurable')

private theorem completedPrefix_ae {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (t : Cutoff) (p : Ω → Prop) :
    (∀ᵐ x ∂CodingSeedSpec.completedPrefix P t, p x) ↔ ∀ᵐ x ∂P.M t, p x := by
  rw [ae_iff, ae_iff]
  constructor
  · intro h
    obtain ⟨s, hsub, hs, hnull⟩ := @exists_measurable_superset_of_null Ω P.completedSpace _ _ h
    rw [CodingSeed.completedPrefix_apply P t hs] at hnull
    exact measure_mono_null hsub hnull
  · intro h
    obtain ⟨s, hsub, hs, hnull⟩ := exists_measurable_superset_of_null h
    exact measure_mono_null hsub ((CodingSeed.completedPrefix_apply P t hs.nullMeasurableSet).trans hnull)

private theorem readable_completed {Ω β : Type*} [mΩ : MeasurableSpace Ω] [mβ : MeasurableSpace β]
    {P : @PrefixData Ω mΩ} {K : MeasurableSpace Ω} {f : Ω → β}
    (hm : K ≤ @PrefixData.completedSpace Ω mΩ P)
    (hf : @PrefixData.Readable Ω mΩ P β mβ K f) :
    Measurable[@PrefixData.completedSpace Ω mΩ P] f := by
  letI : MeasurableSpace Ω := mΩ
  intro s hs
  obtain ⟨B, hB, he⟩ := hf hs
  exact NullMeasurableSet.congr (hm B hB) he.symm

section Decoder

variable {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype α] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K F G : MeasurableSpace Ω} {C : Ω → α}

private theorem decoder_functions {μ₀ : Measure Ω} {Y : Ω → ℝ}
    (hY : EventuallyMeasurable (K ⊔ MeasurableSpace.comap C inferInstance) (ae μ₀) Y)
    (hb : ∀ x, |Y x| ≤ 1) :
    ∃ g : α → Ω → ℝ, (∀ a, Measurable[K] (g a)) ∧ (∀ a x, |g a x| ≤ 1) ∧
      Y =ᵐ[μ₀] fun x => g (C x) x := by
  let f : Ω → Ω × α := fun x => (x, C x)
  have hf : (K.prod (inferInstance : MeasurableSpace α)).comap f =
      K ⊔ MeasurableSpace.comap C inferInstance := by
    rw [MeasurableSpace.comap_prodMk]
    change K.comap id ⊔ MeasurableSpace.comap C inferInstance = _
    rw [MeasurableSpace.comap_id]
  obtain ⟨Y', hm, he⟩ := exists_measurable_version hY
  rw [← hf] at hm
  letI : MeasurableSpace (Ω × α) := K.prod inferInstance
  obtain ⟨g, hg, hEq⟩ := hm.exists_eq_measurable_comp
  refine ⟨fun a x => max (-1) (min 1 (g (x, a))), fun a => ?_, fun a x => ?_, ?_⟩
  · exact measurable_const.max (measurable_const.min
      (hg.comp ((@measurable_id Ω K).prodMk measurable_const)))
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · filter_upwards [he] with x hx
    rw [← show Y' x = g (x, C x) from congrFun hEq x, ← hx,
      min_eq_right (abs_le.mp (hb x)).2, max_eq_right (abs_le.mp (hb x)).1]

private theorem condExp_decoder (hKF : K ≤ F) (hF : F ≤ m) (hC : Measurable[m] C)
    {g : α → Ω → ℝ} (hg : ∀ a, Measurable[K] (g a)) (hb : ∀ a x, |g a x| ≤ 1) :
    μ[(fun x => g (C x) x) | F] =ᵐ[μ]
      fun x => ∑ a, (@conditionalLaw _ _ m μ F C x a) * g a x := by
  classical
  letI : MeasurableSpace Ω := m
  let f (a : α) : Ω → ℝ := (C ⁻¹' {a}).indicator 1
  have hfi (a : α) : Integrable (f a) μ := (integrable_const (1 : ℝ)).indicator (hC (measurableSet_singleton a))
  have hmul (a : α) : Integrable (g a * f a) μ := by
    apply Integrable.of_bound
      (((hg a).mono (hKF.trans hF) le_rfl).mul
        (measurable_const.indicator (hC (measurableSet_singleton a)))).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      change ‖g a x * f a x‖ ≤ 1
      by_cases hx : C x = a
      · simpa [f, hx, Real.norm_eq_abs] using hb a x
      · simp [f, hx]
  have hy : (fun x => g (C x) x) = ∑ a, g a * f a := by
    ext x
    rw [Finset.sum_apply, Finset.sum_eq_single (C x)]
    · simp [f]
    · intro a _ ha
      simp [f, Ne.symm ha]
    · simp
  rw [hy]
  refine (condExp_finsetSum (fun a _ => hmul a) F).trans ?_
  have he (a : α) : μ[g a * f a | F] =ᵐ[μ] fun x => @conditionalLaw _ _ m μ F C x a * g a x := by
    refine (condExp_mul_of_stronglyMeasurable_left ((hg a).mono hKF le_rfl).stronglyMeasurable
      (hmul a) (hfi a)).trans ?_
    filter_upwards [law_eq_condExp (G := F) (μ := μ) hC a] with x hx
    change g a x * μ[f a | F] x = _
    rw [← show @conditionalLaw _ _ m μ F C x a = μ[f a | F] x from hx, mul_comm]
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [Finset.sum_apply, hx]

private theorem conditional_charge_step (hKF : K ≤ F) (hFG : F ≤ G) (hG : G ≤ m)
    (hC : Measurable[m] C) {Y : Ω → ℝ} {g : α → Ω → ℝ}
    (hg : ∀ a, Measurable[K] (g a)) (hb : ∀ a x, |g a x| ≤ 1)
    (hY : Y =ᵐ[μ] fun x => g (C x) x) :
    ∀ᵐ x ∂μ,
      μ[(fun z => (μ[Y | G] z - μ[Y | F] z) ^ 2) | K] x ∈ Set.Icc 0
        (2 * (μ[@posteriorEntropy _ _ m μ F C | K] x - μ[@posteriorEntropy _ _ m μ G C | K] x)) := by
  letI : MeasurableSpace Ω := m
  have hF := hFG.trans hG
  let D := fun x => (@posteriorDivergence _ _ m μ F G C x).toReal
  let E := fun x => @posteriorEntropy _ _ m μ F C x - @posteriorEntropy _ _ m μ G C x
  let sq := fun z => (μ[Y | G] z - μ[Y | F] z) ^ 2
  obtain ⟨hD, hDreal, _⟩ := divergence_data (μ := μ) hFG hG hC
  have hgF := (condExp_congr_ae (m := F) hY).trans (condExp_decoder hKF hF hC hg hb)
  have hgG := (condExp_congr_ae (m := G) hY).trans (condExp_decoder (hKF.trans hFG) hG hC hg hb)
  have hsq : sq ≤ᵐ[μ] (fun x => 2 * D x) := by
    filter_upwards [hgF, hgG, hDreal,
      OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hF hC,
      OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG hC] with x hf hh hd hq hp
    have h := expectationDifference_sq_le_two_relativeEntropy hp hq (fun a => g a x)
      (fun a => by simpa only [Real.norm_eq_abs] using hb a x)
    simp only [tsum_fintype, smul_eq_mul, Real.norm_eq_abs, sq_abs] at h
    change _ ≤ 2 * @posteriorDivergence _ _ m μ F G C x at h
    rw [hd, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← hf, ← hh] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp h
  have hsqInt : Integrable sq μ := by
    have hG' : Measurable[m] (μ[Y | G]) := stronglyMeasurable_condExp.measurable.mono hG le_rfl
    have hF' : Measurable[m] (μ[Y | F]) := stronglyMeasurable_condExp.measurable.mono hF le_rfl
    refine (hD.const_mul 2).mono ((hG'.sub hF').pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hsq] with x hx
    change |sq x| ≤ |2 * D x|
    rw [abs_of_nonneg (show 0 ≤ sq x from sq_nonneg _),
      abs_of_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)]
    exact hx
  let fields : ℕ → MeasurableSpace Ω := fun j => if j = 0 then F else G
  have htel := (ApInformation.conditionalDivergenceTelescope μ (K := K) fields 1
    (by simpa [fields] using hKF) (by
      intro j hj
      obtain rfl : j = 0 := by omega
      simpa [fields] using hFG)
    (by simpa [fields] using hG) hC).2
  have ht : μ[D | K] =ᵐ[μ] (μ[@posteriorEntropy _ _ m μ F C | K] - μ[@posteriorEntropy _ _ m μ G C | K]) := by
    exact (by simpa [fields, D, E] using htel :
      μ[D | K] =ᵐ[μ] μ[E | K]).trans
        (condExp_sub (posteriorEntropy_integrable hF hC) (posteriorEntropy_integrable hG hC) K)

  have he := condExp_mono (m := K) hsqInt (hD.const_mul 2) hsq
  filter_upwards [condExp_nonneg (μ := μ) (m := K)
      (Eventually.of_forall fun x => sq_nonneg (μ[Y | G] x - μ[Y | F] x)),
    he, condExp_smul (μ := μ) (2 : ℝ) D K, ht] with x hn hu hs hx
  refine ⟨hn, ?_⟩
  change μ[sq | K] _ ≤ _ at hu
  change μ[sq | K] _ ≤ μ[(fun z => 2 * D z) | K] _ at hu
  rw [show (fun z => 2 * D z) = (2 : ℝ) • D from rfl, hs, Pi.smul_apply,
    smul_eq_mul, hx, Pi.sub_apply] at hu
  exact hu

end Decoder

private theorem measurable_posteriorEntropy {Ω α : Type*} [m : MeasurableSpace Ω] [Countable α]
    (μ : @Measure Ω m) (F : MeasurableSpace Ω) (C : Ω → α) :
    Measurable[F] (@posteriorEntropy _ _ m μ F C) := by
  letI : MeasurableSpace Ω := F
  change Measurable[F] (fun x => (∑' a, ENNReal.ofReal
    (Real.negMulLog (@conditionalLaw _ _ m μ F C x a))).toReal)
  exact (Measurable.tsum fun a => ENNReal.measurable_ofReal.comp
    (Real.continuous_negMulLog.measurable.comp
      (@OrdinaryV89.conditionalLaw_measurable α Ω m μ F C a))).ennreal_toReal

theorem pointwiseCharge : PointwiseCharge := by
  classical
  intro Ω m P O η seed H C₀ b d hH
  let a := b * d
  let μ := CodingSeedSpec.completedPrefix P.toPrefixData seed.T₀
  let M := P.toPrefixData.completedSpace
  let K := @initial Ω m P H
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability P.toPrefixData seed.T₀
  let F := lowerInformation O H a
  let E := fun A : Finset ℤ =>
    μ[@posteriorEntropy _ _ M μ (F A) seed.message | K]
  have hKm : K ≤ M := CodingModel.information_le_completed P.toPrefixData H
  have hF (A : Finset ℤ) : F A ≤ M := lowerInformation_le_completed O H a A
  have hK (A : Finset ℤ) : K ≤ F A := le_sup_left
  have hEmpty : F ∅ = K := by simp [F, lowerInformation, K]
  have hmsg : Measurable[M] seed.message := readable_completed le_rfl seed.message_readable
  have hStep (A B : Finset ℤ) (i : Fin seed.n) :
      ∀ᵐ x ∂μ, A ⊆ B → increment O seed H a i A B x ∈
        Set.Icc 0 (2 * (E A x - E B x)) := by
    by_cases hAB : A ⊆ B
    · have hRead : EventuallyMeasurable (decoderInformation P.toPrefixData seed.F₀ seed.message)
          (ae P.toPrefixData.reference) (fun x => seed.Y x i) :=
        (measurable_pi_apply i).comp_eventuallyMeasurable seed.decoder_readable
      obtain ⟨g, hg, hgb, he⟩ := decoder_functions hRead (fun x => seed.word_bound x i)
      have heμ := (@completedPrefix_ae Ω m P.toPrefixData seed.T₀ _).2
        ((CodingModel.prefix_absolutelyContinuous P.toPrefixData seed.T₀).ae_le he)
      exact (conditional_charge_step (m := M) (μ := μ) (hK A) (lowerInformation_mono O H a hAB)
        (hF B) hmsg (fun c => (hg c).mono (CodingInvariant.lowPrimeMonotone P.toPrefixData hH) le_rfl) hgb heμ).mono
          (fun _ hx _ => hx)
    · exact Eventually.of_forall fun _ hx => (hAB hx).elim
  have hSteps : ∀ᵐ x ∂μ, ∀ A B i, A ⊆ B →
      increment O seed H a i A B x ∈ Set.Icc 0 (2 * (E A x - E B x)) :=
    ae_all_iff.mpr fun A => ae_all_iff.mpr fun B => ae_all_iff.mpr (hStep A B)
  have hNonneg : ∀ᵐ x ∂μ, ∀ A, 0 ≤ E A x :=
    ae_all_iff.mpr fun A => condExp_nonneg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hStart : E ∅ =ᵐ[μ] @posteriorEntropy _ _ M μ K seed.message := by
    dsimp only [E]
    rw [hEmpty]
    exact (condExp_of_stronglyMeasurable hKm
      (@measurable_posteriorEntropy Ω _ M _ μ K seed.message).stronglyMeasurable
      (posteriorEntropy_integrable (m := M) (μ := μ) hKm hmsg)).eventuallyEq
  apply (@completedPrefix_ae Ω m P.toPrefixData seed.T₀ _).1
  filter_upwards [hSteps, hNonneg, hStart] with x hsteps hnon hstart
  intro w ξ
  let y := upperSample P b d x
  let I := seedWindow P seed.T₀ H y ξ
  let sc := positionScore P H C₀ w y
  let S := I.image sc
  let A (s : ℝ) := I.filter (fun j => s < sc j)
  let B (s : ℝ) := I.filter (fun j => s ≤ sc j)
  let weight (i : Fin seed.n) := lowerWeight P seed.π₀ seed.wIn i x
  let J (s : ℝ) (i : Fin seed.n) := retained P H C₀ w b d y I s i
  let cost (s : ℝ) (i : Fin seed.n) :=
    if J s i then weight i * increment O seed H a i (A s) (B s) x else 0
  have hAB (s : ℝ) : A s ⊆ B s := fun j hj => by
    have h := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨h.1, h.2.le⟩
  have hweight (i : Fin seed.n) : weight i ∈ Set.Icc 0 seed.M₀ :=
    seed.weight_bounds _
  have hcost (s : ℝ) (i : Fin seed.n) : 0 ≤ cost s i := by
    by_cases hi : J s i
    · simpa only [cost, if_pos hi] using
        mul_nonneg (hweight i).1 (hsteps _ _ i (hAB s)).1
    · simp [cost, hi]
  have hM : 0 ≤ seed.M₀ := zero_le_one.trans seed.M₀_ge_one
  have hbound (s : ℝ) :
      ∑ i, cost s i ≤ 2 * seed.M₀ * (E (A s) x - E (B s) x) := by
    by_cases h : ∃ i, J s i
    · obtain ⟨i, hi⟩ := h
      have hu (k : Fin seed.n) (hk : k ≠ i) : ¬ J s k := by
        intro hJ
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · exact hi.2 k hlt hJ.1
        · exact hJ.2 i hgt hi.1
      rw [Finset.sum_eq_single i (fun k _ hk => if_neg (hu k hk)) (by simp), if_pos hi]
      calc
        _ ≤ seed.M₀ * increment O seed H a i (A s) (B s) x :=
          mul_le_mul_of_nonneg_right (hweight i).2 (hsteps _ _ i (hAB s)).1
        _ ≤ seed.M₀ * (2 * (E (A s) x - E (B s) x)) :=
          mul_le_mul_of_nonneg_left (hsteps _ _ i (hAB s)).2 hM
        _ = _ := by ring
    · simp only [cost, not_exists.mp h, if_false, Finset.sum_const_zero]
      have hdrop : 0 ≤ 2 * (E (A s) x - E (B s) x) := by
        let i : Fin seed.n := ⟨0, seed.n_pos⟩
        exact (hsteps _ _ i (hAB s)).1.trans (hsteps _ _ i (hAB s)).2
      rw [mul_right_comm (2 : ℝ)]
      exact mul_nonneg hdrop hM
  let U := fun T : Finset ℝ => I.filter (fun j => sc j ∈ T)
  have hU (s : ℝ) :
      U (S.filter (s < ·)) = A s ∧ U (S.filter (s ≤ ·)) = B s := by
    constructor <;> ext j <;> simp only [U, A, B, Finset.mem_filter]
    · exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_image_of_mem _ h.1, h.2⟩⟩
    · exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_image_of_mem _ h.1, h.2⟩⟩
  have htel : ∑ s ∈ S, (E (A s) x - E (B s) x) = E ∅ x - E I x := by
    have hfull : U S = I := by
      ext j
      exact Finset.mem_filter.trans ⟨And.left, fun hj => ⟨hj, Finset.mem_image_of_mem _ hj⟩⟩
    simpa only [(fun s => (hU s).1), (fun s => (hU s).2), hfull,
      show U ∅ = ∅ by simp [U]] using sum_level_drops S (fun T => E (U T) x)
  change (∑ s ∈ S, ∑ i, cost s i) ∈ Set.Icc 0 _
  refine ⟨Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => hcost s i, ?_⟩
  calc
    _ ≤ ∑ s ∈ S, 2 * seed.M₀ * (E (A s) x - E (B s) x) :=
      Finset.sum_le_sum fun s _ => hbound s
    _ = 2 * seed.M₀ * (E ∅ x - E I x) := by rw [← Finset.mul_sum, htel]
    _ ≤ 2 * seed.M₀ * @posteriorEntropy _ _ M μ K seed.message x := by
      rw [← hstart]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hnon I)) (by positivity)

private theorem lintegral_completedPrefix {Ω : Type*} [m : MeasurableSpace Ω]
    (P : PrefixData Ω) (t : Cutoff) {f : Ω → ℝ≥0∞} (hf : Measurable[P.completedSpace] f) :
    (∫⁻ x, f x ∂CodingSeedSpec.completedPrefix P t) = ∫⁻ x, f x ∂P.M t := by
  have hle : P.completedSpace ≤ inferInstanceAs
      (MeasurableSpace (NullMeasurableSpace Ω (P.M t))) := by
    rintro S ⟨B, hB, he⟩
    exact ⟨B, hB, (CodingModel.prefix_absolutelyContinuous P t).ae_le he⟩
  have hid : Measurable[P.completedSpace, m] (id : Ω → Ω) :=
    fun _ h => h.nullMeasurableSet
  have hmap : @Measure.map Ω Ω P.completedSpace m id (CodingSeedSpec.completedPrefix P t) =
      P.M t := by
    apply Measure.ext
    intro S hS
    rw [Measure.map_apply hid hS]
    exact CodingSeed.completedPrefix_apply P t (hS.nullMeasurableSet)
  have hfbase : AEMeasurable f (P.M t) :=
    (show NullMeasurable f (P.M t) from hf.mono hle le_rfl).aemeasurable
  have hm : AEMeasurable f (@Measure.map Ω Ω P.completedSpace m id
      (CodingSeedSpec.completedPrefix P t)) := hmap.symm ▸ hfbase
  exact (@lintegral_map' Ω Ω P.completedSpace m (CodingSeedSpec.completedPrefix P t)
    f id hm hid.aemeasurable).symm.trans (congrArg (fun ν => ∫⁻ x, f x ∂ν) hmap)


open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

theorem chainCharge : ChainCharge := by
  classical
  intro Ω m P O η seed C₀ D₀ hD hCD
  have hzero : 0 ∈ offsets seed.n := by
    simp [offsets, seed.n_pos]
  filter_upwards [CodingOverlap.unbiasedWeights (offsets seed.n) hzero C₀ D₀ hD hCD,
    CodingBins.validDraws C₀ D₀ hD hCD,
    logHeight_atTop.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop seed.F₀] with H hW hvalid hL hH
  intro b hb
  have hθ : 0 ≤ markProbability H D₀ := (CodingDraws.markProbability_mem_Icc hL hD).1
  letI : IsProbabilityMeasure (auxiliaryLaw H) := hvalid.2.2.2.2.2.1
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  let μ := CodingSeedSpec.completedPrefix P.toPrefixData seed.T₀
  let M := P.toPrefixData.completedSpace
  let K := @initial Ω m P H
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability P.toPrefixData seed.T₀
  let entropyAt := @posteriorEntropy _ _ M μ K seed.message
  have hk : K ≤ M := CodingModel.information_le_completed P.toPrefixData H
  have hmsg : Measurable[M] seed.message := readable_completed le_rfl seed.message_readable
  have hM : 0 ≤ 2 * seed.M₀ := mul_nonneg (by norm_num) (zero_le_one.trans seed.M₀_ge_one)
  have hbase : (∫⁻ x, ENNReal.ofReal (2 * seed.M₀ * entropyAt x) ∂P.M seed.T₀) ≤
      ENNReal.ofReal (2 * seed.M₀ * seed.K₀) := by
    have hm := (@measurable_posteriorEntropy Ω _ M _ μ K seed.message).mono hk le_rfl
    have hchange := lintegral_completedPrefix P.toPrefixData seed.T₀
      (f := fun x => ENNReal.ofReal (2 * seed.M₀ * entropyAt x))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hm))
    have hInt : Integrable[M] (fun x => 2 * seed.M₀ * entropyAt x) μ :=
      (posteriorEntropy_integrable (m := M) (μ := μ) hk hmsg).const_mul (2 * seed.M₀)
    have hIntEq := @ofReal_integral_eq_lintegral_ofReal Ω M μ _ hInt
      (Eventually.of_forall (fun x => show 0 ≤ 2 * seed.M₀ * entropyAt x from
        mul_nonneg hM ENNReal.toReal_nonneg))
    rw [← hchange, ← hIntEq, integral_const_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM)
    let msg := seed.message
    have hfin (F : MeasurableSpace Ω) :
        @conditionalEntropy _ _ M μ F msg ≠ ⊤ :=
      @conditionalEntropy_ne_top_of_finite _ Ω _ M μ _ F msg
    calc
      _ = @conditionalEntropyReal _ _ M μ K msg :=
        (@conditionalEntropyReal_eq_integral _ Ω _ M μ K hk msg (hfin K)).symm
      _ ≤ seed.K₀ := ENNReal.toReal_mono (hfin (P.toPrefixData.lowPrimeInformation seed.F₀))
        (ApEntropy.conditioningDecreases (m := M) μ (CodingInvariant.lowPrimeMonotone P.toPrefixData hH) hk hmsg)
  have hfixed (d : ℕ) (hd : d ∈ auxiliaryFactors H) (hdpos : 0 < d) :
      (∫⁻ x, ∫⁻ ξ, ∫⁻ w,
        ENNReal.ofReal (selectionWeight P H C₀ D₀ w b ⟨d, hdpos⟩ seed.n
          (upperSample P b ⟨d, hdpos⟩ x) * charge O seed H C₀ b ⟨d, hdpos⟩ x w ξ)
          ∂marksLaw H C₀ D₀ ∂offsetLaw ∂P.M seed.T₀) ≤
        ENNReal.ofReal (2 * seed.M₀ * seed.K₀) := by
    refine le_trans (lintegral_mono_ae ?_) hbase
    filter_upwards [pointwiseCharge O seed H C₀ b ⟨d, hdpos⟩ hH] with x hx
    let y := upperSample P b ⟨d, hdpos⟩ x
    let W := fun w => selectionWeight P H C₀ D₀ w b ⟨d, hdpos⟩ seed.n y
    let c := 2 * seed.M₀ * entropyAt x
    have hW0 (w : Marks H C₀) : 0 ≤ W w := by
      unfold W selectionWeight CodingHitsSpec.rowWeight
      refine Finset.prod_nonneg fun j _ => ?_
      unfold CodingHitsSpec.hitWeight CodingHitsSpec.markAverage
      split_ifs
      · norm_num
      · exact div_nonneg (Finset.sum_nonneg fun p _ =>
          div_nonneg (by split_ifs <;> norm_num) hθ) (Nat.cast_nonneg _)
    have hW1 : ∫ w, W w ∂marksLaw H C₀ D₀ = 1 :=
      (hW b.val d hb hd (P.z y)).2
    have hWi : Integrable W (marksLaw H C₀ D₀) := by
      by_contra hi
      simp [integral_undef hi] at hW1
    have hmarks : (∫⁻ w, ENNReal.ofReal (W w) ∂marksLaw H C₀ D₀) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hWi (Eventually.of_forall hW0), hW1]
      simp
    have hξ (ξ : ℝ) :
        (∫⁻ w, ENNReal.ofReal (W w * charge O seed H C₀ b ⟨d, hdpos⟩ x w ξ)
          ∂marksLaw H C₀ D₀) ≤ ENNReal.ofReal c := by
      calc
        _ ≤ ∫⁻ w, ENNReal.ofReal (W w * c) ∂marksLaw H C₀ D₀ :=
          lintegral_mono fun w => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hx w ξ).2 (hW0 w))
        _ = _ := by
          simp_rw [ENNReal.ofReal_mul (hW0 _)]
          have hwm : AEMeasurable (fun w => ENNReal.ofReal (W w)) (marksLaw H C₀ D₀) :=
            ENNReal.measurable_ofReal.comp_aemeasurable hWi.aemeasurable
          rw [lintegral_mul_const'' _ hwm, hmarks, one_mul]
    exact (lintegral_mono hξ).trans_eq (by simp [c])
  unfold meanCharge
  apply (le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2 * seed.M₀ * seed.K₀)) ?_))
    (by simp)
  have hs : ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
    rw [ae_iff]
    change auxiliaryLaw H {d : ℕ | d ∉ auxiliaryFactors H} = 0
    simp only [auxiliaryLaw, Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply]
    apply smul_eq_zero_of_right
    exact Finset.sum_eq_zero fun d hd => by simp [hd]
  filter_upwards [hs] with d hd
  rw [dite_eq_left (auxiliaryFactor_pos hd)]
  exact hfixed d hd (auxiliaryFactor_pos hd)

open private measurable_from_finset from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

/-- Sum over score levels by using the least index at each level. -/
private theorem measurable_level_sum {X : Type*} [MeasurableSpace X]
    {I : X → Finset ℤ} {sc : X → ℤ → ℝ} {f : X → Finset ℤ → ℝ → ℝ}
    (hI : Measurable I) (hsc : ∀ j, Measurable (fun x => sc x j))
    (hf : ∀ A j, Measurable fun x => f x A (sc x j)) :
    Measurable (fun x => ∑ s ∈ (I x).image (sc x), f x (I x) s) := by
  classical
  refine measurable_from_finset I hI (fun A x => ∑ s ∈ A.image (sc x), f x A s) ?_
  intro A
  let rep (x : X) (j : ℤ) := ∀ k ∈ A, k < j → sc x k ≠ sc x j
  have hrep (j : ℤ) : MeasurableSet {x : X | rep x j} := by
    have he : {x : X | rep x j} = ⋂ k : A, {x | k.val < j → sc x k.val ≠ sc x j} := by
      ext x
      simp only [rep, Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
    rw [he]
    apply MeasurableSet.iInter
    intro k
    by_cases hk : k.val < j
    · have hn : MeasurableSet {x : X | sc x k.val ≠ sc x j} :=
        (measurableSet_eq_fun (hsc k.val) (hsc j)).compl
      simpa only [hk, true_implies] using hn
    · simp [hk]
  have he (x : X) : ∑ s ∈ A.image (sc x), f x A s =
      ∑ j ∈ A, if rep x j then f x A (sc x j) else 0 := by
    let B := A.filter (rep x)
    have himage : B.image (sc x) = A.image (sc x) := by
      ext s
      constructor
      · rintro hs
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1
      · intro hs
        obtain ⟨j, hj, hjs⟩ := Finset.mem_image.mp hs
        let G := A.filter (fun k => sc x k = s)
        have hG : G.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjs⟩⟩
        let k := G.min' hG
        have hk : k ∈ G := Finset.min'_mem G hG
        refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, ?_⟩,
          (Finset.mem_filter.mp hk).2⟩
        intro l hl hlt heq
        exact (not_lt_of_ge (Finset.min'_le G l (Finset.mem_filter.mpr
          ⟨hl, heq.trans (Finset.mem_filter.mp hk).2⟩))) hlt
    rw [← himage, Finset.sum_image, Finset.sum_filter]
    intro i hi j hj hij
    obtain ⟨hi, hri⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hrj⟩ := Finset.mem_filter.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (hrj i hi h hij).elim
    · exact h
    · exact (hri j hj h hij.symm).elim
  simp_rw [he]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (hrep j) (hf A j) measurable_const

set_option maxHeartbeats 800000 in
/-- The selected charge is measurable for the common completion of the sample
and the Borel structures of the two continuous draws. -/
theorem measurable_charge {Ω : Type*} [m : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) {η : ℝ} (seed : Seed O η) (H : ℕ) (C₀ : ℝ) (b d : ℕ+) :
    Measurable[P.toPrefixData.completedSpace.prod inferInstance]
      (fun v : Ω × Marks H C₀ × ℝ => charge O seed H C₀ b d v.1 v.2.1 v.2.2) := by
  classical
  let X := Ω × Marks H C₀ × ℝ
  letI : MeasurableSpace X := P.toPrefixData.completedSpace.prod inferInstance
  let y := fun v : X => upperSample P b d v.1
  let I := fun v : X => seedWindow P seed.T₀ H (y v) v.2.2
  let sc := fun (v : X) j => positionScore P H C₀ v.2.1 (y v) j
  have hy : Measurable y :=
    ((P.measurable_D (b * d)).mono (fun _ h => h.nullMeasurableSet) le_rfl).comp measurable_fst
  have hz := P.measurable_z.comp hy
  have hu := ((P.measurable_u.comp hy).div_const seed.T₀.val).const_mul (H : ℝ)
  have hξ : Measurable (fun v : X => v.2.2) := measurable_snd.comp measurable_snd
  have hw : Measurable (fun v : X => v.2.1) := measurable_fst.comp measurable_snd
  have hI : Measurable I :=
    (measurable_of_countable (fun q : ℤ × ℤ => Finset.Ico q.1 q.2)).comp
      ((Int.measurable_ceil.comp (hu.neg.mul hξ)).prodMk
        (Int.measurable_ceil.comp (hu.mul (measurable_const.sub hξ))))
  have hplus (c : ProfiniteInt) : Measurable (fun z : ProfiniteInt => z + c) :=
    (continuous_id.add continuous_const).measurable
  have hsc (j : ℤ) : Measurable (fun v => sc v j) := by
    have hv : Measurable (fun v : X => (v.2.1, P.z (y v) + (j : ProfiniteInt))) :=
      hw.prodMk ((hplus _).comp hz)
    exact @Measurable.comp X (Marks H C₀ × ProfiniteInt) ℝ _ _ _
      (fun q => CodingDrawsSpec.score H C₀ q.1 q.2)
      (fun v => (v.2.1, P.z (y v) + (j : ProfiniteInt)))
      (CodingDraws.measurable_score H C₀) hv
  have hdiv (p : ↥(pool H C₀)) (c : ProfiniteInt) :
      MeasurableSet {v : X | ProfiniteInt.Divides p.val.val (P.z (y v) + c)} :=
    ((ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet).preimage ((hplus c).comp hz)
  have hweight (i : Fin seed.n) :
      Measurable fun v : X => lowerWeight P seed.π₀ seed.wIn i v.1 :=
    (CodingWeight.measurable_weight seed.π₀ seed.wIn).comp
      ((hplus (i.val : ProfiniteInt)).comp
        ((P.measurable_z.mono (fun _ h => h.nullMeasurableSet) le_rfl).comp measurable_fst))
  have hinc (i : Fin seed.n) (A B : Finset ℤ) :
      Measurable fun v : X => increment O seed H (b * d) i A B v.1 := by
    have h : Measurable[initial P H] (increment O seed H (b * d) i A B) := by
      unfold increment
      exact stronglyMeasurable_condExp.measurable
    exact (h.mono (CodingModel.information_le_completed P.toPrefixData H) le_rfl).comp
      measurable_fst
  let f (v : X) (A : Finset ℤ) (s : ℝ) : ℝ := ∑ i : Fin seed.n,
    if retained P H C₀ v.2.1 b d (y v) A s i then
      lowerWeight P seed.π₀ seed.wIn i v.1 *
        increment O seed H (b * d) i (A.filter (fun k => s < sc v k))
          (A.filter (fun k => s ≤ sc v k)) v.1
    else 0
  change Measurable (fun v : X => ∑ s ∈ (I v).image (sc v), f v (I v) s)
  refine measurable_level_sum hI hsc (f := f) ?_
  intro A j
  let g := fun v : X => A.filter (fun k => sc v k = sc v j)
  let U := fun v : X => A.filter (fun k => sc v j < sc v k)
  let V := fun v : X => A.filter (fun k => sc v j ≤ sc v k)
  have hg : Measurable g := measurable_finset_iff.mpr fun k => by
    simpa only [g, Finset.mem_filter] using measurable_const.and ((hsc k).eq (hsc j))
  have hU : Measurable U := measurable_finset_iff.mpr fun k => by
    simpa only [U, Finset.mem_filter] using measurable_const.and ((hsc j).lt (hsc k))
  have hV : Measurable V := measurable_finset_iff.mpr fun k => by
    simpa only [V, Finset.mem_filter] using measurable_const.and ((hsc j).le' (hsc k))
  have hp (p : ↥(pool H C₀)) : MeasurableSet
      {v : X | p ∈ primesAtLevel P H C₀ v.2.1 (y v) A (sc v j)} := by
    apply measurableSet_setOfPred.mpr
    change Measurable (fun v => p ∈ if h : (g v).Nonempty then
      positivePrimes P H C₀ v.2.1 (y v) ((g v).min' h) else ∅)
    refine measurable_from_finset g hg (fun B v =>
      p ∈ if h : B.Nonempty then positivePrimes P H C₀ v.2.1 (y v) (B.min' h) else ∅) ?_
    intro B
    by_cases hb : B.Nonempty
    · simp only [hb, dite_eq_left, positivePrimes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (measurable_const.lt ((measurable_pi_apply p).comp hw)).and
        (measurableSet_setOfPred.mp (hdiv p (B.min' hb : ProfiniteInt)))
    · simp [hb]
  have hhit (i : Fin seed.n) : MeasurableSet {v : X |
      (primesAtLevel P H C₀ v.2.1 (y v) A (sc v j) ∩
        CodingHitsSpec.hitPrimes H C₀ b.val d.val (P.z (y v)) (i.val : ℤ)).Nonempty} := by
    simp only [Finset.Nonempty, Finset.mem_inter, Set.ofPred_exists, Set.ofPred_and]
    apply MeasurableSet.iUnion
    intro p
    refine (hp p).inter ?_
    simp only [CodingHitsSpec.hitPrimes, CodingHitsSpec.eligiblePrimes, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.ofPred_and]
    exact (MeasurableSet.const _).inter (hdiv p _)
  have hj (i : Fin seed.n) : MeasurableSet
      {v : X | retained P H C₀ v.2.1 b d (y v) A (sc v j) i} := by
    simp only [retained, Set.ofPred_and, Set.ofPred_forall]
    exact (hhit i).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ : k < i => (hhit k).compl)
  dsimp only [f]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (hj i)
    ((hweight i).mul (measurable_from_finset U hU _ fun B =>
      measurable_from_finset V hV _ (hinc i B))) measurable_const

open CodingTransportSpec (aeClosure)
open private le_aeClosure closure_sup closure_invariant_sup from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport

/-- Pulling back the fixed upper information gives the lower information modulo
the common null sets, after adjoining any finite revealed word. -/
theorem lowerInformation_eq_pullback {Ω : Type*} [m : MeasurableSpace Ω]
    {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (a : ℕ+) (A : Finset ℤ) :
    aeClosure P.toPrefixData.reference ((finiteInformation O H A).comap (P.D a)) =
      lowerInformation O H a A := by
  let Q := @PrefixModel.toPrefixData Ω m P
  let L := @initial Ω m P H
  let D := @PrefixData.D Ω m Q a
  let ν := @PrefixData.reference Ω m Q
  let B := ⨆ j : A, MeasurableSpace.comap (@letter Ω m P O j.val ∘ D) inferInstance
  have hL : @aeClosure Ω m ν (L.comap D) = L :=
    (@CodingTransport.dilationInformation Ω m P a H).2.1
  have he : (@finiteInformation Ω m P O H A).comap D = L.comap D ⊔ B := by
    simp only [finiteInformation, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, L, B]
  have hi : @PrefixData.invariant Ω m Q ≤ L := le_sup_left
  have hsat : @aeClosure Ω m ν (L ⊔ B) = L ⊔ B :=
    @closure_invariant_sup Ω m Q (L ⊔ B) (hi.trans le_sup_left)
  change @aeClosure Ω m ν ((@finiteInformation Ω m P O H A).comap D) = L ⊔ B
  rw [he]
  change @aeClosure Ω m ν (_ ⊔ B) = L ⊔ B
  rw [← hsat]
  apply le_antisymm
  · apply @closure_sup Ω m
    · exact (@le_aeClosure Ω m ν _).trans (hL.le.trans (@le_aeClosure Ω m ν _))
    · exact @le_aeClosure Ω m ν B
  · apply @closure_sup Ω m
    · exact hL.ge
    · exact @le_aeClosure Ω m ν B

/-- With cutoff one the retained index is exactly the previously defined
selection in the unscaled window. -/
theorem retained_at_unit {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    (H : ℕ) (C₀ : ℝ) (w : Marks H C₀) (b d : ℕ+) (y : Ω) (ξ s : ℝ)
    {n : ℕ} (i : Fin n) :
    retained P H C₀ w b d y (seedWindow P ⟨1, zero_lt_one⟩ H y ξ) s i ↔
      CodingSelectionsSpec.Retained P H C₀ w b d i y ξ s := by
  have he : seedWindow P ⟨1, zero_lt_one⟩ H y ξ = window P H y ξ := by
    simp [seedWindow, window]
  rw [he]
  rfl

open private measurable_from_pieces from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem measurable_selectionWeight {Ω : Type*} [MeasurableSpace Ω]
    (P : PrefixModel Ω) (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ+) (n : ℕ) :
    Measurable (fun v : Ω × Marks H C₀ =>
      selectionWeight P H C₀ D₀ v.2 b d n (upperSample P b d v.1)) := by
  classical
  let X := Ω × Marks H C₀
  let z := fun v : X => P.z (upperSample P b d v.1)
  have hz : Measurable z := (P.measurable_z.comp (P.measurable_D (b * d))).comp measurable_fst
  unfold selectionWeight CodingHitsSpec.rowWeight
  apply Finset.measurable_prod
  intro h _
  let hits := fun v : X => CodingHitsSpec.hitPrimes H C₀ b.val d.val (z v) h
  have hhit : Measurable hits := measurable_finset_iff.mpr fun p => by
    simp only [hits, CodingHitsSpec.hitPrimes, CodingHitsSpec.eligiblePrimes, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hplus (c : ProfiniteInt) : Measurable (fun q : ProfiniteInt => q + c) :=
      (continuous_id.add continuous_const).measurable
    exact measurable_const.and
      (measurableSet_setOfPred.mp
        (((ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet).preimage
          ((hplus _).comp hz)))
  change Measurable (fun v : X => CodingHitsSpec.markAverage D₀ v.2 (hits v))
  refine measurable_from_pieces _ (fun B v => CodingHitsSpec.markAverage D₀ v.2 B)
    (fun B => hits ⁻¹' {B}) ?_ (fun _ => hhit (measurableSet_singleton _))
    (fun v => ⟨hits v, rfl⟩) (fun B v hv => by rw [show hits v = B from hv])
  intro B
  unfold CodingHitsSpec.markAverage
  by_cases hB : B = ∅
  · simp [hB]
  · simp only [hB, ite_false]
    apply Measurable.div_const
    refine Finset.measurable_sum _ fun p _ => Measurable.div_const ?_ _
    exact Measurable.ite (measurable_const.lt ((measurable_pi_apply p).comp measurable_snd)
      |> measurableSet_setOfPred.mpr) measurable_const measurable_const

/-- The entire integrand is jointly measurable in the completed sample and
the marks and window parameter. -/
theorem measurable_weightedCharge {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) {η : ℝ} (seed : Seed O η) (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ+) :
    Measurable[P.toPrefixData.completedSpace.prod inferInstance]
      (fun v : Ω × Marks H C₀ × ℝ =>
        selectionWeight P H C₀ D₀ v.2.1 b d seed.n (upperSample P b d v.1) *
          charge O seed H C₀ b d v.1 v.2.1 v.2.2) := by
  have h := measurable_selectionWeight P H C₀ D₀ b d seed.n
  have hm : Measurable[P.toPrefixData.completedSpace, ‹MeasurableSpace Ω›] (id : Ω → Ω) :=
    fun _ h => h.nullMeasurableSet
  exact (h.comp ((hm.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
    (measurable_charge O seed H C₀ b d)

end
end OrdinaryV89.CodingChainCharge
