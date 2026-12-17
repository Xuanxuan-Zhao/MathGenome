import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RecoveryBridge
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.CondDistrib
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.RecoveryBridge

open RecoveryBridgeSpecs
noncomputable section

open private observed_le_completion measurable_probEval conditionalLaw_map map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem observed_all {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (B : Ω → Path A) :
    observedField P B univ = completedField P (MeasurableSpace.comap B inferInstance) := by
  let R : Path A → (↑(univ : Set ℤ)) → A := fun x i => x i
  let S : ((↑(univ : Set ℤ)) → A) → Path A := fun x i => x ⟨i, mem_univ i⟩
  have hR : Measurable R := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℤ)
  have hS : Measurable S := measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i, mem_univ i⟩ : (univ : Set ℤ))
  change completedField P (MeasurableSpace.comap (R ∘ B) inferInstance) = _
  congr 1
  apply le_antisymm
  · exact (hR.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap B inferInstance] B)).comap_le
  · exact (hS.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap (R ∘ B) inferInstance] (R ∘ B))).comap_le

private theorem ae_probability_ext {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] (P : Measure Ω)
    {p q : Ω → ProbabilityMeasure E}
    (h : ∀ s, MeasurableSet s →
      (fun x => (p x : Measure E) s) =ᵐ[P] fun x => (q x : Measure E) s) :
    p =ᵐ[P] q := by
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet E)
  have hc : C.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hg : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace E) :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hp : IsPiSystem C := fun s hs t ht _ =>
    isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have : Countable C := hc.to_subtype
  have he : ∀ᵐ x ∂P, ∀ s : C, (p x : Measure E) s = (q x : Measure E) s :=
    ae_all_iff.mpr fun s : C => h s (le_of_eq hg _ (MeasurableSpace.measurableSet_generateFrom s.property))
  filter_upwards [he] with x hx
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_generate_finite C hg.symm hp (fun s hs => hx ⟨s, hs⟩) (by simp)

private theorem conditionalUnique {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ @completedField Ω mΩ P mΩ)
    {Y : Ω → E} {p q : Ω → ProbabilityMeasure E}
    (hp : @IsConditionalLaw Ω E mΩ _ P G Y p)
    (hq : @IsConditionalLaw Ω E mΩ _ P G Y q) : p =ᵐ[P] q := by
  change p =ᵐ[P.completion] q
  apply ae_probability_ext P.completion
  intro s hs
  let M := P.completion
  have hfin : IsFiniteMeasure M := ⟨measure_lt_top P univ⟩
  have hσ : SigmaFinite (M.trim hG) :=
    (@isFiniteMeasure_trim _ _ _ M hG hfin).toSigmaFinite
  have hp' := @measurable_probEval Ω E G _ p hp.1 s hs
  have hq' := @measurable_probEval Ω E G _ q hq.1 s hs
  exact (ae_eq_condLExp hG M (hσ := hσ) (fun x => (q x : Measure E) s) hp'
    (fun t ht => (hp.2 s hs t ht).trans (hq.2 s hs t ht).symm)).trans
    (ae_eq_condLExp hG M (hσ := hσ) (fun x => (q x : Measure E) s) hq' (fun _ _ => rfl)).symm

theorem conditionalLawUnique : ConditionalLawUnique := by
  intro Ω E mΩ _ _ P G hG Y p q hp hq
  exact @conditionalUnique Ω E mΩ _ _ (@ProbabilityMeasure.toMeasure Ω mΩ P) _ G hG Y p q hp hq

private theorem conditionalCongr {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {G : MeasurableSpace Ω}
    {Y : Ω → E} {p q : Ω → ProbabilityMeasure E}
    (h : @IsConditionalLaw Ω E mΩ _ P (@completedField Ω mΩ P G) Y p)
    (he : p =ᵐ[P] q) :
    @IsConditionalLaw Ω E mΩ _ P (@completedField Ω mΩ P G) Y q := by
  refine ⟨EventuallyMeasurable.congr h.1 he.symm, fun s hs t ht => ?_⟩
  have he' : (fun x => (q x : Measure E) s) =ᵐ[P.completion.restrict t]
      (fun x => (p x : Measure E) s) :=
    ae_restrict_of_ae (he.symm.fun_comp fun r : ProbabilityMeasure E => (r : Measure E) s)
  exact (lintegral_congr_ae he').trans (h.2 s hs t ht)

theorem siteVersions : SiteVersions := by
  intro Ω A E mΩ _ _ _ _ P B X hB hX
  let M : Measure Ω := P
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure M
  have : Nonempty E := ⟨X (Classical.choice ‹Nonempty Ω›) 0⟩
  let κ (i : ℤ) := condDistrib (fun x => X x i) B M
  let k (b : Path A) (i : ℤ) : ProbabilityMeasure E := ⟨κ i b, inferInstance⟩
  refine ⟨k, measurable_pi_iff.mpr fun i => (κ i).measurable.subtype_mk, fun i => ?_⟩
  rw [observed_all]
  have hk : Measurable[MeasurableSpace.comap B inferInstance] (fun x => k (B x) i) :=
    ((κ i).measurable.subtype_mk).comp (measurable_iff_comap_le.mpr le_rfl)
  refine ⟨hk.mono le_eventuallyMeasurableSpace le_rfl, fun s hs => ?_⟩
  rintro t ⟨u, hu, he⟩
  let j : NullMeasurableSpace Ω M → Ω := id
  have hj : MeasurePreserving j M.completion M := by
    refine ⟨fun _ hs => hs.nullMeasurableSet, ?_⟩
    exact (map_completion M measurable_id).trans Measure.map_id
  have he' : t =ᵐ[M.completion] u := he
  have hu' : MeasurableSet u := hB.comap_le u hu
  calc
    _ = ∫⁻ x in u, κ i (B x) s ∂M.completion := by
      rw [Measure.restrict_congr_set he']
      rfl
    _ = ∫⁻ x in u, κ i (B x) s ∂M :=
      hj.setLIntegral_comp_preimage hu' ((Kernel.measurable_coe (κ i) hs).comp hB)
    _ = M (u ∩ (fun x => X x i) ⁻¹' s) :=
      setLIntegral_condDistrib_of_measurableSet hB
        ((measurable_pi_apply i).comp hX).aemeasurable hs hu
    _ = _ := (measure_congr (he.inter (EventuallyEq.rfl (f := (fun x => X x i) ⁻¹' s)))).symm

private theorem transportLaw {Ω Δ A E : Type*} [mΩ : MeasurableSpace Ω]
    [mΔ : MeasurableSpace Δ] [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Δ} {F : Ω → Δ} (hF : MeasurePreserving F P Q)
    {B : Δ → Path A} (hB : Measurable B) {Y : Δ → E} (hY : Measurable Y)
    {k : Δ → ProbabilityMeasure E}
    (hk : Measurable[observedField Q B univ] k) :
    @IsConditionalLaw Ω E mΩ _ P (observedField P (B ∘ F) univ) (Y ∘ F) (k ∘ F) ↔
      @IsConditionalLaw Δ E mΔ _ Q (observedField Q B univ) Y k := by
  let Fc : NullMeasurableSpace Ω P → NullMeasurableSpace Δ Q := F
  have hFc : @MeasurePreserving (NullMeasurableSpace Ω P) (NullMeasurableSpace Δ Q)
      _ _ Fc P.completion Q.completion := by
    have hm : @Measurable (NullMeasurableSpace Ω P) (NullMeasurableSpace Δ Q) _ _ Fc :=
      fun _ hs => NullMeasurableSet.preimage hs hF.quasiMeasurePreserving
    refine ⟨hm, ?_⟩
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hm hs]
    exact hF.measure_preimage hs
  have hpre (t : Set Δ) (ht : MeasurableSet[observedField Q B univ] t) :
      MeasurableSet[observedField P (B ∘ F) univ] (F ⁻¹' t) := by
    obtain ⟨u, ⟨v, hv, rfl⟩, huv⟩ := ht
    exact ⟨(fun x (i : (univ : Set ℤ)) => B (F x) i) ⁻¹' v, ⟨v, hv, rfl⟩,
      hF.quasiMeasurePreserving.ae huv⟩
  have hintegral (s : Set E) (hs : MeasurableSet s) (t : Set Δ)
      (ht : MeasurableSet[observedField Q B univ] t) :
      (∫⁻ x in F ⁻¹' t, (k (F x) : Measure E) s ∂P.completion) =
        ∫⁻ x in t, (k x : Measure E) s ∂Q.completion := by
    have hle := observed_le_completion (P := Q) hB univ
    exact hFc.setLIntegral_comp_preimage (hle t ht)
      ((@measurable_probEval Δ E (observedField Q B univ) _ k hk s hs).mono hle le_rfl)
  have hmeasure (s : Set E) (hs : MeasurableSet s) (t : Set Δ)
      (ht : MeasurableSet[observedField Q B univ] t) :
      P.completion (F ⁻¹' t ∩ (Y ∘ F) ⁻¹' s) = Q.completion (t ∩ Y ⁻¹' s) :=
    hFc.measure_preimage (((observed_le_completion (P := Q) hB univ) t ht).inter
      (hY hs).nullMeasurableSet).nullMeasurableSet
  constructor
  · intro h
    refine ⟨hk, fun s hs t ht => ?_⟩
    rw [← hintegral s hs t ht, ← hmeasure s hs t ht]
    exact h.2 s hs _ (hpre t ht)
  · intro h
    refine ⟨fun s hs => hpre _ (hk hs), fun s hs t ht => ?_⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := ht
    let u : Set Δ := (fun x (i : (univ : Set ℤ)) => B x i) ⁻¹' v
    have hu : MeasurableSet[observedField Q B univ] u :=
      le_eventuallyMeasurableSpace u ⟨v, hv, rfl⟩
    have he' : t =ᵐ[P.completion] F ⁻¹' u := he
    calc
      _ = ∫⁻ x in F ⁻¹' u, (k (F x) : Measure E) s ∂P.completion :=
        congrArg (fun N => ∫⁻ x, (k (F x) : Measure E) s ∂N) (Measure.restrict_congr_set he')
      _ = _ := hintegral s hs u hu
      _ = _ := h.2 s hs u hu
      _ = _ := (hmeasure s hs u hu).symm
      _ = _ := (measure_congr (he'.inter (EventuallyEq.rfl (f := (Y ∘ F) ⁻¹' s)))).symm

private theorem observed_shift {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (B : Ω → Path A) :
    observedField P (shift ∘ B) univ = observedField P B univ := by
  rw [observed_all, observed_all]
  congr 1
  apply le_antisymm
  · exact (ShiftLimits.measurable_shift.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap B inferInstance] B)).comap_le
  · let S : Path A → Path A := fun x i => x (i - 1)
    have hS : Measurable S := measurable_pi_iff.mpr fun i => measurable_pi_apply (i - 1)
    have he : S ∘ (shift ∘ B) = B := by
      funext x i
      simp [S, shift]
    conv_lhs => rw [← he]
    exact (hS.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap (shift ∘ B) inferInstance] (shift ∘ B))).comap_le

theorem joiningRecovery : JoiningRecovery := by
  intro A E _ _ _ _ μ K
  let P : Measure (Path (A × E)) := μ
  let B (x : Path (A × E)) : Path A := fun i => (x i).1
  let X (x : Path (A × E)) : Path E := fun i => (x i).2
  have hB : Measurable B :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  have hX : Measurable X :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  constructor
  · rintro ⟨hs, hzero, hsite, hblock⟩
    refine ⟨hs, hzero, ?_, ?_, hblock⟩
    · exact (@measurable_pi_iff (Path (A × E)) ℤ _ (observedField P B univ) _ K).mpr
        fun i => (hsite i).1
    · have hT := (ShiftLimits.stationary_iff_measurePreserving μ).mp hs
      have hcoord (i : ℤ) : (fun x => K (shift x) i) =ᵐ[P] fun x => K x (i + 1) := by
        have hp := (transportLaw (B := B) (Y := fun x => X x i) hT hB
          ((measurable_pi_apply i).comp hX) (hsite i).1).mpr (hsite i)
        change IsConditionalLaw P (observedField P (shift ∘ B) univ)
          (fun x => X x (i + 1)) (fun x => K (shift x) i) at hp
        rw [observed_shift] at hp
        exact conditionalUnique P (observed_le_completion hB univ) hp (hsite (i + 1))
      filter_upwards [ae_all_iff.mpr hcoord] with x hx
      exact funext hx
  · rintro ⟨hs, hzero, _, _, hblock⟩
    refine ⟨hs, hzero, fun i => ?_, hblock⟩
    classical
    let J : Finset ℤ := {i}
    let j : J := ⟨i, by simp [J]⟩
    have he (x : Path (A × E)) : (finiteKernelProduct K J x).map (Function.eval j) = K x i := by
      apply ProbabilityMeasure.toMeasure_injective
      change (Measure.pi fun a : J => (K x a : Measure E)).map (Function.eval j) = _
      simp [Measure.pi_map_eval, j]
    simpa only [Function.comp_def, Function.eval, he, j] using
      conditionalLaw_map (hblock J) (measurable_pi_apply j)

private theorem measurableFiniteProduct {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {K : Ω → Path (ProbabilityMeasure E)} (hK : Measurable K) (J : Finset ℤ) :
    Measurable (finiteKernelProduct K J) := by
  apply Measurable.subtype_mk
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _ =>
    measurable_probEval ((measurable_pi_apply (i : ℤ)).comp hK) (hs i (mem_univ i))

theorem realizationRecovery : RealizationRecovery := by
  intro Ω A E mΩ _ _ _ _ P B X hB hX K
  let F (x : Ω) := pairPaths (B x) (X x)
  let μ := P.map F
  let Q : Measure (Path (A × E)) := μ
  let C (x : Path (A × E)) : Path A := fun i => (x i).1
  let Z (x : Path (A × E)) : Path E := fun i => (x i).2
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp hB).prodMk ((measurable_pi_apply i).comp hX)
  have hFQ : MeasurePreserving F P.toMeasure Q := ⟨hF, rfl⟩
  have hC : Measurable C :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  have hZ : Measurable Z :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  have hm : firstProcessMarginal μ = P.map B := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hC hF
  have transfer (k : Path A → Path (ProbabilityMeasure E)) (hk : Measurable k) :
      RealizationProduct P.toMeasure B X (k ∘ B) ↔
        RealizationProduct Q C Z (k ∘ C) := by
    rw [RealizationProduct, RealizationProduct]
    have hkC : Measurable[observedField Q C univ] (k ∘ C) := by
      rw [observed_all]
      exact (hk.comp (measurable_iff_comap_le.mpr le_rfl :
        Measurable[MeasurableSpace.comap C inferInstance] C)).mono
          le_eventuallyMeasurableSpace le_rfl
    apply and_congr
    · exact forall_congr' fun i => transportLaw hFQ hC ((measurable_pi_apply i).comp hZ)
        ((measurable_pi_apply i).comp hkC)
    · exact forall_congr' fun J => transportLaw hFQ hC
        (measurable_pi_iff.mpr fun i : J => (measurable_pi_apply (i : ℤ)).comp hZ)
        (@measurableFiniteProduct (Path (A × E)) E (observedField Q C univ) _ _ hkC J)
  have congrProduct (L M : Ω → Path (ProbabilityMeasure E)) (he : L =ᵐ[P.toMeasure] M) :
      RealizationProduct P.toMeasure B X L → RealizationProduct P.toMeasure B X M := by
    simp only [RealizationProduct, observed_all]
    rintro ⟨hsite, hblock⟩
    exact ⟨fun i => conditionalCongr (hsite i) (he.fun_comp fun k => k i),
      fun J => conditionalCongr (hblock J) (he.fun_comp fun k =>
        finiteKernelProduct (fun p : Path (ProbabilityMeasure E) => p) J k)⟩
  change (Stationary μ ∧ processEntropy (P.map B) = 0 ∧ RealizationProduct P.toMeasure B X K) ↔ _
  constructor
  · rintro ⟨hs, hz, h⟩
    obtain ⟨k, hk, hsite⟩ := siteVersions P B X hB hX
    have he : K =ᵐ[P.toMeasure] k ∘ B := by
      have hcoord (i : ℤ) := conditionalUnique P.toMeasure
        (observed_le_completion (P := P.toMeasure) hB univ) (h.1 i) (hsite i)
      filter_upwards [ae_all_iff.mpr hcoord] with x hx
      exact funext hx
    have hj := (transfer k hk).mp (congrProduct K (k ∘ B) he h)
    exact ⟨k, hk, he, (joiningRecovery μ (k ∘ C)).mp ⟨hs, hm.symm ▸ hz, hj.1, hj.2⟩⟩
  · rintro ⟨k, hk, he, h⟩
    obtain ⟨hs, hz, hi, hj⟩ := (joiningRecovery μ (k ∘ C)).mpr h
    exact ⟨hs, hm ▸ hz, congrProduct (k ∘ B) K he.symm
      ((transfer k hk).mpr ⟨hi, hj⟩)⟩

theorem kernelStationaryZero : KernelStationaryZero :=
  ComplexShiftLimits.ConditionOnKernel.stationaryZero

theorem productsOverKernel : ProductsOverKernel := by
  intro A E _ _ _ _ μ K h J
  let P : Measure (Path (A × E)) := μ
  have hpath := ComplexShiftLimits.ConditionOnKernel.conditionalPath μ K h
  let R : Path E → J → E := fun x i => x i
  have hR : Measurable R := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℤ)
  have he (x : Path (A × E)) :
      (ComplexShiftLimits.ConditionOnKernel.Specs.pathProduct K x).map R =
        finiteKernelProduct K J x := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.infinitePi_map_restrict (I := J) (fun i => (K x i : Measure E))
  simpa only [Function.comp_def, R, he] using conditionalLaw_map hpath hR

end
end ArithmeticShiftLaws.RecoveryBridge
