import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelRecovery
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding)
open ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

namespace ArithmeticShiftLaws.KernelRecovery

open KernelRecoverySpecs

set_option linter.style.haveILetI false

open private observed_all conditionalCongr transportLaw from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private lift_kernel lift_observed descendLaw from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
open private observedCongr measurablePathProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
open private intrinsicKernel measurableObservedKernel ae_of_map measurableSet_pathKernelEq mapProduct
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open private measurable_pairPaths stationary_map probMap_comp preserving_probMap
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem recoverObserved {A E : Type*}
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : ConditionalLawSpec.isConditionalProductJoiningValue μ K)
    {k : Path E → Path (ProbabilityMeasure E)}
    (hobs : KernelFieldsSpecs.ObservedKernel (secondProcessMarginal μ) k) :
    RecoveredKernel (secondProcessMarginal μ) k := by
  let ν := secondProcessMarginal μ
  let P : Measure (Path (A × E)) := μ
  let Q : Measure (Path E) := ν
  let X : Path (A × E) → Path E := symbolCoding Prod.snd
  have hX : Measurable X := ShiftLimits.measurable_symbolCoding measurable_snd
  have hmp : MeasurePreserving X P Q := ⟨hX, rfl⟩
  have hk := measurableObservedKernel hobs
  obtain ⟨hK, he, hz⟩ := intrinsicKernel μ K h k hobs
  have hs : Stationary ν := stationary_map h.1 hX (Eventually.of_forall fun _ => rfl)
  refine ⟨hobs, hk, stationary_map hs (measurable_pairPaths hk measurable_id) ?_, hz, ?_⟩
  · exact he.mono fun x hx => congrArg (fun a => pairPaths a (shift x)) hx
  · have hpath := ComplexShiftLimits.ConditionOnKernel.conditionalPath μ K
      ((RecoveryBridge.joiningRecovery μ K).mp h)
    have hfield : observedField P (k ∘ X) univ = kernelField P K :=
      (lift_observed hmp k univ).symm.trans (lift_kernel hmp hK)
    change IsConditionalLaw Q (observedField Q k univ) id (pathProduct k)
    apply descendLaw hmp hk univ measurable_id (measurablePathProduct hk).nullMeasurable
    rw [hfield, show kernelField P K = observedField P K univ from rfl, observed_all]
    rw [show kernelField P K = observedField P K univ from rfl, observed_all] at hpath
    exact conditionalCongr hpath
      (hK.fun_comp (pathProduct (id : Path (ProbabilityMeasure E) → _)))

theorem recovery : Recovery := by
  intro E _ _ ν hν
  obtain ⟨A, mA, hA, μ, K, rfl, h⟩ := hν
  letI := mA
  letI := hA
  obtain ⟨k, _, hobs⟩ := KernelFields.observedRecovery μ K
    ((RecoveryBridge.joiningRecovery μ K).mp h)
  refine ⟨k, recoverObserved μ K h hobs, ?_⟩
  intro D _ _ ρ L hm hL
  exact (intrinsicKernel ρ L hL k (hm.symm ▸ hobs)).1

theorem realizedRecovery : RealizedRecovery := by
  intro Ω A E _ _ _ _ _ p B X hB hX hs hz K P hprod
  obtain ⟨k, he, hobs, hpast, hfuture, htail, hsite, _, _, hent⟩ :=
    KernelFields.realizedRecovery p B X hB hX hs hz K hprod
  let F (x : Ω) := pairPaths (B x) (X x)
  let μ := p.map F
  let V : Path (A × E) → Path A := symbolCoding Prod.fst
  have hF : Measurable F := measurable_pairPaths hB hX
  have hm : secondProcessMarginal μ = p.map X :=
    probMap_comp p hF (ShiftLimits.measurable_symbolCoding measurable_snd)
  obtain ⟨l, _, _, hrec⟩ :=
    (RecoveryBridge.realizationRecovery p B X hB hX K).mp ⟨hs, hz, hprod⟩
  have hk : RecoveredKernel (p.map X) k :=
    hm ▸ recoverObserved μ (l ∘ V) ((RecoveryBridge.joiningRecovery μ _).mpr hrec)
      (hm.symm ▸ hobs)
  refine ⟨k, hk, he, hpast, hfuture, htail, hsite, ?_, hent⟩
  have hmp := preserving_probMap p hX
  have h := (transportLaw hmp hk.2.1 measurable_id hk.2.2.2.2.1).mpr hk.2.2.2.2
  have hfield : observedField P (k ∘ X) univ = kernelField P K :=
    (lift_observed hmp k univ).symm.trans (lift_kernel hmp he)
  have hG : kernelField P K = completedField P (MeasurableSpace.comap K inferInstance) :=
    observed_all P K
  rw [hfield, hG] at h
  rw [hG]
  exact conditionalCongr h
    (he.symm.fun_comp (pathProduct (id : Path (ProbabilityMeasure E) → _)))

theorem adjoin : Adjoin := by
  intro E W _ _ _ _ η hs hν hz
  obtain ⟨A, mA, hA, μ, K, hm, h⟩ := hν
  letI := mA
  letI := hA
  have hrec := (RecoveryBridge.joiningRecovery μ K).mp h
  obtain ⟨k, he, hobs⟩ := KernelFields.observedRecovery μ K hrec
  obtain ⟨l, hl, he', hpersist⟩ := JoinPersistence.stationaryJoiningPersistence μ K hrec
  obtain ⟨hpath, _, hcode⟩ := hpersist η hs hm.symm hz
  have hk := recoverObserved μ K h hobs
  let U : Path (A × E) → Path E := symbolCoding Prod.snd
  let X : Path (E × W) → Path E := symbolCoding Prod.fst
  let Y : Path (E × W) → Path W := symbolCoding Prod.snd
  let P : Measure (Path (E × W)) := η
  have hU : Measurable U := ShiftLimits.measurable_symbolCoding measurable_snd
  have hX : Measurable X := ShiftLimits.measurable_symbolCoding measurable_fst
  have hUL : MeasurePreserving U (μ : Measure _) (secondProcessMarginal μ : Measure _) :=
    ⟨hU, rfl⟩
  have heq : l =ᵐ[(secondProcessMarginal μ : Measure _)] k :=
    ae_of_map hUL (measurableSet_pathKernelEq hl hk.2.1) (he'.symm.trans he)
  have hXL : MeasurePreserving X P (firstProcessMarginal η : Measure _) := ⟨hX, rfl⟩
  have hkl : l ∘ X =ᵐ[P] k ∘ X :=
    hXL.quasiMeasurePreserving.ae_eq_comp (hm ▸ heq)
  refine ⟨k, hm ▸ hk, ?_, ?_⟩
  · change IsConditionalLaw P (JoinPersistenceSpecs.kernelAndBackground P (l ∘ X) Y)
      X (pathProduct (l ∘ X)) at hpath
    have hG : JoinPersistenceSpecs.kernelAndBackground P (l ∘ X) Y =
        JoinPersistenceSpecs.kernelAndBackground P (k ∘ X) Y :=
      observedCongr (hkl.mono fun x hx => congrArg (fun a => pairPaths a (Y x)) hx)
    rw [hG] at hpath
    change IsConditionalLaw P (observedField P (fun x => pairPaths ((k ∘ X) x) (Y x)) univ)
      X (pathProduct (k ∘ X))
    unfold JoinPersistenceSpecs.kernelAndBackground at hpath
    rw [observed_all] at hpath ⊢
    exact conditionalCongr hpath
      (hkl.fun_comp (pathProduct (id : Path (ProbabilityMeasure E) → _)))
  · obtain ⟨ρ, L, hρ, hL⟩ := hcode id measurable_id
    exact ⟨A × W, inferInstance, inferInstance, ρ, L,
      hρ.trans (ProbabilityMeasure.toMeasure_injective Measure.map_id), hL⟩

theorem siteMap : SiteMap := by
  intro E F _ _ _ _ ν b hb hν
  obtain ⟨A, mA, hA, μ, K, rfl, h⟩ := hν
  letI := mA
  letI := hA
  let B : Path (A × E) → Path A := symbolCoding Prod.fst
  let X : Path (A × E) → Path E := symbolCoding Prod.snd
  let Z := symbolCoding b ∘ X
  let L (x : Path (A × E)) (j : ℤ) := (K x j).map b
  have hB : Measurable B := ShiftLimits.measurable_symbolCoding measurable_fst
  have hX : Measurable X := ShiftLimits.measurable_symbolCoding measurable_snd
  have hb' := ShiftLimits.measurable_symbolCoding hb
  have hZ : Measurable Z := hb'.comp hX
  let T (x : Path (A × E)) := pairPaths (B x) (Z x)
  let ρ := μ.map T
  have hT : Measurable T := measurable_pairPaths hB hZ
  have hs : Stationary ρ := stationary_map h.1 hT (Eventually.of_forall fun _ => rfl)
  have hp : RecoveryBridgeSpecs.RealizationProduct (μ : Measure _) B Z L :=
    mapProduct hb ⟨h.2.2.1, h.2.2.2⟩
  obtain ⟨g, _, _, hg⟩ :=
    (RecoveryBridge.realizationRecovery μ B Z hB hZ L).mp ⟨hs, h.2.1, hp⟩
  refine ⟨A, mA, hA, ρ, g ∘ symbolCoding Prod.fst, ?_,
    (RecoveryBridge.joiningRecovery ρ _).mpr hg⟩
  exact (probMap_comp μ hT (ShiftLimits.measurable_symbolCoding measurable_snd)).trans
    (probMap_comp μ hX hb').symm

theorem countableVector.{u,v} : CountableVector.{u,v} := by
  intro E _ _ ν hs h
  obtain ⟨k, K, _, _, _, _, _, _, _, _, _, hp⟩ := PrefixProduct.prefixProduct.{u,v,0} ν hs h
  exact hp

end ArithmeticShiftLaws.KernelRecovery
