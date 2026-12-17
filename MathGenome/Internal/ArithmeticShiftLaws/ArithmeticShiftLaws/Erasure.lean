import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Erasure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelRecovery
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ErasureSuffices
import Mathlib.MeasureTheory.Function.FactorsThrough
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding)
open ComplexShiftLimits.EntropySpec
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw)

namespace ArithmeticShiftLaws.Erasure

open ConditionalLawSpec ErasureSpecs ErasureSufficesSpecs
noncomputable section

open private siteField_le pastKernel_shift pastKernel_measurable completionSpace completionMeasure
  completion_measurable from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ErasureSuffices
open private completionConditionalEntropy from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
open private posterior_of_setLIntegral entropy_eq_of_posterior stationary_map probMap_comp
  measurable_pairPaths from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private observed_le_completion measurable_probEval completed_idem measurable_kernel
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private conditionalLaw_eval measurableObservedAll observedAll_le from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open private observed_all from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge

private theorem entropy_of_common_conditional_law {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw A)
    (I J : Set ℤ) (k : Path A → ProbabilityMeasure A)
    (hI : IsConditionalLaw (μ : Measure (Path A)) (observedField (μ : Measure _) id I)
      (fun x => x 0) k)
    (hJ : IsConditionalLaw (μ : Measure (Path A)) (observedField (μ : Measure _) id J)
      (fun x => x 0) k) :
    conditionalEntropyBits (μ : Measure (Path A)) (siteField I) (fun x => x 0) =
      conditionalEntropyBits (μ : Measure (Path A)) (siteField J) (fun x => x 0) := by
  let P : Measure (Path A) := μ
  let M := completionMeasure μ
  let : IsProbabilityMeasure M := (completedLaw μ).prop
  have hx : Measurable[MeasurableSpace.pi] (fun x : Path A => x 0) := measurable_pi_apply _
  have hpost (S : Set ℤ) (h : IsConditionalLaw P (observedField P id S) (fun x => x 0) k) :
      conditionalLaw (m := completionSpace μ) M (observedField P id S) (fun x => x 0) =ᵐ[M]
        fun x a => ((k x : Measure A) {a}).toReal :=
    posterior_of_setLIntegral (m := completionSpace μ) (P := M)
      (observed_le_completion (P := P) measurable_id S) (completion_measurable μ hx)
      (fun a => @measurable_probEval _ _ (observedField P id S) _ k h.1 {a}
        (measurableSet_singleton a))
      (fun a s hs => h.2 {a} (measurableSet_singleton a) s hs)
  have h := entropy_eq_of_posterior (m := completionSpace μ) (hpost I hI) (hpost J hJ)
  exact (completionConditionalEntropy P (siteField_le I) _ hx).trans
    (h.trans (completionConditionalEntropy P (siteField_le J) _ hx).symm)

theorem necessary.{u,v} : Necessary.{u,v} := by
  classical
  intro A _ _ _ μ hp
  obtain ⟨k, hk, _⟩ := KernelRecovery.recovery.{u,v,0} μ hp
  obtain ⟨_, _, _, _, _, hPast, hOutside, _, _⟩ := hk.1
  have hout := conditionalLaw_eval 0 (hOutside {0})
  have hsites : (↑({0} : Finset ℤ) : Set ℤ)ᶜ = {0}ᶜ := by simp
  rw [hsites] at hout
  exact entropy_of_common_conditional_law μ (Iio 0) ({0}ᶜ) _ (hPast 0) hout

private theorem sufficient {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw A)
    (hμ : Stationary μ) (he : ErasureEquality μ) : hasConditionalProductValue.{u,u} μ := by
  classical
  let : Nonempty (Path A) := nonempty_of_isProbabilityMeasure μ.toMeasure
  let : Nonempty A := Nonempty.map (fun x : Path A => x 0) inferInstance
  let P : Measure (Path A) := μ
  let K := pastKernel μ
  let mass (p : ProbabilityMeasure A) (a : A) := (p : Measure A) {a}
  let B (x : Path A) (j : ℤ) := mass (K x j)
  have hmass : Measurable mass := measurable_pi_iff.mpr fun a =>
    measurable_probEval measurable_id (measurableSet_singleton a)
  have hK : Measurable K := pastKernel_measurable μ
  have hB : Measurable B := (ShiftLimits.measurable_symbolCoding hmass).comp hK
  have hBs : ∀ x, B (shift x) = shift (B x) := fun x =>
    congrArg (symbolCoding mass) (pastKernel_shift μ x)
  obtain ⟨hKs, hKz⟩ := ErasureSuffices.predictionEntropy μ hμ he
  have hBz : processEntropy (μ.map B) = 0 := by
    change processEntropy (μ.map (symbolCoding mass ∘ K)) = 0
    rw [← probMap_comp μ hK (ShiftLimits.measurable_symbolCoding hmass)]
    exact le_antisymm ((ComplexShiftLimits.processEntropyFactorLe _ hKs _
      (ShiftLimits.measurable_symbolCoding hmass) (Eventually.of_forall fun _ => rfl)).trans_eq hKz)
      bot_le
  have hfields : observedField P B univ = kernelField P K := by
    apply le_antisymm
    · apply observedAll_le
      · rw [show kernelField P K = observedField P K univ from rfl, observed_all]
        exact completed_idem _ _
      · exact (ShiftLimits.measurable_symbolCoding hmass).comp (measurable_kernel P K)
    · change observedField P K univ ≤ observedField P B univ
      apply observedAll_le
      · rw [observed_all]
        exact completed_idem _ _
      · have hm := measurableObservedAll P B
        let _ : MeasurableSpace (Path A) := observedField P B univ
        apply measurable_pi_iff.mpr
        intro j
        apply Measurable.subtype_mk
        apply Measure.measurable_of_measurable_coe
        intro s _
        have hsum (x : Path A) :
            (K x j : Measure A) s = ∑ a ∈ s.toFinite.toFinset, B x j a := by
          simpa only [Set.Finite.coe_toFinset, B, mass] using
            (sum_measure_singleton (μ := (K x j : Measure A)) (s := s.toFinite.toFinset)).symm
        change Measurable (fun x : Path A => (K x j : Measure A) s)
        rw [funext hsum]
        exact Finset.measurable_fun_sum _ fun a _ =>
          (measurable_pi_apply a).comp ((measurable_pi_apply j).comp hm)
  have hprod : RecoveryBridgeSpecs.RealizationProduct P B id K := by
    unfold RecoveryBridgeSpecs.RealizationProduct
    dsimp only
    rw [hfields]
    have hb := ErasureSuffices.predictionProduct μ hμ he
    exact ⟨fun i => conditionalLaw_eval i (hb {i}), hb⟩
  have hF : Measurable (fun x => pairPaths (B x) x) := measurable_pairPaths hB measurable_id
  have hstat : Stationary (μ.map (fun x => pairPaths (B x) x)) :=
    stationary_map hμ hF (Eventually.of_forall fun x => by
      change pairPaths (B (shift x)) (shift x) = pairPaths (shift (B x)) (shift x)
      rw [hBs])
  let ν := μ.map (fun x => pairPaths (B x) x)
  obtain ⟨g, _, _, hg⟩ := (RecoveryBridge.realizationRecovery μ B id hB measurable_id K).mp
    ⟨hstat, hBz, hprod⟩
  refine ⟨A → ℝ≥0∞, inferInstance, inferInstance, ν, g ∘ symbolCoding Prod.fst, ?_,
    (RecoveryBridge.joiningRecovery ν _).mpr hg⟩
  exact (probMap_comp μ hF (ShiftLimits.measurable_symbolCoding measurable_snd)).trans
    (ProbabilityMeasure.toMeasure_injective Measure.map_id)

theorem finiteCriterion : FiniteCriterion := by
  intro A _ _ _ μ hμ
  exact ⟨necessary μ, sufficient μ hμ⟩

theorem quantizedCriterion.{u} : QuantizedCriterion.{u} := by
  classical
  intro A mA _ μ hμ b q hq
  let E (n : ℕ) := ULift.{u} (Fin (b n : ℕ))
  let code (a : A) (n : ℕ) : E n := ⟨q n a⟩
  let F (n : ℕ) := MeasurableSpace.comap (q n) inferInstance
  obtain ⟨hmono, hgen⟩ := hq
  have hqMeas (n : ℕ) : Measurable (q n) :=
    measurable_iff_comap_le.mpr ((le_iSup F n).trans hgen.le)
  constructor
  · intro hp n
    exact necessary _ (KernelRecovery.siteMap μ (q n) (hqMeas n) hp)
  · intro he
    have hc : Measurable code := measurable_pi_iff.mpr fun n =>
      (measurable_of_finite (ULift.up : Fin (b n : ℕ) → E n)).comp (hqMeas n)
    let ν := μ.map (symbolCoding code)
    have hν : Stationary ν := stationary_map hμ (ShiftLimits.measurable_symbolCoding hc)
      (Eventually.of_forall fun _ => rfl)
    have hp (n : ℕ) :
        hasConditionalProductValue.{u,0} (ν.map (PrefixProductSpecs.prefixPath n)) := by
      have hf (i : Fin n) : Measurable[F n] (q i) :=
        (comap_measurable (q i)).mono (hmono (Nat.le_of_lt i.isLt)) le_rfl
      choose f hfm hfe using fun i => (hf i).exists_eq_measurable_comp
      let g (z : Fin (b n : ℕ)) : PrefixProductSpecs.Prefix E n := fun i => ⟨f i z⟩
      have hg : Measurable g := measurable_of_finite g
      have hqn := ShiftLimits.measurable_symbolCoding (hqMeas n)
      have hstat := stationary_map hμ hqn (Eventually.of_forall fun _ => rfl)
      have hbase := sufficient _ hstat (he n)
      have hmap := KernelRecovery.siteMap _ g hg hbase
      have hprefix : Measurable (PrefixProductSpecs.prefixPath (E := E) n) :=
        measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i =>
          (measurable_pi_apply (i : ℕ)).comp (measurable_pi_apply j)
      rw [probMap_comp μ hqn (ShiftLimits.measurable_symbolCoding hg)] at hmap
      rw [probMap_comp μ (ShiftLimits.measurable_symbolCoding hc) hprefix]
      convert hmap using 2
      funext x j i
      exact congrArg ULift.up (congrFun (hfe i) (x j))
    have hvec := KernelRecovery.countableVector ν hν hp
    let : Nonempty (Path A) := nonempty_of_isProbabilityMeasure μ.toMeasure
    let : Nonempty A := Nonempty.map (fun x : Path A => x 0) inferInstance
    have hgenCode : MeasurableSpace.comap code inferInstance = mA := by
      apply le_antisymm hc.comap_le
      rw [← hgen]
      refine iSup_le fun n => ?_
      have hproj : Measurable (fun z : (i : ℕ) → E i => (z n).down) :=
        (measurable_down : Measurable (ULift.down : E n → Fin (b n : ℕ))).comp
          (measurable_pi_apply n)
      have hq' : Measurable[MeasurableSpace.comap code inferInstance] (q n) :=
        hproj.comp (comap_measurable code)
      exact hq'.comap_le
    have hid : Measurable[MeasurableSpace.comap code inferInstance] (id : A → A) := by
      rw [hgenCode]
      exact measurable_id
    obtain ⟨d, hd, hdec⟩ := hid.exists_eq_measurable_comp
    have hfull := KernelRecovery.siteMap ν d hd hvec
    have heq : ν.map (symbolCoding d) = μ := by
      rw [probMap_comp μ (ShiftLimits.measurable_symbolCoding hc)
        (ShiftLimits.measurable_symbolCoding hd)]
      have hcomp : symbolCoding d ∘ symbolCoding code = id := by
        funext x j
        exact (congrFun hdec (x j)).symm
      rw [hcomp]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id
    exact heq ▸ hfull

end

end ArithmeticShiftLaws.Erasure
