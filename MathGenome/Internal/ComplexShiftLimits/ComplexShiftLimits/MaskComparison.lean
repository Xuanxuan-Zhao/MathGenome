import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskSufficiency
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteInvariant
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopMoments
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.MaskComparison

open AbstractMaskSpec MaskAdmissibilitySpec MaskNecessitySpec MaskStationarySpec
open MaskComparisonSpec ResidueSpec ShiftSpec
open TopLawSpec (PhaseModel)
open ErgodicComponents.Specs (GeneratesInvariant hasAtomValue componentDistributionValue
  componentLawValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open StationaryCoupling.Specs (relativeProduct HasRelativeProduct)
open ShiftLimits.ProcessSpec (circleHaar)

open private align_noise positiveDegree_atomless from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskNecessity
open private relativeProduct_spec from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
open private ae_infiniteOrder from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic
open private haar_null_singletons from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop

noncomputable section

theorem haarEquality : HaarEquality := by
  intro M N
  exact ⟨MaskNecessity.haarNecessity M N, fun ⟨a, ha⟩ => MaskSufficiency.haarMaskLawEq M N a ha⟩

theorem haarDistinct : HaarDistinct := by
  intro M N r ρ u _
  exact MaskNecessity.haarRootedDistinct M N r ρ u.degree (classifiedTop u)

theorem rootedEquality : RootedEquality := by
  intro M N r s ρ σ u v hu hv
  constructor
  · intro he
    obtain ⟨hrs, hk, hrot, _, hne, hp⟩ :=
      MaskNecessity.classifiedNecessity M N r s ρ σ u v hu hv he
    exact ⟨hrs, hk, hrot, hne, hp⟩
  · rintro ⟨rfl, hk, ⟨w, hw⟩, ⟨ξ, hξ⟩, hp⟩
    obtain ⟨ω, _, _, hM, hN⟩ := align_noise M N r r ρ σ u v hu hv w hw
    have hpow := congrArg (fun τ : ProbabilityMeasure Circle => (τ : Measure Circle)) (hp ξ hξ)
    have he := MaskSufficiency.maskLawEq M N r ω u.degree (classifiedTop u) (classifiedTop v) ξ hξ
      (by simpa only [ProbabilityMeasure.toMeasure_map, mul_pow] using hpow)
    have he' : maskLaw N r ω u.degree (classifiedTop v) =
        maskLaw N r ω v.degree (classifiedTop v) := congrArg (fun k =>
          maskLaw N r ω k (classifiedTop v)) hk
    exact hM.symm.trans (he.trans (he'.trans hN))

private theorem frozenErgodicAE (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (u : PhaseModel) :
    ∀ᵐ t ∂(classifiedTop u : Measure Circle), Ergodic shift (frozenMaskKernel M r ρ u.degree t) := by
  by_cases hk : u.degree = 0
  · exact Eventually.of_forall fun t => (LeadingErgodic.frozenErgodic M r ρ u.degree t (Or.inl hk)).2
  · let := positiveDegree_atomless u (Nat.pos_of_ne_zero hk)
    exact (ae_infiniteOrder (classifiedTop u : Measure Circle)).mono
      (fun t ht => (LeadingErgodic.frozenErgodic M r ρ u.degree t (Or.inr ht)).2)

/-- The circle's subtype measurable space agrees with its Borel space. -/
private theorem measurablePowerQuotient (H : Subgroup Circle) [Finite H] :
    ∃ e : (Circle ⧸ H) ≃ᵐ Circle, ∀ z : Circle, e (QuotientGroup.mk z) = z ^ Nat.card H := by
  have h : Circle.instMeasurableSpace = borel Circle := BorelSpace.measurable_eq
  change ∃ e : @MeasurableEquiv (Circle ⧸ H) Circle
      (@QuotientGroup.measurableSpace Circle _ Circle.instMeasurableSpace H)
      Circle.instMeasurableSpace, ∀ z : Circle, e (QuotientGroup.mk z) = z ^ Nat.card H
  rw [h]
  exact FiniteInvariant.circlePower H

private theorem quotientInvariant (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (u : PhaseModel)
    (H : Subgroup Circle) [Finite H] (hH : (H : Set Circle) = maskLeadingSet u.degree M M) :
    let μ : Measure (Circle × (MaskBackground × Path ℂ)) :=
      maskJointLaw M r ρ u.degree (classifiedTop u)
    let ν : Measure (Path ℂ) := maskLaw M r ρ u.degree (classifiedTop u)
    ∃ g : Path ℂ → Circle ⧸ H, Measurable g ∧
      (∀ᵐ p ∂μ, (QuotientGroup.mk p.1 : Circle ⧸ H) = g p.2.2) ∧
      GeneratesInvariant ν shift g ∧
      ν.map g = (classifiedTop u : Measure Circle).map (QuotientGroup.mk : Circle → Circle ⧸ H) := by
  intro μ ν
  let Ω := Circle × (MaskBackground × Path ℂ)
  let x : Ω → Path ℂ := Prod.snd ∘ Prod.snd
  let T : Ω → Circle := Prod.fst
  let R : Ω → Ω := Prod.map id jointStep
  let K := frozenMaskKernel M r ρ u.degree
  have hx : Measurable x := measurable_snd.snd
  have hT : Measurable T := measurable_fst
  have hxlaw : μ.map x = ν := by
    change μ.map (Prod.snd ∘ Prod.snd) = ν
    rw [← Measure.map_map measurable_snd measurable_snd]
    exact maskJointLaw_observed M r ρ u.degree (classifiedTop u)
  have hTlaw : μ.map T = (classifiedTop u : Measure Circle) :=
    ((maskDisintegration M r ρ u.degree).2.1 (classifiedTop u)).1
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (maskJointLaw M r ρ u.degree (classifiedTop u) : Measure Ω))
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨hR, hstat⟩ := maskStationary M r ρ u.degree (classifiedTop u)
  have hS : MeasurePreserving shift (μ.map x) (μ.map x) := by
    rw [hxlaw]
    exact ⟨ShiftLimits.measurable_shift, congrArg ProbabilityMeasure.toMeasure hstat⟩
  have hK : Disintegrates μ T x K := by
    unfold Disintegrates
    rw [hTlaw]
    change _ = ((classifiedTop u : Measure Circle) ⊗ₘ frozenMaskJointKernel M r ρ u.degree).map
      (Prod.map id Prod.snd)
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, frozenMaskJointKernel_snd]
  have hErg : ∀ᵐ t ∂μ.map T, Ergodic shift (K t) := hTlaw.symm ▸ frozenErgodicAE M r ρ u
  have hcoset (t : Circle) (e : H) : K (t * e) = K t := by
    have he : (e : Circle) ∈ maskLeadingSet u.degree M M := hH ▸ e.property
    have hratio : t * (e : Circle) / t ∈ maskLeadingSet u.degree M M := by
      simpa only [mul_comm t (e : Circle), mul_div_cancel_right] using he
    exact congrArg ProbabilityMeasure.toMeasure
      (MaskSufficiency.frozenMaskLawEq M M r ρ u.degree t (t * e) hratio).symm
  let κ := condDistrib id x μ
  have hκ : Disintegrates μ x id κ := compProd_map_condDistrib hx.aemeasurable aemeasurable_id
  have hprod : HasRelativeProduct μ μ x x κ κ :=
    relativeProduct_spec μ μ x x κ κ hx.aemeasurable hx.aemeasurable rfl hκ hκ
  let π := relativeProduct (μ.map x) κ κ
  obtain ⟨_, hfst, hsnd, hobs, _⟩ := hprod
  obtain ⟨f, _, hf⟩ := MaskNecessity.observablePower M r ρ u.degree (classifiedTop u)
  change ∀ᵐ p ∂μ, f (x p) = T p ^ (maskLeadingSet u.degree M M).ncard at hf
  have hcard : Nat.card H = (maskLeadingSet u.degree M M).ncard := by
    exact (Nat.card_coe_set_eq (H : Set Circle)).trans (congrArg Set.ncard hH)
  obtain ⟨equiv, hequiv⟩ := measurablePowerQuotient H
  have hagree : ∀ᵐ p ∂π,
      (QuotientGroup.mk (T p.1) : Circle ⧸ H) = QuotientGroup.mk (T p.2) := by
    have ha : ∀ᵐ a ∂π.map Prod.fst, f (x a) = T a ^ (maskLeadingSet u.degree M M).ncard :=
      hfst.symm ▸ hf
    have hb : ∀ᵐ a ∂π.map Prod.snd, f (x a) = T a ^ (maskLeadingSet u.degree M M).ncard :=
      hsnd.symm ▸ hf
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha,
      ae_of_ae_map measurable_snd.aemeasurable hb, hobs] with p hp hq he
    apply equiv.injective
    rw [hequiv, hequiv, hcard, ← hp, ← hq, he]
  obtain ⟨g, hg, htop, hgen, hgLaw⟩ :=
    FiniteInvariant.invariantDescription H μ R shift x T K κ hR hS hx.aemeasurable
      hT.aemeasurable (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      hK hκ hErg hcoset hagree
  exact ⟨g, hg, htop, hxlaw ▸ hgen, by simpa only [hxlaw, hTlaw] using hgLaw⟩

theorem rootedInvariant : RootedInvariant := by
  intro M r ρ u _ m μ ν
  obtain ⟨H, hH, hfin⟩ := MaskCoset.finiteSelfLeadingSet u.degree M
  let : Finite H := hfin.to_subtype
  obtain ⟨g, hg, htop, hgen, _⟩ := quotientInvariant M r ρ u H hH
  obtain ⟨e, he⟩ := measurablePowerQuotient H
  have hcard : Nat.card H = m := by
    change Nat.card H = (maskLeadingSet u.degree M M).ncard
    exact (Nat.card_coe_set_eq (H : Set Circle)).trans (congrArg Set.ncard hH)
  refine ⟨e ∘ g, e.measurable.comp hg, ?_, FiniteInvariant.mapGenerator e hgen⟩
  filter_upwards [htop] with p hp
  change e (g p.2.2) = p.1 ^ m
  rw [← hp, he, hcard]

private theorem classifiedTopCases (u : PhaseModel) :
    (∃ η : Circle, u = .fixed 0 η ∧ (classifiedTop u : Measure Circle) = Measure.dirac η) ∨
      ((∀ t : Circle, (classifiedTop u : Measure Circle) {t} = 0) ∧
        ¬ ∃ η : Circle, u = .fixed 0 η) := by
  cases u with
  | fixed t η =>
    by_cases ht : t = 0
    · subst t
      exact Or.inl ⟨η, rfl, fixedTopZero η⟩
    · let : NullSingletonClass (TopMomentsSpec.circleHaar : Measure Circle) :=
        haar_null_singletons
      exact Or.inr ⟨fun z => (fixedTopEquivHaar η t ht).1
        (measure_singleton (μ := (TopMomentsSpec.circleHaar : Measure Circle)) z),
        by simp [ht]⟩
  | moving d β =>
    refine Or.inr ⟨?_, by simp⟩
    by_cases hβ : β = 0
    · subst β
      let : NullSingletonClass (circleHaar : Measure Circle) := haar_null_singletons
      simpa only [classifiedTop, ite_true] using
        (fun z : Circle => measure_singleton (μ := (circleHaar : Measure Circle)) z)
    · have hk : 0 < (PhaseModel.moving d β).degree := by
        simpa only [PhaseModel.degree, ite_eq_right hβ] using d.pos
      let := positiveDegree_atomless (.moving d β) hk
      exact fun z => measure_singleton z

open private marginal_of_disintegrates from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling

private theorem generatorAEMeasurable {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] [StandardBorelSpace V] {ν : Measure X} [IsProbabilityMeasure ν]
    {S : X → X} {v : X → V} (hgen : GeneratesInvariant ν S v) : AEMeasurable v ν := by
  obtain ⟨w, hw, hvw⟩ := (CountableFactors.measurableVersion ν _ v).mp hgen.1
  exact (hw.mono MeanProjection.invariantField_le le_rfl).aemeasurable.congr hvw.symm

private theorem atomOfErgodic
    {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] [StandardBorelSpace V]
    (ν : Measure X) [IsProbabilityMeasure ν] (S : X → X) (hE : Ergodic S ν)
    (v : X → V) (κ : Kernel V X) [IsMarkovKernel κ]
    (hgen : GeneratesInvariant ν S v) (hκ : Disintegrates ν v id κ) :
    hasAtomValue S (componentDistributionValue ν v κ) := by
  have hv := generatorAEMeasurable hgen
  have hvS := FiniteInvariant.generatorInvariant hE.toMeasurePreserving hgen
  let : Nonempty V := ⟨v (nonempty_of_isProbabilityMeasure ν).some⟩
  obtain ⟨b, hb⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hv.nullMeasurable hvS
  have hνv : ν.map v = Measure.dirac b := by
    calc
      ν.map v = ν.map (fun _ => b) := Measure.map_congr hb
      _ = Measure.dirac b := by rw [Measure.map_const, measure_univ, one_smul]
  have hkb := marginal_of_disintegrates ν v hv κ hκ
  rw [hνv] at hkb
  change (Measure.dirac b).bind κ = ν at hkb
  rw [Measure.dirac_bind (Kernel.measurable κ)] at hkb
  have hdist : componentDistributionValue ν v κ = Measure.dirac ν := by
    unfold componentDistributionValue componentLawValue
    calc
      ν.map (fun p => κ (v p)) = ν.map (fun _ => κ b) :=
        Measure.map_congr (hb.mono fun p hp => congrArg (fun a => κ a) hp)
      _ = Measure.dirac ν := by rw [Measure.map_const, measure_univ, one_smul, hkb]
  exact ⟨ν, inferInstance, hE, by rw [hdist, Measure.dirac_apply_of_mem (by rfl)]; exact zero_lt_one⟩

private theorem rootedDichotomy (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (u : PhaseModel) :
    let ν : Measure (Path ℂ) := maskLaw M r ρ u.degree (classifiedTop u)
    (Ergodic shift ν ↔ ∃ η : Circle, u = .fixed 0 η) ∧
      (¬ Ergodic shift ν →
        ∀ {V : Type*} [MeasurableSpace V] (v : Path ℂ → V)
          (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ], AEMeasurable v ν →
          Disintegrates ν v id κ → ¬ hasAtomValue shift (componentDistributionValue ν v κ)) := by
  intro ν
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure
    (maskLaw M r ρ u.degree (classifiedTop u) : Measure (Path ℂ)))
  have hS : MeasurePreserving shift ν ν :=
    ⟨ShiftLimits.measurable_shift, congrArg ProbabilityMeasure.toMeasure
      (maskStationary M r ρ u.degree (classifiedTop u)).2⟩
  obtain ⟨H, hH, hfin⟩ := MaskCoset.finiteSelfLeadingSet u.degree M
  let : Finite H := hfin.to_subtype
  let : StandardBorelSpace (Circle ⧸ H) := FiniteInvariant.quotientStandardBorel H
  obtain ⟨g, hg, _, hgen, hlaw⟩ := quotientInvariant M r ρ u H hH
  obtain ⟨hdiffuse, hconstant⟩ := FiniteInvariant.finiteLabelDichotomy H hS hg hgen hlaw
  rcases classifiedTopCases u with ⟨η, hη, hdirac⟩ | ⟨hd, hnf⟩
  · have hE := hconstant ⟨η, hdirac⟩
    exact ⟨⟨fun _ => ⟨η, hη⟩, fun _ => hE⟩, fun hn => (hn hE).elim⟩
  · obtain ⟨hdg, hno⟩ := hdiffuse hd
    have hnE : ¬ Ergodic shift ν := by
      intro hE
      obtain ⟨b, hb⟩ := (FiniteInvariant.ergodicIffConstant ν shift hS g hg hgen).1 hE
      have hmass : ν.map g {b} = 1 := by
        rw [Measure.map_apply hg (measurableSet_singleton b)]
        exact (ae_iff_prob_eq_one (hg (measurableSet_singleton b)).mem).1
          (hb.mono fun _ ha => ha)
      exact zero_ne_one ((hdg b).symm.trans hmass)
    exact ⟨⟨fun he => (hnE he).elim, fun h => (hnf h).elim⟩, fun _ => hno⟩

theorem dichotomy : Dichotomy := by
  refine ⟨fun M => (LeadingErgodic.haarErgodic M).2,
    fun M r ρ u _ => (rootedDichotomy.{0} M r ρ u).1, ?_⟩
  intro V _ _ ν _ hν v κ _ hgen hκ
  refine ⟨?_, fun hE => atomOfErgodic ν shift hE v κ hgen hκ⟩
  intro ha
  rcases hν with ⟨M, rfl⟩ | ⟨M, r, ρ, u, _, rfl⟩
  · exact (LeadingErgodic.haarErgodic M).2
  · by_contra hn
    exact (rootedDichotomy M r ρ u).2 hn v κ (generatorAEMeasurable hgen) hκ ha

end
end ComplexShiftLimits.MaskComparison
