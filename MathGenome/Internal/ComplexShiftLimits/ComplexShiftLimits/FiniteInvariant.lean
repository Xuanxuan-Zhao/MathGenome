import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteInvariant
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.RingTheory.RootsOfUnity.Complex

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.FiniteInvariant

open ErgodicComponents.Specs (GeneratesInvariant componentDistributionValue componentLawValue
  hasAtomValue)
open MeanProjection.Specs (invariantFieldValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

private theorem eventDescends
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    {E : Subgroup G} {K : Kernel G X} {A : Set X} (hA : MeasurableSet A)
    (hcoset : ∀ (t : G) (e : E), K (t * e) = K t) :
    ∃ B : Set (G ⧸ E), MeasurableSet B ∧
      ∀ t : G, QuotientGroup.mk t ∈ B ↔ K t A = 1 := by
  let q : G → G ⧸ E := QuotientGroup.mk
  let B := q '' {t | K t A = 1}
  have hB (t : G) : q t ∈ B ↔ K t A = 1 := by
    constructor
    · rintro ⟨s, hs, heq⟩
      have he : s⁻¹ * t ∈ E := QuotientGroup.eq.mp heq
      have hk := hcoset s ⟨s⁻¹ * t, he⟩
      rw [show K t = K s by simpa [mul_assoc] using hk]
      exact hs
    · exact fun ht => ⟨t, ht, rfl⟩
  refine ⟨B, ?_, hB⟩
  change MeasurableSet (q ⁻¹' B)
  have heq : q ⁻¹' B = {t | K t A = 1} := Set.ext hB
  rw [heq]
  exact (K.measurable_coe hA) (measurableSet_singleton 1)

/-- The quotient measurable space is the Borel space of the compact group quotient. -/
theorem quotientStandardBorel {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (E : Subgroup G) [Finite E] :
    StandardBorelSpace (G ⧸ E) := by
  let _ : IsClosed (E : Set G) := (Set.toFinite (E : Set G)).isClosed
  let _ : IsCompletelyMetrizableSpace G := by
    let _ := TopologicalSpace.metrizableSpaceMetric G
    infer_instance
  let _ : BorelSpace (G ⧸ E) := inferInstance
  let _ : IsCompletelyMetrizableSpace (G ⧸ E) := by
    let _ := TopologicalSpace.metrizableSpaceMetric (G ⧸ E)
    infer_instance
  infer_instance

theorem invariantDescription : Specs.InvariantDescription := by
  intro Ω X G _ _ _ _ _ _ _ _ _ _ _ _ E _ μ hμ R S x T K _ κ _
    hR hS hx hT hxR hTR hK hκ hErg hcoset hagree
  let q : G → G ⧸ E := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.measurable_coe
  let _ : StandardBorelSpace (G ⧸ E) := quotientStandardBorel E
  let _ : IsProbabilityMeasure (μ.map x) := (Measure.isProbabilityMeasure_map_iff hx).2 hμ
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT).2 hμ
  obtain ⟨g, hg, heq⟩ := StationaryCoupling.observableFactorization μ x (q ∘ T) κ
    hx (hq.comp_aemeasurable hT) hκ hagree
  have hgS : g ∘ S =ᵐ[μ.map x] g := by
    apply (ae_map_iff hx (measurableSet_eq_fun (hg.comp hS.measurable) hg)).2
    filter_upwards [hR.quasiMeasurePreserving.ae_eq_comp heq, heq, hxR, hTR] with a ha hb hc hd
    change q (T (R a)) = g (x (R a)) at ha
    change q (T a) = g (x a) at hb
    change x (R a) = S (x a) at hc
    change T (R a) = T a at hd
    change g (S (x a)) = g (x a)
    rw [← hc, ← ha, hd, hb]
  refine ⟨g, hg, heq, ⟨?_, ?_⟩, ?_⟩
  · apply Measurable.eventuallyMeasurable
    intro B hB
    exact ⟨hg hB, hgS.preimage B⟩
  · intro A hA
    obtain ⟨hAm, hAS⟩ := hA
    obtain ⟨B, hBm, hB⟩ := eventDescends hAm hcoset
    let F : Ω → G × X := fun a => (T a, x a)
    have hF : AEMeasurable F μ := hT.prodMk hx
    have hinv : ∀ᵐ p ∂(μ.map T) ⊗ₘ K, (S p.2 ∈ A) = (p.2 ∈ A) := by
      rw [hK]
      apply (ae_map_iff hF ?_).2
      · exact ae_of_ae_map hx hAS
      · exact measurableSet_eq_fun ((hAm.preimage hS.measurable).mem.comp measurable_snd)
          (hAm.mem.comp measurable_snd)
    have hdet : ∀ᵐ t ∂μ.map T, ∀ᵐ y ∂K t, (y ∈ A) = (q t ∈ B) := by
      filter_upwards [hErg, Measure.ae_ae_of_ae_compProd hinv] with t ht hi
      rcases ht.toPreErgodic.ae_mem_or_ae_notMem hAm.nullMeasurableSet hi with hfull | hempty
      · have htB := (hB t).2 ((ae_iff_prob_eq_one hAm.mem).1 hfull)
        filter_upwards [hfull] with y hy using propext (iff_of_true hy htB)
      · have htB : q t ∉ B := by
          rw [hB t, measure_eq_zero_iff_ae_notMem.2 hempty]
          exact zero_ne_one
        filter_upwards [hempty] with y hy using propext (iff_of_false hy htB)
    have hdetjoint : ∀ᵐ p ∂(μ.map T) ⊗ₘ K, (p.2 ∈ A) = (q p.1 ∈ B) :=
      Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun (hAm.mem.comp measurable_snd)
          ((hq hBm).mem.comp measurable_fst)) hdet
    rw [hK] at hdetjoint
    have hdetΩ := ae_of_ae_map hF hdetjoint
    refine ⟨B, hBm, (ae_map_iff hx ?_).2 ?_⟩
    · exact measurableSet_eq_fun hAm.mem (hg hBm).mem
    · filter_upwards [hdetΩ, heq] with a ha hb
      change (x a ∈ A) = (q (T a) ∈ B) at ha
      change q (T a) = g (x a) at hb
      simpa only [Set.mem_preimage, ← hb] using ha
  · rw [hg.aemeasurable.map_map_of_aemeasurable hx, hq.aemeasurable.map_map_of_aemeasurable hT]
    exact Measure.map_congr heq.symm

theorem diffuseQuotient : Specs.DiffuseQuotient := by
  intro G _ _ _ E _ ν hν z
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective z
  let q : G → G ⧸ E := QuotientGroup.mk
  have hfibre : q ⁻¹' {q t} = Set.range (fun e : E => t * e) := by
    ext s
    change q s = q t ↔ _
    rw [eq_comm, QuotientGroup.eq]
    constructor
    · intro hs
      exact ⟨⟨t⁻¹ * s, hs⟩, by simp⟩
    · rintro ⟨e, rfl⟩
      simp
  have hs : MeasurableSet (q ⁻¹' {q t}) := by
    rw [hfibre]
    exact (Set.finite_range _).measurableSet
  have hm : MeasurableSet ({q t} : Set (G ⧸ E)) := hs
  change ν.map q {q t} = 0
  rw [Measure.map_apply QuotientGroup.measurable_coe hm, hfibre]
  let _ : NullSingletonClass ν := ⟨hν⟩
  exact (Set.finite_range (fun e : E => t * e)).countable.measure_zero ν

theorem noErgodicAtom : Specs.NoErgodicAtom := by
  intro X V Y _ _ _ _ _ ν hν S g hg hgS hd v κ _ hv hk
  rintro ⟨η, hη, he, hpos⟩
  have hηac : η ≪ ν := by
    intro s hs
    let A := toMeasurable ν s
    have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
    have hA0 : ν A = 0 := (measure_toMeasurable s).trans hs
    have hjoint : ∀ᵐ p ∂(ν.map v) ⊗ₘ κ, p.2 ∉ A := by
      rw [hk]
      exact (ae_map_iff (hv.prodMk aemeasurable_id)
        (measurable_snd hAm.compl)).2 (measure_eq_zero_iff_ae_notMem.mp hA0)
    let _ : IsProbabilityMeasure (ν.map v) := (Measure.isProbabilityMeasure_map_iff hv).2 hν
    have hzero : ∀ᵐ b ∂ν.map v, κ b A = 0 := by
      filter_upwards [Measure.ae_ae_of_ae_compProd hjoint] with b hb
      exact measure_eq_zero_iff_ae_notMem.mpr hb
    have hlaw : AEMeasurable (componentLawValue v κ) ν :=
      (Kernel.measurable κ).comp_aemeasurable hv
    have ht : (componentDistributionValue ν v κ) {m | m A ≠ 0} = 0 := by
      unfold componentDistributionValue
      have hm : MeasurableSet {m : Measure X | m A ≠ 0} :=
        (Measure.measurable_coe hAm) (measurableSet_singleton 0).compl
      rw [Measure.map_apply_of_aemeasurable hlaw hm]
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_of_ae_map hv hzero] with a ha
      simpa [componentLawValue] using ha
    have hηA : η A = 0 := by
      by_contra hne
      have hsub : ({η} : Set (Measure X)) ⊆ {m | m A ≠ 0} := by simpa using hne
      exact hpos.not_ge ((measure_mono hsub).trans_eq ht)
    exact measure_mono_null (subset_toMeasurable _ _) hηA
  have _ : Nonempty Y := ⟨g (nonempty_of_isProbabilityMeasure ν).some⟩
  obtain ⟨y, hy⟩ := he.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable (hηac.ae_le hgS)
  have hzero : η (g ⁻¹' {y}) = 0 :=
    hηac (by simpa only [Measure.map_apply hg (measurableSet_singleton y)] using hd y)
  have hone : η (g ⁻¹' {y}) = 1 := (ae_iff_prob_eq_one (hg (measurableSet_singleton y)).mem).1 hy
  exact zero_ne_one (hzero.symm.trans hone)

/-- An invariant generator is invariant as a random variable. -/
theorem generatorInvariant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {ν : Measure X} {S : X → X}
    (hS : MeasurePreserving S ν ν) {g : X → Y}
    (hgen : GeneratesInvariant ν S g) : g ∘ S =ᵐ[ν] g := by
  apply EventuallyEq.of_forall_separating_preimage MeasurableSet
  intro B hB
  obtain ⟨A, hA, ha⟩ := hgen.1 hB
  exact (hS.quasiMeasurePreserving.ae_eq_comp ha).trans (hA.2.trans ha.symm)

theorem ergodicIffConstant : Specs.ErgodicIffConstant := by
  intro X Y _ _ _ ν _ S hS g hg hgen
  constructor
  · intro he
    have _ : Nonempty Y := ⟨g (nonempty_of_isProbabilityMeasure ν).some⟩
    exact he.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable (generatorInvariant hS hgen)
  · rintro ⟨y, hy⟩
    apply Ergodic.of_preimage_eq hS
    intro A hA hAS
    have hinv : MeasurableSet[invariantFieldValue ν S] A := ⟨hA, hAS.eventuallyEq⟩
    obtain ⟨B, _, hAB⟩ := hgen.2 A hinv
    apply eventuallyEmptyOrUniv_iff.2
    by_cases h : y ∈ B
    · left
      filter_upwards [hAB, hy] with a ha hb
      simpa [ha, hb] using h
    · right
      filter_upwards [hAB, hy] with a ha hb
      simpa [ha, hb] using h

/-- A diffuse top yields a diffuse observed label and an atomless ergodic decomposition.
An almost surely constant top law yields ergodicity. -/
theorem finiteLabelDichotomy
    {X G : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (E : Subgroup G) [Finite E] {ν : Measure X} [IsProbabilityMeasure ν]
    {S : X → X} (hS : MeasurePreserving S ν ν)
    {g : X → G ⧸ E} (hg : Measurable g) (hgen : GeneratesInvariant ν S g)
    {ρ : Measure G} (hlaw : ν.map g = ρ.map (QuotientGroup.mk : G → G ⧸ E)) :
    ((∀ t : G, ρ {t} = 0) →
      (∀ z, (ν.map g) {z} = 0) ∧
      ∀ {V : Type*} [MeasurableSpace V] (v : X → V) (κ : Kernel V X) [IsMarkovKernel κ],
        AEMeasurable v ν → Disintegrates ν v id κ →
        ¬hasAtomValue S (componentDistributionValue ν v κ)) ∧
    ((∃ t : G, ρ = Measure.dirac t) → Ergodic S ν) := by
  let _ : StandardBorelSpace (G ⧸ E) := quotientStandardBorel E
  constructor
  · intro hd
    have hdiff : ∀ z, (ν.map g) {z} = 0 :=
      hlaw.symm ▸ diffuseQuotient E ρ hd
    exact ⟨hdiff, fun v κ => noErgodicAtom ν S g hg (generatorInvariant hS hgen) hdiff v κ⟩
  · rintro ⟨t, rfl⟩
    let q : G → G ⧸ E := QuotientGroup.mk
    refine (ergodicIffConstant ν S hS g hg hgen).2 ⟨q t, ?_⟩
    apply (ae_iff_prob_eq_one (hg (measurableSet_singleton (q t))).mem).2
    change ν (g ⁻¹' {q t}) = 1
    rw [← Measure.map_apply hg (measurableSet_singleton (q t)), hlaw,
      Measure.map_dirac' QuotientGroup.measurable_coe t, Measure.dirac_apply_of_mem (by rfl)]

/-- A measurable change of coordinates with measurable inverse preserves the generated
invariant field. -/
theorem mapGenerator {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure X} {S : X → X} {g : X → Y} (e : Y ≃ᵐ Z)
    (hgen : GeneratesInvariant ν S g) : GeneratesInvariant ν S (e ∘ g) := by
  refine ⟨?_, ?_⟩
  · intro B hB
    exact hgen.1 (e.measurable hB)
  · intro A hA
    obtain ⟨B, hB, hAB⟩ := hgen.2 A hA
    refine ⟨e.symm ⁻¹' B, e.symm.measurable hB, ?_⟩
    apply hAB.trans
    filter_upwards with a
    change (g a ∈ B) = (e.symm (e (g a)) ∈ B)
    rw [e.symm_apply_apply]

noncomputable local instance : MeasurableSpace Circle := borel Circle

theorem circlePower : Specs.CirclePower := by
  intro E hE
  let _ : BorelSpace Circle := ⟨rfl⟩
  let m := Nat.card E
  let _ : NeZero m := ⟨Nat.card_pos.ne'⟩
  let P : Circle →* Circle := powMonoidHom m
  have hle : E ≤ P.ker := by
    intro z hz
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz⟩ : E)))
  let f : P.ker → rootsOfUnity m ℂ := fun z =>
    ⟨Circle.toUnits z, (mem_rootsOfUnity _ _).mpr (by
      rw [← map_pow]
      exact (congrArg Circle.toUnits z.property).trans (map_one _))⟩
  have hf : Injective f := by
    intro z w h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : rootsOfUnity m ℂ => ((a : ℂˣ) : ℂ)) h
  let _ : Finite P.ker := Finite.of_injective f hf
  have hker : E = P.ker :=
    Subgroup.eq_of_le_of_card_ge hle ((Nat.card_le_card_of_injective f hf).trans_eq
      (Complex.card_rootsOfUnity m))
  let p := QuotientGroup.lift E P hle
  have hpm : Measurable p :=
    QuotientGroup.measurable_from_quotient.mpr (continuous_pow m).measurable
  have hb : Bijective p := by
    constructor
    · intro a b hab
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective b
      apply QuotientGroup.eq.mpr
      rw [hker, MonoidHom.mem_ker, map_mul, map_inv]
      change P z = P w at hab
      simp [hab]
    · intro a
      obtain ⟨z, hz⟩ := (Circle.isQuotientCoveringMap_npow m).surjective a
      exact ⟨QuotientGroup.mk z, hz⟩
  let e : (Circle ⧸ E) ≃ Circle := Equiv.ofBijective p hb
  have hes : Measurable e.symm := by
    apply ((continuous_pow m).measurable.measurable_comp_iff_of_surjective
      (Circle.isQuotientCoveringMap_npow m).surjective).1
    convert (QuotientGroup.measurable_coe : Measurable (QuotientGroup.mk : Circle → Circle ⧸ E))
      using 1
    ext z
    exact e.symm_apply_apply (QuotientGroup.mk z)
  exact ⟨⟨e, hpm, hes⟩, fun _ => rfl⟩

/-- If the observed coset generates the invariant field, its scalar power coordinate
also generates that field and equals the corresponding power of the original top. -/
theorem circlePowerGenerator {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (E : Subgroup Circle) [Finite E] {μ : Measure Ω} {S : X → X}
    {x : Ω → X} {T : Ω → Circle} {g : X → Circle ⧸ E} (hg : Measurable g)
    (heq : (QuotientGroup.mk ∘ T) =ᵐ[μ] g ∘ x)
    (hgen : GeneratesInvariant (μ.map x) S g) :
    ∃ f : X → Circle, Measurable f ∧
      (fun a => T a ^ Nat.card E) =ᵐ[μ] f ∘ x ∧ GeneratesInvariant (μ.map x) S f := by
  obtain ⟨e, he⟩ := circlePower E
  refine ⟨e ∘ g, e.measurable.comp hg, ?_, mapGenerator e hgen⟩
  filter_upwards [heq.fun_comp e] with a ha
  simpa only [Function.comp_apply, he] using ha

end ComplexShiftLimits.FiniteInvariant
