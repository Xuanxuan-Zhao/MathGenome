import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalCopies
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CodingConditionals
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.ConditionalCopies

open ConditionalCopiesSpecs (Represents)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates UniformDomain uniform)
open OrdinaryV89.CodingTransportSpec (aeClosure)
open ComplexShiftLimits.EntropySpec (IsConditionalLaw)

private theorem representedJoin {Ω X A : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    [mA : MeasurableSpace A] (μ : Measure Ω) {m : MeasurableSpace Ω} {B : Ω → X}
    (hB : @Represents Ω X mΩ mX μ m B) {a a₀ : Ω → A} (ha : a =ᵐ[μ] a₀) :
    @Represents Ω (X × A) mΩ (mX.prod mA) μ (m ⊔ MeasurableSpace.comap a mA)
      (fun x => (B x, a₀ x)) := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨b, hb, hbb⟩ := hB.1
  refine ⟨⟨fun x => (b x, a x), (hb.mono le_sup_left le_rfl).prodMk
    ((Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap a inferInstance] a).mono
      le_sup_right le_rfl), hbb.prodMk ha⟩, ?_⟩
  let C : Ω → X × A := fun x => (B x, a₀ x)
  let n := eventuallyMeasurableSpace (MeasurableSpace.comap C inferInstance) (ae μ)
  have hle : m ⊔ MeasurableSpace.comap a inferInstance ≤ n := by
    apply sup_le
    · intro t ht
      obtain ⟨s, hs, he⟩ := hB.2 t ht
      exact ⟨B ⁻¹' s, ⟨Prod.fst ⁻¹' s, measurable_fst hs, rfl⟩, he⟩
    · rintro t ⟨s, hs, rfl⟩
      exact ⟨a₀ ⁻¹' s, ⟨Prod.snd ⁻¹' s, measurable_snd hs, rfl⟩, ha.preimage s⟩
  intro t ht
  obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := hle t ht
  exact ⟨s, hs, he⟩

private theorem propertiesOfDraw {Ω X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableEq X] [MeasurableSpace Z] {μ : Measure Ω} {P : Measure Z}
    {B : Ω → X} {b : Z → X} {d : Z → Ω}
    (hB : Measurable B) (hb : Measurable b) (hd : Measurable d)
    (hmap : P.map (fun p => (b p, d p)) = μ.map (fun x => (B x, x))) :
    P.map d = μ ∧ ∀ᵐ p ∂P, B (d p) = b p := by
  have hpair := hb.prodMk hd
  have hgraph : Measurable (fun x => (B x, x)) := hB.prodMk measurable_id
  constructor
  · have h := congrArg (Measure.map Prod.snd) hmap
    rw [Measure.map_map measurable_snd hpair, Measure.map_map measurable_snd hgraph] at h
    simpa [Function.comp_def] using h
  · have h : ∀ᵐ q ∂μ.map (fun x => (B x, x)), B q.2 = q.1 := by
      have hmeas : MeasurableSet {q : X × Ω | B q.2 = q.1} :=
        measurableSet_eq_fun (hB.comp measurable_snd) measurable_fst
      exact (ae_map_iff hgraph.aemeasurable hmeas).mpr (Eventually.of_forall fun _ => rfl)
    rw [← hmap] at h
    exact ae_of_ae_map hpair.aemeasurable h

theorem conditionalCopies : ConditionalCopiesSpecs.ConditionalCopies := by
  intro Ω ι mΩ hΩ hι A mA hA μ hμ m hm r hr
  let : MeasurableSpace Ω := mΩ
  obtain ⟨b, B, hb, hB, hbb, hsets, _⟩ :=
    CompletedLaws.moduloNullLaw μ m hm (id : Ω → Ω) measurable_id.nullMeasurable
  have hrep : Represents μ m B := ⟨⟨b, hb, hbb⟩, hsets⟩
  have hrf (i : ι) : EventuallyMeasurable (MeasurableSpace.comap B inferInstance) (ae μ) (r i) := by
    intro t ht
    obtain ⟨s, hs, he⟩ := hr i ht
    obtain ⟨u, hu, hsu⟩ := hsets s hs
    exact ⟨B ⁻¹' u, ⟨u, hu, rfl⟩, he.trans hsu⟩
  choose R hR hread using fun i => (CompletedLaws.factorization μ B (r i)).mp (hrf i)
  let : ∀ i, MeasurableEq (A i) := fun i => inferInstance
  obtain ⟨hU, κ, hκ, hlaw, S, hS, hSκ, hjoint, h₁, h₂, _, _⟩ :=
    ComplexShiftLimits.Companion.CodingConditionals.conditionalCopies μ B id
      (fun i x => R i (B x)) R hB measurable_id.aemeasurable
      (fun i => (hR i).comp hB) hR (fun _ => EventuallyEq.rfl)
  let P := (μ.map B).prod (uniform.prod uniform)
  let d₁ : (ℕ → Bool) × UniformDomain × UniformDomain → Ω := fun p => S (p.1, p.2.1)
  let d₂ : (ℕ → Bool) × UniformDomain × UniformDomain → Ω := fun p => S (p.1, p.2.2)
  have hm₁ : Measurable d₁ := hS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm₂ : Measurable d₂ := hS.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  obtain ⟨hp₁, hg₁⟩ := propertiesOfDraw hB measurable_fst hm₁ h₁
  obtain ⟨hp₂, hg₂⟩ := propertiesOfDraw hB measurable_fst hm₂ h₂
  have hreads := ae_all_iff.mpr hread
  refine ⟨hU, B, R, hB, hrep, hR, hreads, κ, hκ, hlaw, S, hS, hSκ, hjoint,
    h₁, h₂, ?_⟩
  have hreads₁ : ∀ᵐ x ∂P.map d₁, ∀ i, r i x = R i (B x) := hp₁.symm ▸ hreads
  have hreads₂ : ∀ᵐ x ∂P.map d₂, ∀ i, r i x = R i (B x) := hp₂.symm ▸ hreads
  filter_upwards [hg₁, hg₂, ae_of_ae_map hm₁.aemeasurable hreads₁,
    ae_of_ae_map hm₂.aemeasurable hreads₂] with p h₁ h₂ hr₁ hr₂
  exact ⟨h₁, h₂, fun i => ⟨(hr₁ i).trans (congrArg (R i) h₁),
    (hr₂ i).trans (congrArg (R i) h₂)⟩⟩

private theorem pairMarginals {X Ω Z : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [MeasurableSpace Z] {ν : Measure X} [SFinite ν] {P : Measure Z}
    {κ : Kernel X Ω} [IsMarkovKernel κ] {b : Z → X} {d e : Z → Ω}
    (hb : Measurable b) (hd : Measurable d) (he : Measurable e)
    (h : P.map (fun p => (b p, d p, e p)) = ν ⊗ₘ (κ ×ₖ κ)) :
    P.map (fun p => (b p, d p)) = ν ⊗ₘ κ ∧
    P.map (fun p => (b p, e p)) = ν ⊗ₘ κ := by
  constructor
  · have h' := congrArg (Measure.map (Prod.map id Prod.fst)) h
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) (hb.prodMk (hd.prodMk he)),
      ← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod] at h'
    exact h'
  · have h' := congrArg (Measure.map (Prod.map id Prod.snd)) h
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) (hb.prodMk (hd.prodMk he)),
      ← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod] at h'
    exact h'

open private map_fibers from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApKernels

theorem nestedCopies : ConditionalCopiesSpecs.NestedCopies := by
  intro Ω A mΩ hΩ mA hA μ hμ m hm a ha
  let : MeasurableSpace Ω := mΩ
  obtain ⟨b, B, hb, hB, hbb, hsets, _⟩ :=
    CompletedLaws.moduloNullLaw μ m hm (id : Ω → Ω) measurable_id.nullMeasurable
  have hrep : Represents μ m B := ⟨⟨b, hb, hbb⟩, hsets⟩
  obtain ⟨a₀, ha₀, haa⟩ := ha.aemeasurable
  obtain ⟨hU, κ, η, hκ, hη, hbase, haug, S, T, hS, hT, hSκ, hTη, hindep, h₁, h₂, h₃, hphase⟩ :=
    ComplexShiftLimits.Companion.CodingConditionals.nestedCopies μ B id a₀ hB
      measurable_id.aemeasurable ha₀
  have hfac : μ.map (fun x => (B x, a x)) = μ.map (fun x => (B x, a₀ x)) :=
    Measure.map_congr (EventuallyEq.rfl.prodMk haa)
  have haug' : Disintegrates μ (fun x => (B x, a x)) id η := by
    unfold Disintegrates at haug ⊢
    rw [hfac]
    exact haug.trans (Measure.map_congr ((EventuallyEq.rfl.prodMk haa).prodMk EventuallyEq.rfl)).symm
  let : IsProbabilityMeasure uniform := hU
  let P := ((μ.map B).prod uniform).prod (uniform.prod uniform)
  let b' : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → (ℕ → Bool) :=
    fun p => p.1.1
  let d₁ : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → Ω := fun p => S p.1
  let d₂ : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → Ω :=
    fun p => S (b' p, p.2.1)
  let d₃ : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain → Ω :=
    fun p => T ((b' p, a₀ (d₁ p)), p.2.2)
  have hb' : Measurable b' := measurable_fst.comp measurable_fst
  have hd₁ : Measurable d₁ := hS.comp measurable_fst
  have hd₂ : Measurable d₂ := hS.comp (hb'.prodMk (measurable_fst.comp measurable_snd))
  have hd₃ : Measurable d₃ :=
    hT.comp ((hb'.prodMk (ha₀.comp hd₁)).prodMk (measurable_snd.comp measurable_snd))
  let : IsProbabilityMeasure (μ.map B) := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 hμ
  have hp₁ := pairMarginals hb' hd₁ hd₂ h₁
  have hp₃ := pairMarginals hb' hd₃ hd₂ h₂
  obtain ⟨hm₁, hg₁⟩ := propertiesOfDraw hB hb' hd₁ (hp₁.1.trans hbase)
  obtain ⟨_, hg₂⟩ := propertiesOfDraw hB hb' hd₂ (hp₁.2.trans hbase)
  obtain ⟨hm₃, hg₃⟩ := propertiesOfDraw hB hb' hd₃ (hp₃.1.trans hbase)
  refine ⟨hU, B, a₀, hB, hrep, ha₀, haa, representedJoin μ hrep haa, κ, η, hκ, hη,
    hbase, haug', S, T, hS, hT, hSκ, hTη, h₁, h₂, ?_, ?_, ?_⟩
  · let F : (ℕ → Bool) × UniformDomain → (ℕ → Bool) × Ω := fun p => (p.1, S p)
    let ρ := μ.map (fun x => (B x, x))
    have hF : Measurable F := measurable_fst.prodMk hS
    have hFpush : ((μ.map B).prod uniform).map F = ρ := by
      change _ = μ.map (fun x => (B x, id x))
      rw [← hbase, ← Measure.compProd_const]
      exact map_fibers _ _ _ S hS fun z => by rw [Kernel.const_apply, hSκ]
    let J : ((ℕ → Bool) × UniformDomain) × UniformDomain × UniformDomain →
        ((ℕ → Bool) × Ω) × UniformDomain × UniformDomain := Prod.map F id
    have hJ : Measurable J := hF.prodMap measurable_id
    have hJpush : P.map J = ρ.prod (uniform.prod uniform) := by
      symm
      simpa only [Measure.map_id, hFpush] using
        Measure.map_prod_map ((μ.map B).prod uniform) (uniform.prod uniform) hF
          (measurable_id (α := UniformDomain × UniformDomain))
    let G : ((ℕ → Bool) × Ω) × UniformDomain × UniformDomain → Ω × Ω :=
      fun p => (S (p.1.1, p.2.1), T ((p.1.1, a₀ p.1.2), p.2.2))
    have hG : Measurable G :=
      (hS.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
      (hT.comp (((measurable_fst.comp measurable_fst).prodMk
        (ha₀.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_snd)))
    change P.map ((fun p => (p.1, G p)) ∘ J) = _
    rw [← Measure.map_map (measurable_fst.prodMk hG) hJ, hJpush, ← Measure.compProd_const]
    exact map_fibers _ _ _ G hG fun z => by
      simpa only [Kernel.const_apply, Kernel.prod_apply, Kernel.comap_apply] using hindep z.1 z.2
  · rw [hfac]
    exact h₃
  · have he₁ : a =ᵐ[P.map d₁] a₀ := hm₁.symm ▸ haa
    have he₃ : a =ᵐ[P.map d₃] a₀ := hm₃.symm ▸ haa
    filter_upwards [hg₁, hg₂, hg₃, hphase, ae_of_ae_map hd₁.aemeasurable he₁,
      ae_of_ae_map hd₃.aemeasurable he₃] with p hb₁ hb₂ hb₃ hphase' he₁' he₃'
    exact ⟨hb₁, hb₂, hb₃, he₁'.trans (hphase'.trans he₃'.symm)⟩

private theorem lintegral_completion_restrict {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {s : Set Ω} (_hs : NullMeasurableSet s μ) {d : Ω → ℝ≥0∞}
    (hd : AEMeasurable d μ) :
    ∫⁻ x in s, d x ∂μ.completion = ∫⁻ x in s, d x ∂μ := by
  obtain ⟨d₀, hd₀, he⟩ := hd
  let mC := eventuallyMeasurableSpace mΩ (ae μ)
  let μC : @Measure Ω mC := μ.completion
  change (∫⁻ x in s, d x ∂μC) = _
  have he' : d =ᵐ[μC] d₀ := he
  have hmap : @Measure.map Ω Ω mC mΩ id (μC.restrict s) = μ.restrict s := by
    apply @Measure.ext Ω mΩ
    intro t ht
    have hi : @Measurable Ω Ω mC mΩ id := fun _ hv => hv.nullMeasurableSet
    rw [Measure.map_apply hi ht, Measure.restrict_apply (hi ht),
      Measure.restrict_apply₀ ht.nullMeasurableSet]
    rfl
  calc
    _ = ∫⁻ x in s, d₀ x ∂μC := lintegral_congr_ae (ae_restrict_le he')
    _ = ∫⁻ x in s, d₀ x ∂μ := by
      rw [← hmap]
      have hi : @Measurable Ω Ω mC mΩ id := fun _ ht => ht.nullMeasurableSet
      exact (@lintegral_map Ω Ω mC mΩ (μC.restrict s) d₀ id hd₀ hi).symm
    _ = _ := lintegral_congr_ae (ae_restrict_le he.symm)

open private compProd_map_rectangle map_joint_rectangle
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration

/-- A kernel over a representative factor gives a conditional law for the
original field by evaluation along the field-measurable version of the factor. -/
theorem conditionalLawOfFactor {Ω X Y : Type*} [mΩ : MeasurableSpace Ω]
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) {B : Ω → X} (hB : @Measurable Ω X mΩ mX B)
    (hrep : @Represents Ω X mΩ mX μ m B) {W : Ω → Y}
    (hW : @AEMeasurable Ω Y mY mΩ W μ) (κ : Kernel X Y) [IsMarkovKernel κ]
    (hκ : @Disintegrates Ω X Y mΩ mX mY μ B W κ) :
    ∃ b : Ω → X, Measurable[m] b ∧ b =ᵐ[μ] B ∧
      @IsConditionalLaw Ω Y mΩ mY μ m W (fun x => ⟨κ (b x), inferInstance⟩) := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨b, hb, hbb⟩ := hrep.1
  refine ⟨b, hb, hbb, (κ.measurable.comp hb).subtype_mk, fun s hs t ht => ?_⟩
  obtain ⟨u, hu, htu⟩ := hrep.2 t ht
  have htu' : t =ᵐ[μ.completion] B ⁻¹' u := htu
  have hbb' : (fun x => κ (b x) s) =ᵐ[μ.completion] fun x => κ (B x) s :=
    hbb.mono fun x hx => congrArg (fun z => κ z s) hx
  unfold Disintegrates at hκ
  calc
    _ = ∫⁻ x in B ⁻¹' u, κ (b x) s ∂μ.completion := setLIntegral_congr htu'
    _ = ∫⁻ x in B ⁻¹' u, κ (B x) s ∂μ.completion :=
      lintegral_congr_ae (ae_restrict_le hbb')
    _ = ∫⁻ x in B ⁻¹' u, κ (B x) s ∂μ :=
      lintegral_completion_restrict μ (hB hu).nullMeasurableSet
        ((κ.measurable_coe hs).comp hB).aemeasurable
    _ = ((μ.map B) ⊗ₘ κ) (u ×ˢ s) := (compProd_map_rectangle hB κ hu hs).symm
    _ = μ (B ⁻¹' u ∩ W ⁻¹' s) := hκ ▸ map_joint_rectangle hB.aemeasurable hW hu hs
    _ = _ := measure_congr (htu.symm.inter EventuallyEq.rfl)

theorem densityInvariance : ConditionalCopiesSpecs.DensityInvariance := by
  intro Ω Y mΩ mY μ hμ m hm W K hW hK d hd hprob
  let : MeasurableSpace Ω := mΩ
  obtain ⟨d₀, hd₀, hdd⟩ := (CompletedLaws.measurableVersion μ m d).mp hd
  rw [withDensity_congr_ae hdd] at hprob ⊢
  let ν : @Measure Ω mΩ := @Measure.withDensity Ω mΩ μ d₀
  let mc : MeasurableSpace Ω := eventuallyMeasurableSpace mΩ (ae μ)
  let nc : MeasurableSpace Ω := eventuallyMeasurableSpace mΩ (ae ν)
  let μc : @Measure Ω mc := μ.completion
  let νc : @Measure Ω nc := @Measure.completion _ _ ν
  have hcd : Measurable[mc] d₀ := hd₀.mono hm le_rfl
  have hle : mc ≤ nc := fun t hs => @NullMeasurableSet.mono_ac Ω _ _ _ _ hs (withDensity_absolutelyContinuous μ d₀)
  have hda : AEMeasurable d₀ μ :=
    NullMeasurable.aemeasurable (show @NullMeasurable Ω ℝ≥0∞ mΩ _ d₀ μ from hcd)
  have hνc : νc.trim hle = μc.withDensity d₀ := by
    apply @Measure.ext Ω mc
    intro t ht
    rw [trim_measurableSet_eq hle ht, withDensity_apply _ ht]
    have htn : @NullMeasurableSet Ω mΩ t μ := ht
    calc
      νc t = ν t := rfl
      _ = ∫⁻ x in t, d₀ x ∂μ := withDensity_apply₀ d₀ htn
      _ = _ := (@lintegral_completion_restrict Ω mΩ μ t htn d₀ hda).symm
  refine ⟨hK.1, fun s hs t ht => ?_⟩
  let k : Ω → ℝ≥0∞ := fun x => (K x : Measure Y) s
  have hk : Measurable[m] k := (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hK.1)
  let E := W ⁻¹' s
  have hE : MeasurableSet[mc] E := hW hs
  have htc := hm t ht
  have hkc := hk.mono hm le_rfl
  have htest : (μc.withDensity k).trim hm = (μc.restrict E).trim hm := by
    apply @Measure.ext Ω m
    intro u hu
    rw [trim_measurableSet_eq hm hu, trim_measurableSet_eq hm hu, withDensity_apply _ (hm u hu),
      Measure.restrict_apply (hm u hu)]
    exact hK.2 s hs u hu
  have hweighted := congrArg (fun ρ : @Measure Ω m => ρ.withDensity d₀) htest
  rw [← trim_withDensity hm hd₀, ← trim_withDensity hm hd₀,
    ← withDensity_mul μc hkc hcd, mul_comm,
    withDensity_mul μc hcd hkc, ← restrict_withDensity hE] at hweighted
  have heval := congrArg (fun ρ : @Measure Ω m => ρ t) hweighted
  rw [trim_measurableSet_eq hm ht, trim_measurableSet_eq hm ht, withDensity_apply _ htc,
    Measure.restrict_apply htc, ← hνc, setLIntegral_trim hle hkc htc,
    trim_measurableSet_eq hle (htc.inter hE)] at heval
  exact heval

theorem transport : ConditionalCopiesSpecs.Transport := by
  intro Ω Δ Y mΩ mΔ mY μ ν hμ hν m n f hf hn hfields W K hW hK
  let : MeasurableSpace Ω := mΩ
  let : MeasurableSpace Δ := mΔ
  let mc := eventuallyMeasurableSpace mΩ (ae μ)
  let nc := eventuallyMeasurableSpace mΔ (ae ν)
  let μc : @Measure Ω mc := μ.completion
  let νc : @Measure Δ nc := ν.completion
  have hfc : @MeasurePreserving Ω Δ mc nc f μc νc := by
    have hfcm : @Measurable Ω Δ mc nc f := fun s hs =>
      @NullMeasurableSet.preimage Ω Δ mΩ mΔ μ ν f s hs (@MeasurePreserving.quasiMeasurePreserving Ω Δ mΩ mΔ μ ν f hf)
    refine ⟨hfcm, ?_⟩
    apply @Measure.ext Δ nc
    intro s hs
    rw [Measure.map_apply hfcm hs]
    exact @MeasurePreserving.measure_preimage Ω Δ mΩ mΔ μ ν f hf s hs
  have hKm : Measurable[n.comap f] (K ∘ f) :=
    hK.1.comp (Measurable.of_comap_le le_rfl)
  have hle : n.comap f ≤ @aeClosure Ω mΩ μ (n.comap f) :=
    fun t ht => ⟨t, ht, EventuallyEq.rfl⟩
  refine ⟨hfields ▸ hKm.mono hle le_rfl, fun s hs t ht => ?_⟩
  rw [hfields] at ht
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := ht
  have he' : t =ᵐ[μc] f ⁻¹' u := he
  have hEval : Measurable[nc] (fun x => (K x : Measure Y) s) :=
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hK.1)).mono hn le_rfl
  change (∫⁻ x in t, (K (f x) : Measure Y) s ∂μc) =
    μc (t ∩ f ⁻¹' (W ⁻¹' s))
  calc
    _ = ∫⁻ x in f ⁻¹' u, (K (f x) : Measure Y) s ∂μc := setLIntegral_congr he'
    _ = ∫⁻ x in u, (K x : Measure Y) s ∂νc := by
      rw [← hfc.map_eq]
      exact (setLIntegral_map (hn u hu) hEval hfc.measurable).symm
    _ = νc (u ∩ W ⁻¹' s) := hK.2 s hs u hu
    _ = μc (f ⁻¹' u ∩ f ⁻¹' (W ⁻¹' s)) := by
      have hset : MeasurableSet[nc] (u ∩ W ⁻¹' s) := (hn u hu).inter (hW hs)
      exact (hfc.measure_preimage hset.nullMeasurableSet).symm
    _ = _ := measure_congr (he'.symm.inter EventuallyEq.rfl)

end ArithmeticShiftLaws.ConditionalCopies
