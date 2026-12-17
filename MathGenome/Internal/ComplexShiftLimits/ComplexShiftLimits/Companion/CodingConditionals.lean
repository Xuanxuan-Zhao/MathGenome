import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CodingConditionals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApKernels
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.Companion.CodingConditionals

open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform Disintegrates)
open OrdinaryV89.CodingTransportSpec (aeClosure IsConditionalLaw)

theorem conditionalLaw : Specs.ConditionalLaw :=
  OrdinaryV89.ApDisintegration.conditionalLaw

theorem conditionalCopies : Specs.ConditionalCopies := by
  intro Ω X K ι mΩ mX mK hK hι A mA eqA μ hμ B W a r hB hW ha hr hread
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  let κ := condDistrib W B μ
  have hκ : Disintegrates μ B W κ := compProd_map_condDistrib hB.aemeasurable hW
  obtain ⟨hU, S, hS, hdraw, hpair, _, _, hfirst, hsecond⟩ :=
    OrdinaryV89.ApKernels.pairSampling μ B W κ hB hW hκ
  let := hU
  let P := (μ.map B).prod (uniform.prod uniform)
  let J : X × UniformDomain × UniformDomain → X × K × K :=
    fun p => (p.1, S (p.1, p.2.1), S (p.1, p.2.2))
  have hJ : Measurable J := by fun_prop
  have hpush : P.map J = (μ.map B) ⊗ₘ (κ ×ₖ κ) := by
    unfold Disintegrates at hpair
    have hbase : P.map Prod.fst = μ.map B := by simp [P]
    exact hpair.symm.trans (congrArg (· ⊗ₘ (κ ×ₖ κ)) hbase)
  obtain ⟨hcoord, hshared⟩ :=
    OrdinaryV89.ApKernels.sharedCoordinates μ B W κ hB hW hκ a r ha hr hread
  refine ⟨hU, κ, inferInstance, hκ, S, hS, hdraw, hpush, hfirst, hsecond, hcoord, ?_⟩
  rw [← hpush] at hshared
  exact ae_of_ae_map hJ.aemeasurable hshared

open private map_fibers from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApKernels

theorem nestedCopies : Specs.NestedCopies := by
  intro Ω X K A mΩ mX mK hK mA hA μ hμ B W a hB hW ha
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  let C : Ω → X × A := fun ω => (B ω, a (W ω))
  have hC : AEMeasurable C μ := hB.aemeasurable.prodMk (ha.comp_aemeasurable hW)
  let κ := condDistrib W B μ
  let η := condDistrib W C μ
  have hκ : Disintegrates μ B W κ := compProd_map_condDistrib hB.aemeasurable hW
  have hη : Disintegrates μ C W η := compProd_map_condDistrib hC hW
  obtain ⟨hU, S, T, hS, hT, hSκ, hTη, hindep, h₁, h₂, h₃, hphase⟩ :=
    OrdinaryV89.ApKernels.nestedSampling μ B W a κ η hB hW ha hκ hη
  let := hU
  let ρ := μ.map (fun ω => (B ω, W ω))
  let Q := ρ.prod (uniform.prod uniform)
  let P := ((μ.map B).prod uniform).prod (uniform.prod uniform)
  let F : X × UniformDomain → X × K := fun p => (p.1, S p)
  have hF : Measurable F := measurable_fst.prodMk hS
  have hFpush : ((μ.map B).prod uniform).map F = ρ := by
    change _ = μ.map (fun ω => (B ω, W ω))
    rw [← hκ, ← Measure.compProd_const]
    exact map_fibers _ _ _ S hS fun x => by rw [Kernel.const_apply, hSκ]
  let J : (X × UniformDomain) × UniformDomain × UniformDomain →
      (X × K) × UniformDomain × UniformDomain := Prod.map F id
  have hJ : Measurable J := hF.prodMap measurable_id
  have hpush : P.map J = Q := by
    symm
    simpa only [Measure.map_id, hFpush] using
      Measure.map_prod_map ((μ.map B).prod uniform) (uniform.prod uniform) hF
        (measurable_id (α := UniformDomain × UniformDomain))
  let b : (X × K) × UniformDomain × UniformDomain → X := fun p => p.1.1
  let x₁ : (X × K) × UniformDomain × UniformDomain → K := fun p => p.1.2
  let x₂ : (X × K) × UniformDomain × UniformDomain → K := fun p => S (b p, p.2.1)
  let x₃ : (X × K) × UniformDomain × UniformDomain → K :=
    fun p => T ((b p, a (x₁ p)), p.2.2)
  have hb : Measurable b := measurable_fst.comp measurable_fst
  have hx₁ : Measurable x₁ := measurable_snd.comp measurable_fst
  have hx₂ : Measurable x₂ := hS.comp (hb.prodMk (measurable_fst.comp measurable_snd))
  have hx₃ : Measurable x₃ := hT.comp ((hb.prodMk (ha.comp hx₁)).prodMk
    (measurable_snd.comp measurable_snd))
  refine ⟨hU, κ, η, inferInstance, inferInstance, hκ, hη, S, T,
    hS, hT, hSκ, hTη, hindep, ?_, ?_, ?_, ?_⟩
  · change P.map ((fun p => (b p, x₁ p, x₂ p)) ∘ J) = _
    rw [← Measure.map_map (hb.prodMk (hx₁.prodMk hx₂)) hJ, hpush]
    exact h₁
  · change P.map ((fun p => (b p, x₃ p, x₂ p)) ∘ J) = _
    rw [← Measure.map_map (hb.prodMk (hx₃.prodMk hx₂)) hJ, hpush]
    exact h₂
  · change P.map ((fun p => ((b p, a (x₁ p)), x₁ p, x₃ p)) ∘ J) = _
    have hG : Measurable (fun p => ((b p, a (x₁ p)), x₁ p, x₃ p)) :=
      (hb.prodMk (ha.comp hx₁)).prodMk (hx₁.prodMk hx₃)
    rw [← Measure.map_map hG hJ, hpush]
    exact h₃
  · change ∀ᵐ p ∂Q, a (x₁ p) = a (x₃ p) at hphase
    rw [← hpush] at hphase
    exact ae_of_ae_map hJ.aemeasurable hphase

open private compProd_map_rectangle map_joint_rectangle
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration

theorem eventTests : Specs.EventTests := by
  intro Ω K mΩ mK μ hμ m hm W κ hκ hW
  have hId : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  let μm := @Measure.map Ω Ω mΩ m id μ
  have : IsFiniteMeasure μm := @Measure.isFiniteMeasure_map Ω Ω m mΩ μ _ id
  let Λ := @Measure.map Ω (Ω × K) mΩ (m.prod mK) (fun ω => (ω, W ω)) μ
  change μm ⊗ₘ κ = Λ ↔ @IsConditionalLaw Ω mΩ K mK μ m W κ
  have hleft (s : Set Ω) (t : Set K) (hs : MeasurableSet[m] s) (ht : MeasurableSet t) :
      (μm ⊗ₘ κ) (s ×ˢ t) = ∫⁻ ω in s, κ ω t ∂μ :=
    @compProd_map_rectangle Ω Ω K mΩ m mK μ _ id hId κ hκ s t hs ht
  have hright (s : Set Ω) (t : Set K) (hs : MeasurableSet[m] s) (ht : MeasurableSet t) :
      Λ (s ×ˢ t) = μ (s ∩ W ⁻¹' t) :=
    @map_joint_rectangle Ω Ω K mΩ m mK μ id W (aemeasurable_id'' μ hm) hW s t hs ht
  constructor
  · intro h
    refine ⟨fun _ => inferInstance, fun t ht => ⟨κ.measurable_coe ht, fun s hs => ?_⟩⟩
    rw [← hleft s t hs ht, h, hright s t hs ht]
  · intro h
    apply @Measure.ext_prod Ω K m mK
    intro s t hs ht
    rw [hleft s t hs ht, hright s t hs ht]
    exact (h.2 t ht).2 s hs

theorem densityInvariance : Specs.DensityInvariance := by
  intro Ω K mΩ mK μ hμ m hm W κ hκ hW hLaw d hd hprob
  obtain ⟨d₀, h₀, hd₀⟩ := hd
  rw [withDensity_congr_ae hd₀] at hprob ⊢
  exact @OrdinaryV89.ApDisintegration.densityInvariance Ω Ω K mΩ m mK μ hμ id W κ hκ
    (measurable_id'' hm) hW hLaw d₀ (Measurable.of_comap_le (h₀.comap_le.trans MeasurableSpace.comap_id.ge)) hprob

theorem transport : Specs.Transport := by
  intro Ω Δ K mΩ mΔ mK μ ν hμ hν m n f W κ hf hn hfields hκ hW
  let _ : MeasurableSpace Ω := mΩ
  let _ : MeasurableSpace Δ := mΔ
  refine ⟨fun x => hκ.1 (f x), fun t ht => ?_⟩
  obtain ⟨hκt, htest⟩ := hκ.2 t ht
  have hread : Measurable[n.comap f] (fun x => κ (f x) t) :=
    hκt.comp (Measurable.of_comap_le le_rfl)
  have hle : n.comap f ≤ @aeClosure Ω mΩ μ (n.comap f) :=
    fun s hs => ⟨s, hs, EventuallyEq.rfl⟩
  refine ⟨hfields ▸ hread.mono hle le_rfl, fun s hs => ?_⟩
  rw [hfields] at hs
  obtain ⟨_, ⟨c, hc, rfl⟩, hsc⟩ := hs
  have hcm : MeasurableSet c := hn c hc
  have hmap : (μ.restrict (f ⁻¹' c)).map f = ν.restrict c := by
    rw [← Measure.restrict_map hf.measurable hcm, hf.map_eq]
  change (∫⁻ x in s, κ (f x) t ∂μ) = μ (s ∩ f ⁻¹' (W ⁻¹' t))
  calc
    _ = ∫⁻ x in f ⁻¹' c, κ (f x) t ∂μ := setLIntegral_congr hsc
    _ = ∫⁻ x in c, κ x t ∂ν := by
      rw [← hmap, lintegral_map (hκt.mono hn le_rfl) hf.measurable]
    _ = ν (c ∩ W ⁻¹' t) := htest c hc
    _ = μ (f ⁻¹' c ∩ f ⁻¹' (W ⁻¹' t)) :=
      (hf.measure_preimage (hcm.nullMeasurableSet.inter (hW.nullMeasurable ht))).symm
    _ = _ := measure_congr (hsc.symm.inter EventuallyEq.rfl)

end ComplexShiftLimits.Companion.CodingConditionals
