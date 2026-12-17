import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StationaryCoupling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalLaws
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace ComplexShiftLimits.StationaryCoupling

open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

noncomputable def relativeProduct {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] (ν : Measure V) (κ : Kernel V A) (η : Kernel V B) :
    Measure (A × B) := Specs.relativeProduct ν κ η

private theorem map_compProd_with_inverse {V A : Type*} [MeasurableSpace V] [MeasurableSpace A]
    (ν : Measure V) [IsFiniteMeasure ν] (κ : Kernel V A) [IsMarkovKernel κ]
    (S S_inv : V → V) (T : A → A) (hS : MeasurePreserving S ν ν)
    (hT : Measurable T) (hSinv : Measurable S_inv) (hinv : S_inv ∘ S =ᵐ[ν] id) :
    (ν ⊗ₘ κ).map (Prod.map S T) =
      ν ⊗ₘ ((κ.map T).comap S_inv hSinv) := by
  let η := (κ.map T).comap S_inv hSinv
  have hm := hS.measurable.prodMap hT
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs)]
  change _ = (ν ⊗ₘ η) s
  rw [Measure.compProd_apply hs]
  conv_rhs => rw [← hS.map_eq,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hS.measurable]
  apply lintegral_congr_ae
  filter_upwards [hinv] with b hb
  change S_inv (S b) = b at hb
  dsimp only [η]
  rw [Kernel.comap_apply, hb, Kernel.map_apply' _ hT _
    (measurable_prodMk_left hs)]
  rfl

theorem equivariance : Specs.Equivariance := by
  intro A V _ _ _ _ μ hμ v T S S_inv κ hκ hv hT hS hSinv hinv hcomm hlaw
  let η := (κ.map T).comap S_inv hSinv
  have : IsMarkovKernel (κ.map T) := Kernel.IsMarkovKernel.map κ hT.measurable
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.comap _ _
  have hpair : AEMeasurable (fun a => (v a, id a)) μ := hv.prodMk aemeasurable_id
  have hm := hS.measurable.prodMap hT.measurable
  have hη : Disintegrates μ v id η := by
    unfold Disintegrates at hlaw ⊢
    calc
      _ = ((μ.map v) ⊗ₘ κ).map (Prod.map S T) :=
        (map_compProd_with_inverse _ κ S S_inv T hS hT.measurable hSinv hinv).symm
      _ = μ.map (fun a => (S (v a), T a)) := by
        rw [hlaw]
        exact hm.aemeasurable.map_map_of_aemeasurable hpair
      _ = μ.map (fun a => (v (T a), T a)) :=
        Measure.map_congr (hcomm.symm.mono fun a ha => congrArg (fun b => (b, T a)) ha)
      _ = _ := by
        have hp : AEMeasurable (fun a => (v a, id a)) (μ.map T) := hT.map_eq.symm ▸ hpair
        exact (hp.map_map_of_aemeasurable hT.measurable.aemeasurable).symm.trans
          (congrArg _ hT.map_eq)
  have heq : η =ᵐ[μ.map v] κ :=
    ConditionalLaws.uniqueness μ v id η κ hv aemeasurable_id hη hlaw
  have h := ae_of_ae_map hS.measurable.aemeasurable (hS.map_eq.symm ▸ heq)
  filter_upwards [h, hinv] with b hb hi
  change S_inv (S b) = b at hi
  simpa only [η, Kernel.comap_apply, hi, Kernel.map_apply _ hT.measurable] using hb

private theorem marginal_of_disintegrates
    {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    (μ : Measure A) [IsProbabilityMeasure μ] (v : A → V) (hv : AEMeasurable v μ)
    (κ : Kernel V A) [IsMarkovKernel κ] (h : Disintegrates μ v id κ) :
    κ ∘ₘ μ.map v = μ := by
  unfold Disintegrates at h
  rw [← Measure.snd_compProd, h, Measure.snd,
    measurable_snd.aemeasurable.map_map_of_aemeasurable (hv.prodMk aemeasurable_id)]
  exact Measure.map_id

private theorem relativeProduct_spec
    {A B V : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure B) [IsProbabilityMeasure ρ]
    (v : A → V) (w : B → V) (κ : Kernel V A) (η : Kernel V B)
    [IsMarkovKernel κ] [IsMarkovKernel η]
    (hv : AEMeasurable v μ) (hw : AEMeasurable w ρ) (hlaw : μ.map v = ρ.map w)
    (hκ : Disintegrates μ v id κ) (hη : Disintegrates ρ w id η) :
    Specs.HasRelativeProduct μ ρ v w κ η := by
  let ν := μ.map v
  let l := κ ×ₖ η
  let π := Specs.relativeProduct ν κ η
  let joint := ν ⊗ₘ l
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hv).2 inferInstance
  have hπ : joint.map Prod.snd = π := Measure.snd_compProd _ _
  have hl : IsProbabilityMeasure π := by
    change IsProbabilityMeasure (l ∘ₘ ν)
    infer_instance
  have hfst : π.map Prod.fst = μ := by
    change (l ∘ₘ ν).map Prod.fst = μ
    rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
    exact marginal_of_disintegrates μ v hv κ hκ
  have hsnd : π.map Prod.snd = ρ := by
    change (l ∘ₘ ν).map Prod.snd = ρ
    rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
    change η ∘ₘ μ.map v = ρ
    rw [hlaw]
    exact marginal_of_disintegrates ρ w hw η hη
  let v₀ := hv.mk v
  let w₀ := hw.mk w
  have hv₀ := hv.measurable_mk
  have hw₀ := hw.measurable_mk
  have hκ₀ : Disintegrates μ v₀ id κ := by
    unfold Disintegrates at *
    rw [← Measure.map_congr hv.ae_eq_mk]
    exact hκ.trans (Measure.map_congr (hv.ae_eq_mk.mono fun a ha => Prod.ext ha rfl))
  have hη₀ : Disintegrates ρ w₀ id η := by
    unfold Disintegrates at *
    rw [← Measure.map_congr hw.ae_eq_mk]
    exact hη.trans (Measure.map_congr (hw.ae_eq_mk.mono fun a ha => Prod.ext ha rfl))
  have hfv := ConditionalLaws.fibreConcentration μ v₀ κ hv₀ hκ₀
  have hfw := ConditionalLaws.fibreConcentration ρ w₀ η hw₀ hη₀
  rw [← Measure.map_congr hv.ae_eq_mk] at hfv
  rw [← Measure.map_congr hw.ae_eq_mk, ← hlaw] at hfw
  have hgraph : ∀ᵐ p ∂joint, v₀ p.2.1 = p.1 ∧ w₀ p.2.2 = p.1 := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (measurableSet_eq_fun (hv₀.comp (measurable_fst.comp measurable_snd))
        measurable_fst).inter (measurableSet_eq_fun
        (hw₀.comp (measurable_snd.comp measurable_snd)) measurable_fst)
    · filter_upwards [hfv, hfw] with b hb hc
      have hrect : (l b) ((v₀ ⁻¹' {b}) ×ˢ (w₀ ⁻¹' {b})) = 1 := by
        rw [Kernel.prod_apply, Measure.prod_prod, hb, hc, mul_one]
      exact (ae_iff.2 ((prob_compl_eq_zero_iff
        ((hv₀ (measurableSet_singleton b)).prod (hw₀ (measurableSet_singleton b)))).2 hrect))
  have hvπ : ∀ᵐ p ∂π, v p.1 = v₀ p.1 := by
    exact ae_of_ae_map measurable_fst.aemeasurable
      ((congrArg (fun m => v =ᵐ[m] v₀) hfst).mpr hv.ae_eq_mk)
  have hwπ : ∀ᵐ p ∂π, w p.2 = w₀ p.2 := by
    exact ae_of_ae_map measurable_snd.aemeasurable
      ((congrArg (fun m => w =ᵐ[m] w₀) hsnd).mpr hw.ae_eq_mk)
  have hvw₀ : ∀ᵐ p ∂π, v₀ p.1 = w₀ p.2 := by
    rw [← hπ]
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hv₀.comp measurable_fst) (hw₀.comp measurable_snd))).2
      (hgraph.mono fun _ hp => hp.1.trans hp.2.symm)
  have hjoint : joint = π.map (fun p => (v₀ p.1, p)) := by
    rw [← hπ, Measure.map_map ((hv₀.comp measurable_fst).prod measurable_id) measurable_snd]
    exact Measure.map_id.symm.trans (Measure.map_congr
      (hgraph.mono fun p hp => Prod.ext hp.1.symm rfl))
  have hbase : π.map (v ∘ Prod.fst) = ν := by
    have hv' : AEMeasurable v (π.map Prod.fst) := hfst.symm ▸ hv
    rw [← hv'.map_map_of_aemeasurable measurable_fst.aemeasurable, hfst]
  refine ⟨hl, hfst, hsnd, ?_, ?_⟩
  · filter_upwards [hvπ, hwπ, hvw₀] with p hp hq hr
    exact hp.trans (hr.trans hq.symm)
  · unfold Disintegrates
    rw [hbase]
    exact hjoint.trans (Measure.map_congr (hvπ.mono fun p hp => Prod.ext hp.symm rfl))

theorem commonLawCoupling : Specs.CommonLawCoupling := by
  intro A B V _ _ _ _ _ _ μ hμ ρ hρ v w hv hw hlaw
  let := nonempty_of_isProbabilityMeasure μ
  let := nonempty_of_isProbabilityMeasure ρ
  let κ := condDistrib id v μ
  let η := condDistrib id w ρ
  have hκ : Disintegrates μ v id κ := compProd_map_condDistrib hv aemeasurable_id
  have hη : Disintegrates ρ w id η := compProd_map_condDistrib hw aemeasurable_id
  exact ⟨κ, η, inferInstance, inferInstance, hκ, hη,
    relativeProduct_spec μ ρ v w κ η hv hw hlaw hκ hη⟩

theorem stationaryCoupling : Specs.Stationarity := by
  intro A B V _ _ _ _ _ _ μ hμ ρ hρ v w T U S S_inv hv hw hlaw hT hU hS hSinv hinv hvT hwU
  obtain ⟨κ, η, hκ, hη, hκlaw, hηlaw, hπ⟩ := commonLawCoupling μ ρ v w hv hw hlaw
  refine ⟨κ, η, hκ, hη, hκlaw, hηlaw, hπ, ⟨hT.measurable.prodMap hU.measurable, ?_⟩⟩
  have hk := equivariance μ v T S S_inv κ hv hT hS hSinv hinv hvT hκlaw
  have he := equivariance ρ w U S S_inv η hw hU (hlaw ▸ hS) hSinv (hlaw ▸ hinv) hwU hηlaw
  rw [← hlaw] at he
  change ((κ ×ₖ η) ∘ₘ μ.map v).map (Prod.map T U) = (κ ×ₖ η) ∘ₘ μ.map v
  rw [Measure.map_comp _ _ (hT.measurable.prodMap hU.measurable), ← Kernel.map_prod_map _ _
    hT.measurable hU.measurable]
  refine Measure.ext fun s hs => ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  conv_rhs => rw [← hS.map_eq, lintegral_map (Kernel.measurable_coe _ hs) hS.measurable]
  apply lintegral_congr_ae
  filter_upwards [hk, he] with b hb hc
  simp only [Kernel.prod_apply, Kernel.map_apply _ hT.measurable, Kernel.map_apply _ hU.measurable,
    hb, hc]

theorem observableFactorization : Specs.ObservableFactorization := by
  intro A V Y _ _ _ _ _ _ μ hμ v y κ hκ hv hy hκlaw hagree
  let ν := μ.map v
  let π := Specs.relativeProduct ν κ κ
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hv).2 inferInstance
  have hmarg := marginal_of_disintegrates μ v hv κ hκlaw
  have hfst : π.map Prod.fst = μ := by
    change ((κ ×ₖ κ) ∘ₘ ν).map Prod.fst = μ
    rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod, hmarg]
  have hsnd : π.map Prod.snd = μ := by
    change ((κ ×ₖ κ) ∘ₘ ν).map Prod.snd = μ
    rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, hmarg]
  let y₀ := hy.mk y
  have hy₀ : Measurable y₀ := hy.measurable_mk
  have hleft : ∀ᵐ p ∂π, y p.1 = y₀ p.1 := by
    exact ae_of_ae_map measurable_fst.aemeasurable
      ((congrArg (fun m => y =ᵐ[m] y₀) hfst).mpr hy.ae_eq_mk)
  have hright : ∀ᵐ p ∂π, y p.2 = y₀ p.2 := by
    exact ae_of_ae_map measurable_snd.aemeasurable
      ((congrArg (fun m => y =ᵐ[m] y₀) hsnd).mpr hy.ae_eq_mk)
  have hdiag : ∀ᵐ p ∂π, y₀ p.1 = y₀ p.2 := by
    filter_upwards [hleft, hright, hagree] with p hp hq hr
    exact hp.symm.trans (hr.trans hq)
  have hcond := Measure.ae_ae_of_ae_comp hdiag
  let : Nonempty Y := ⟨y (nonempty_of_isProbabilityMeasure μ).some⟩
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Y
  let m : V → ℝ := fun b => ∫ a, e (y₀ a) ∂κ b
  have hm : Measurable m :=
    (he.measurable.comp hy₀).stronglyMeasurable.integral_kernel.measurable
  let g := he.invFun ∘ m
  have hg : Measurable g := he.measurable_invFun.comp hm
  refine ⟨g, hg, hy.ae_eq_mk.trans ?_⟩
  have hconstant : ∀ᵐ b ∂ν, ∀ᵐ a ∂κ b, y₀ a = g b := by
    filter_upwards [hcond] with b hb
    rw [Kernel.prod_apply] at hb
    have hsections := (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hy₀.comp measurable_fst) (hy₀.comp measurable_snd))).1 hb
    obtain ⟨a₀, ha₀⟩ := hsections.exists
    change ∀ᵐ a ∂κ b, y₀ a₀ = y₀ a at ha₀
    have hm_eq : m b = e (y₀ a₀) := by
      change (∫ a, e (y₀ a) ∂κ b) = _
      rw [integral_congr_ae (ha₀.mono fun a ha => congrArg e ha.symm), integral_const]
      simp
    have hg_eq : g b = y₀ a₀ := by
      change he.invFun (m b) = _
      rw [hm_eq, he.leftInverse_invFun]
    exact ha₀.mono fun a ha => ha.symm.trans hg_eq.symm
  have hjoint : ∀ᵐ p ∂(ν ⊗ₘ κ), y₀ p.2 = g p.1 :=
    Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (hy₀.comp measurable_snd) (hg.comp measurable_fst)) hconstant
  unfold Disintegrates at hκlaw
  rw [hκlaw] at hjoint
  exact ae_of_ae_map (hv.prodMk aemeasurable_id) hjoint

end ComplexShiftLimits.StationaryCoupling
