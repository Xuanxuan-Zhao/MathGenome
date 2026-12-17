import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CountableFactors
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.ConditionalLaws

open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open private countablyGenerated_coordinates from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration

theorem conditionalLaw : Specs.ConditionalLaw := by
  intro Ω V Y _ _ _ _ _ μ hμ v y hv hy
  obtain ⟨v₀, hv₀, hvEq⟩ := hv.aemeasurable
  obtain ⟨y₀, hy₀, hyEq⟩ := hy.aemeasurable
  have hEq : ∀ᵐ x ∂μ, v x = v₀ x ∧ y x = y₀ x := hvEq.and hyEq
  let : Nonempty Y := ⟨y₀ (nonempty_of_isProbabilityMeasure μ).some⟩
  let κ := condDistrib y₀ v₀ μ
  have hκ : Disintegrates μ v₀ y₀ κ :=
    compProd_map_condDistrib hv₀.aemeasurable hy₀.aemeasurable
  refine ⟨v₀, y₀, hv₀, hy₀, hEq, κ, inferInstance, ?_, hκ⟩
  have hpair : (fun x => (v x, y x)) =ᵐ[μ] fun x => (v₀ x, y₀ x) :=
    hEq.mono fun _ hx => Prod.ext hx.1 hx.2
  unfold Disintegrates at hκ ⊢
  rwa [Measure.map_congr hvEq, Measure.map_congr hpair]

theorem boundedTestIdentity : Specs.BoundedTestIdentity := by
  intro Ω V Y _ _ _ μ hμ v y κ hκ hv hy
  have htest (f : V × Y → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
      ((∫ x, f (v x, y x) ∂μ) = ∫ b, (∫ a, f (b, a) ∂κ b) ∂μ.map v) ↔
        (∫ p, f p ∂μ.map (fun x => (v x, y x))) = ∫ p, f p ∂((μ.map v) ⊗ₘ κ) := by
    have hi : Integrable f ((μ.map v) ⊗ₘ κ) :=
      (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)
    rw [integral_map (hv.prodMk hy) hf.aestronglyMeasurable, Measure.integral_compProd hi]
  constructor
  · rintro h f hf ⟨C, hC⟩
    exact (htest f hf C hC).2 (by rw [h])
  · intro h
    apply Measure.ext
    intro s hs
    classical
    have hbound (p : V × Y) : ‖s.indicator (fun _ => (1 : ℝ)) p‖ ≤ 1 := by
      by_cases hp : p ∈ s <;> simp [hp]
    have hh := (htest _ (measurable_const.indicator hs) 1 hbound).1
      (h _ (measurable_const.indicator hs) ⟨1, hbound⟩)
    simp only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, measureReal_def] at hh
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh.symm

theorem uniqueness : Specs.Uniqueness := by
  intro Ω V Y _ _ _ _ μ hμ v y κ η hκ hη hv hy hκlaw hηlaw
  let : Nonempty Y := ⟨y (nonempty_of_isProbabilityMeasure μ).some⟩
  exact ((condDistrib_ae_eq_iff_measure_eq_compProd hv hy κ).2 hκlaw.symm).symm.trans
    ((condDistrib_ae_eq_iff_measure_eq_compProd hv hy η).2 hηlaw.symm)

theorem conditionalExpectation : Specs.ConditionalExpectation := by
  intro Ω V Y E _ _ _ _ _ _ _ _ _ _ μ hμ v y κ hκ hv hy hκlaw f hf
  rintro ⟨C, hC⟩
  let : Nonempty Y := ⟨y (nonempty_of_isProbabilityMeasure μ).some⟩
  have hEq := condDistrib_ae_eq_of_measure_eq_compProd hv.aemeasurable hy hκlaw.symm
  have hi : Integrable (fun x => f (v x, y x)) μ :=
    (integrable_const C).mono'
      ((hf.comp_aemeasurable (hv.aemeasurable.prodMk hy)).aestronglyMeasurable)
      (Eventually.of_forall fun x => hC (v x, y x))
  have h := condExp_prod_ae_eq_integral_condDistrib hv hy hf.stronglyMeasurable hi
  filter_upwards [h, ae_of_ae_map hv.aemeasurable hEq] with x hx hk
  simpa only [hk] using hx.symm

theorem fibreConcentration : Specs.FibreConcentration := by
  intro Ω V _ _ _ _ μ hμ v κ hκ hv hκlaw
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let : Nonempty V := Nonempty.map v inferInstance
  have hid : AEMeasurable (id : Ω → Ω) μ := measurable_id.aemeasurable
  have hEq := condDistrib_ae_eq_of_measure_eq_compProd hv.aemeasurable hid hκlaw.symm
  have hmap := condDistrib_comp hv.aemeasurable hid hv
  have hself := condDistrib_self (μ := μ) hv.aemeasurable
  filter_upwards [hEq, hmap, hself] with b hb hm hs
  have hm' : (condDistrib id v μ).map v b = Kernel.id b := hm.symm.trans hs
  have hκmap : κ.map v b = Kernel.id b := by
    rw [Kernel.map_apply _ hv, ← hb, ← Kernel.map_apply _ hv, hm']
  rw [← Kernel.map_apply' κ hv b (measurableSet_singleton b), hκmap, Kernel.id_apply]
  simp

theorem borelSubspaceLaw : Specs.BorelSubspaceLaw := by
  intro Ω V Y _ _ _ _ μ hμ v y A hv hy hA hmem
  obtain ⟨y₀, hy₀, heq, κ, hκ, h₁, h₂, h₃⟩ :=
    OrdinaryV89.ApDisintegration.borelSubspaceLaw μ v y A hv hy hA hmem
  exact ⟨y₀, hy₀, heq, κ, hκ, h₁, h₂, h₃⟩

theorem moduloNullLaw : Specs.ModuloNullLaw := by
  intro Ω Y mΩ hΩ mY hY μ hμ m hm y hy
  let : MeasurableSpace Ω := mΩ
  obtain ⟨n, hnm, hn, hevents⟩ := CountableFactors.countablyGeneratedModuloNull μ m hm
  let : MeasurableSpace Ω := mΩ
  let b := @mapNatBool Ω n hn
  have hbfield : MeasurableSpace.comap b inferInstance = n :=
    @countablyGenerated_coordinates Ω n hn
  have hb : Measurable[m] b := Measurable.of_comap_le (hbfield.trans_le hnm)
  have hbNull : @NullMeasurable Ω (ℕ → Bool) mΩ _ b μ := hb.le hm
  obtain ⟨b₀, hb₀, hbEq⟩ := hbNull.aemeasurable
  have hrep (s : Set Ω) (hs : MeasurableSet[m] s) :
      ∃ t : Set (ℕ → Bool), MeasurableSet t ∧ s =ᵐ[μ] b₀ ⁻¹' t := by
    obtain ⟨s', hs', heq⟩ := hevents s hs
    rw [← hbfield] at hs'
    obtain ⟨t, ht, rfl⟩ := hs'
    refine ⟨t, ht, heq.trans ?_⟩
    exact hbEq.mono fun x hx => by simp [Set.mem_preimage, hx]
  let : Nonempty Y := ⟨y (nonempty_of_isProbabilityMeasure μ).some⟩
  let κ := condDistrib y b₀ μ
  have hκ : @Disintegrates Ω (ℕ → Bool) Y mΩ _ mY μ b₀ y κ :=
    compProd_map_condDistrib hb₀.aemeasurable hy.aemeasurable
  refine ⟨b, b₀, hb, hb₀, hbEq, hrep, κ, inferInstance, hκ, ?_⟩
  intro s hs f hf hbound
  obtain ⟨t, ht, htEq⟩ := hrep s hs
  have hfs : Measurable (fun p : (ℕ → Bool) × Y => f p.2) := hf.comp measurable_snd
  have hfb : ∃ C : ℝ, ∀ p : (ℕ → Bool) × Y, ‖f p.2‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, fun p => hC p.2⟩
  have hce := conditionalExpectation μ b₀ y κ hb₀ hy.aemeasurable hκ _ hfs hfb
  have hi : Integrable (fun x => f (y x)) μ := by
    obtain ⟨C, hC⟩ := hbound
    exact (integrable_const C).mono' (hf.comp_aemeasurable hy.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (y x))
  have ht' : MeasurableSet[MeasurableSpace.comap b₀ inferInstance] (b₀ ⁻¹' t) :=
    ⟨t, ht, rfl⟩
  rw [Measure.restrict_congr_set htEq]
  calc
    _ = ∫ x in b₀ ⁻¹' t, μ[fun z => f (y z) | MeasurableSpace.comap b₀ inferInstance] x ∂μ :=
      (setIntegral_condExp hb₀.comap_le hi ht').symm
    _ = ∫ x in b₀ ⁻¹' t, (∫ a, f a ∂κ (b₀ x)) ∂μ :=
      (integral_congr_ae (ae_restrict_le hce)).symm
    _ = _ := by
      refine integral_congr_ae (ae_restrict_le (hbEq.mono ?_))
      intro x hx
      exact congrArg (fun b' => ∫ a, f a ∂κ b') hx.symm

end ComplexShiftLimits.ConditionalLaws
