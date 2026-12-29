import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTContactChains

open MeasureTheory Filter
namespace A056.OT

private theorem marginal_bounds {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {ρ : Measure Z} {μ : Measure X} {T : Z → X} {f : X → EReal} {l u : Z → ℝ}
    (hT : Measurable T) (hm : ρ.map T = μ) (hf : Measurable f)
    (hl : Integrable l ρ) (hu : Integrable u ρ)
    (hb : ∀ᵐ z ∂ρ, ∃ r : ℝ, f (T z) = r ∧ l z ≤ r ∧ r ≤ u z) :
    (∀ᵐ x ∂μ, f x = ((f x).toReal : EReal)) ∧ Integrable (fun x => (f x).toReal) μ := by
  rw [← hm]
  constructor
  · apply (ae_map_iff hT.aemeasurable
      (measurableSet_eq_fun hf hf.ereal_toReal.coe_real_ereal)).2
    filter_upwards [hb] with z hz
    obtain ⟨r, hr, _⟩ := hz
    simp [hr]
  · apply (integrable_map_measure hf.ereal_toReal.aestronglyMeasurable hT.aemeasurable).2
    refine integrable_of_le_of_le (hf.ereal_toReal.comp hT).aestronglyMeasurable ?_ ?_ hl hu
    · filter_upwards [hb] with z hz
      obtain ⟨r, hr, h, _⟩ := hz
      simpa only [Function.comp_apply, hr, EReal.toReal_coe] using h
    · filter_upwards [hb] with z hz
      obtain ⟨r, hr, _, h⟩ := hz
      simpa only [Function.comp_apply, hr, EReal.toReal_coe] using h

theorem general_contact : Spec.general_contact := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν π c a b Γ hc hL _ _ ha hb hab hp _ hm hΓ
  obtain ⟨L, hL⟩ := hL
  obtain ⟨p, hmem⟩ := hΓ.exists
  let q : Γ := ⟨p,hmem⟩
  let f := OTContactChains.potential c q
  let g := OTContactChains.transform c f
  obtain ⟨hf, hg, _, hfu, hgu, hfeas, heq⟩ := OTContactChains.contact hc hm q
  have mf : Measurable f := hf.measurable
  have mg : Measurable g := hg.measurable
  have contact : ∀ᵐ z ∂(π : Measure (X × Y)),
      ∃ r s : ℝ, f z.1 = r ∧ g z.2 = s ∧ r + s = c z :=
    hΓ.mono heq
  obtain ⟨hx,hy⟩ := mem_couplings_iff.mp hp
  let A (z : X × Y) := a z.1 + b p.2 - c p
  let B (z : X × Y) := a p.1 + b z.2
  have ia : Integrable (a ∘ Prod.fst) (π : Measure (X × Y)) := by
    rw [← hx] at ha
    exact ha.comp_measurable measurable_fst
  have ib : Integrable (b ∘ Prod.snd) (π : Measure (X × Y)) := by
    rw [← hy] at hb
    exact hb.comp_measurable measurable_snd
  have iA : Integrable A (π : Measure (X × Y)) :=
    (ia.add (integrable_const (b p.2))).sub (integrable_const (c p))
  have iB : Integrable B (π : Measure (X × Y)) :=
    (integrable_const (a p.1)).add ib
  have bounds : ∀ᵐ z ∂(π : Measure (X × Y)), ∃ r s : ℝ,
      f z.1 = r ∧ g z.2 = s ∧ r ≤ A z ∧ s ≤ B z ∧ L ≤ r + s := by
    filter_upwards [contact] with z hz
    obtain ⟨r,s,hr,hs,he⟩ := hz
    refine ⟨r,s,hr,hs,?_,?_,he.symm ▸ hL z⟩
    · have h : (r : EReal) ≤ ((c (z.1,p.2) - c p : ℝ) : EReal) := hr ▸ hfu z.1
      exact (EReal.coe_le_coe_iff.mp h).trans (sub_le_sub (hab z.1 p.2) le_rfl)
    · have h : (s : EReal) ≤ (c (p.1,z.2) : EReal) := hs ▸ hgu z.2
      exact (EReal.coe_le_coe_iff.mp h).trans (hab p.1 z.2)
  obtain ⟨finF, iF⟩ := marginal_bounds measurable_fst hx mf
    ((integrable_const L).sub iB) iA (by
      filter_upwards [bounds] with z hz
      obtain ⟨r,s,hr,_,hu,hv,hl⟩ := hz
      exact ⟨r,hr,sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl hv)),hu⟩)
  obtain ⟨finG, iG⟩ := marginal_bounds measurable_snd hy mg
    ((integrable_const L).sub iA) iB (by
      filter_upwards [bounds] with z hz
      obtain ⟨r,s,_,hs,hu,hv,hl⟩ := hz
      refine ⟨s,hs,?_,hv⟩
      change L - A z ≤ s
      linarith)
  refine ⟨⟨hp, le_antisymm ?_ (iInf_le_of_le π (iInf_le _ hp))⟩,
    f,g,mf,mg,finF,finG,iF,iG,hfeas,contact⟩
  refine le_iInf fun σ => le_iInf fun hσ => ?_
  obtain ⟨sx,sy⟩ := mem_couplings_iff.mp hσ
  rw [← sx] at finF
  rw [← sy] at finG
  obtain ⟨ip, ep⟩ := integral_marginal_sum hp iF iG
  obtain ⟨isum, es⟩ := integral_marginal_sum hσ iF iG
  unfold planCost
  calc
    _ = integral (π : Measure (X × Y))
        (fun z => (((f z.1).toReal + (g z.2).toReal : ℝ) : EReal)) := by
      apply integral_congr_ae
      filter_upwards [contact] with z hz
      obtain ⟨r,s,hr,hs,he⟩ := hz
      simp [hr,hs,he]
    _ = integral (σ : Measure (X × Y))
        (fun z => (((f z.1).toReal + (g z.2).toReal : ℝ) : EReal)) := by
      rw [integral_real ip, integral_real isum, ep, es]
    _ ≤ _ := by
      apply integral_mono_ae
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable finF,
        ae_of_ae_map measurable_snd.aemeasurable finG] with z hz hw
      exact EReal.coe_le_coe_iff.mpr (hfeas z.1 z.2 _ _ hz hw)

end A056.OT
