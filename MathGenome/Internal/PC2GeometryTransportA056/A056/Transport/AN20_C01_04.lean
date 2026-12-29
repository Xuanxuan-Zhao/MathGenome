import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_01

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056.OT

theorem integrable_representative : Spec.integrable_representative := by
  intro X _ μ a ha
  have h := ha.aemeasurable
  exact ⟨h.mk a, h.measurable_mk, ha.congr h.ae_eq_mk, h.ae_eq_mk,
    MeasureTheory.integral_congr_ae h.ae_eq_mk⟩

theorem marginal_shift : Spec.marginal_shift := by
  intro X Y _ _ μ ν π c a b hp hc ma mb ha hb
  have h : Admissible (π : Measure (X × Y)) c := by
    rcases hc with ⟨mc, r, hr⟩ | h
    · exact (integral_shift mc hr).1
    · exact h
  obtain ⟨hi, he⟩ := integral_marginal_sum hp ha hb
  have hm := (ma.comp measurable_fst).add (mb.comp measurable_snd)
  have hg : Admissible (π : Measure (X × Y)) (fun z => ↑(a z.1 + b z.2 : ℝ)) :=
    ⟨hm.coe_real_ereal, fun _ => EReal.coe_ne_bot _, hi.neg.lintegral_lt_top⟩
  obtain ⟨hs, eq⟩ := integral_add h hg
  refine ⟨hs, ?_⟩
  unfold planCost
  rw [eq, integral_real hi, he]

theorem marginal_shift_congr : Spec.marginal_shift_congr := by
  intro X Y _ _ μ ν π c a a' b b' hp ha hb
  obtain ⟨h₁, h₂⟩ := mem_couplings_iff.mp hp
  rw [← h₁] at ha
  rw [← h₂] at hb
  have h := (ae_of_ae_map measurable_fst.aemeasurable ha).and
    (ae_of_ae_map measurable_snd.aemeasurable hb)
  refine ⟨h, integral_congr_ae ?_⟩
  filter_upwards [h] with z hz
  dsimp
  rw [hz.1, hz.2]

theorem quadratic_identity : Spec.quadratic_identity := by
  intro d μ ν π hμ hν hp
  obtain ⟨hs, he⟩ := integral_marginal_sum hp hμ hν
  have hi : Integrable (fun z => ⟪z.1, z.2⟫) (π : Measure (E d × E d)) := by
    refine (hs.div_const 2).mono' (continuous_fst.inner continuous_snd).aestronglyMeasurable ?_
    filter_upwards with z
    dsimp
    exact (abs_real_inner_le_norm z.1 z.2).trans (by nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)])
  have e : (fun z : E d × E d => ‖z.1 - z.2‖ ^ 2 / 2) =
      fun z => (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2 - ⟪z.1, z.2⟫ := by
    funext z
    rw [norm_sub_sq_real]
    ring
  have hq : Integrable (fun z => ‖z.1 - z.2‖ ^ 2 / 2) (π : Measure (E d × E d)) := by
    rw [e]
    exact (hs.div_const 2).sub hi
  refine ⟨hi, hq, ?_⟩
  unfold planCost
  rw [integral_real hq, e, MeasureTheory.integral_sub (hs.div_const 2) hi, integral_div, he]

theorem quadratic_optimal_iff : Spec.quadratic_optimal_iff := by
  intro d μ ν π hμ hν
  let c := fun z : E d × E d => (↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
  have cmp (hp : π ∈ couplings μ ν) (ρ) (hr : ρ ∈ couplings μ ν) :
      planCost c π ≤ planCost c ρ ↔
        (∫ z, ⟪z.1, z.2⟫ ∂(ρ : Measure (E d × E d))) ≤
        ∫ z, ⟪z.1, z.2⟫ ∂(π : Measure (E d × E d)) := by
    unfold c
    rw [(quadratic_identity hμ hν hp).2.2, (quadratic_identity hμ hν hr).2.2,
      EReal.coe_le_coe_iff, sub_le_sub_iff_left]
  have lower (ρ) (hr : ρ ∈ couplings μ ν) : kantorovich c μ ν ≤ planCost c ρ :=
    iInf₂_le ρ hr
  constructor
  · rintro ⟨hp, eq⟩
    exact ⟨hp, fun ρ hr => (cmp hp ρ hr).mp (eq.le.trans (lower ρ hr))⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, le_antisymm (le_iInf₂ fun ρ hr => (cmp hp ρ hr).mpr (h ρ hr)) (lower π hp)⟩

end A056.OT
