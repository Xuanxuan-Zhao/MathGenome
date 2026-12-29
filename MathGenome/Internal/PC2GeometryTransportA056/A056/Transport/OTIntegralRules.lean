import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegralRules

open MeasureTheory Filter
open scoped ENNReal
namespace A056.OT

theorem integral_mono_ae : Spec.integral_mono_ae := by
  intro X _ μ f g h
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun _ hx => EReal.toENNReal_le_toENNReal hx))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (h.mono fun _ hx =>
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx)))

theorem integral_congr_ae : Spec.integral_congr_ae := by
  intro X _ μ f g h
  exact le_antisymm (integral_mono_ae h.le) (integral_mono_ae h.symm.le)

theorem integral_nonneg_part : Spec.integral_nonneg_part := by
  intro X _ μ f h
  have hz : (∫⁻ x, (-f x).toENNReal ∂μ) = 0 := by
    rw [← lintegral_zero (μ := μ)]
    apply lintegral_congr_ae
    filter_upwards [h] with x hx
    exact EReal.toENNReal_of_nonpos (by simpa using EReal.neg_le_neg_iff.mpr hx)
  rw [integral, hz, EReal.coe_ennreal_zero, sub_zero]

theorem integral_map : Spec.integral_map := by
  intro X Y _ _ μ T f hT hf
  unfold integral
  rw [lintegral_map' hf.ereal_toENNReal hT, lintegral_map' (f := fun y => (-f y).toENNReal) hf.neg.ereal_toENNReal hT]
  rfl

theorem integral_real : Spec.integral_real := by
  intro X _ μ f hf
  rw [integral, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub, EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal (x := ∫⁻ x, ENNReal.ofReal (-f x) ∂μ) hf.neg.lintegral_lt_top.ne]
  rfl

private lemma parts_add {a : EReal} (ha : a ≠ ⊥) :
    a + ((-a).toENNReal : EReal) = (a.toENNReal : EReal) := by
  rcases le_total 0 a with h | h
  · rw [EReal.coe_toENNReal h, EReal.toENNReal_of_nonpos
      (show -a ≤ 0 by simpa using EReal.neg_le_neg_iff.mpr h), EReal.coe_ennreal_zero, add_zero]
  · rw [EReal.coe_toENNReal (EReal.neg_nonneg.mpr h), EReal.toENNReal_of_nonpos h,
      EReal.coe_ennreal_zero]
    exact EReal.sub_self (ne_of_lt (h.trans_lt (by simp))) ha

private lemma balance {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (a + b).toENNReal + ((-a).toENNReal + (-b).toENNReal) =
      (a.toENNReal + b.toENNReal) + (-(a+b)).toENNReal := by
  apply EReal.coe_ennreal_injective
  simp only [EReal.coe_ennreal_add]
  rw [← parts_add (EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩), ← parts_add ha, ← parts_add hb]
  ac_rfl

private lemma cancel_masses {p q r u v w : ℝ≥0∞} (hu : u < ∞) (hv : v < ∞) (hw : w < ∞)
    (h : r + (u + v) = (p + q) + w) :
    (r : EReal) - w = ((p : EReal) - u) + ((q : EReal) - v) := by
  have e := congrArg (fun t : ℝ≥0∞ => (t : EReal)) h
  simp only [EReal.coe_ennreal_add] at e
  rw [← EReal.coe_ennreal_toReal hu.ne, ← EReal.coe_ennreal_toReal hv.ne,
    ← EReal.coe_ennreal_toReal hw.ne] at e ⊢
  calc
    _ = (r + (↑u.toReal + ↑v.toReal) - ↑w.toReal : EReal) - ↑u.toReal - ↑v.toReal := by
      simp only [sub_eq_add_neg]
      -- group each finite mass with its inverse
      have cancel (z : ℝ) : (z : EReal) + -↑z = 0 := EReal.sub_self (x := ↑z) (by simp) (by simp)
      rw [show (r : EReal) + (↑u.toReal + ↑v.toReal) + -↑w.toReal + -↑u.toReal + -↑v.toReal =
          (r : EReal) + -↑w.toReal + (↑u.toReal + -↑u.toReal) + (↑v.toReal + -↑v.toReal) by ac_rfl,
          cancel, cancel, add_zero, add_zero]
    _ = _ := by rw [e, EReal.add_sub_cancel_right]; simp only [sub_eq_add_neg]; ac_rfl

theorem integral_add : Spec.integral_add := by
  intro X _ μ f g hf hg
  have mf := hf.1
  have mg := hg.1
  have ms : Measurable (fun x => f x + g x) := mf.add mg
  have nf : Measurable (fun x => (-f x).toENNReal) := mf.neg.ereal_toENNReal
  have fin : (∫⁻ x, (-(f x + g x)).toENNReal ∂μ) < ∞ := by
    calc
      _ ≤ ∫⁻ x, (-f x).toENNReal + (-g x).toENNReal ∂μ := by
        apply lintegral_mono
        intro x
        dsimp
        rw [EReal.neg_add (.inl (hf.2.1 x)) (.inr (hg.2.1 x))]
        exact EReal.toENNReal_add_le
      _ < ∞ := by
        rw [lintegral_add_left nf]
        exact ENNReal.add_lt_top.mpr ⟨hf.2.2, hg.2.2⟩
  refine ⟨⟨ms, fun x => EReal.add_ne_bot_iff.mpr ⟨hf.2.1 x, hg.2.1 x⟩, fin⟩, ?_⟩
  unfold integral
  apply cancel_masses hf.2.2 hg.2.2 fin
  rw [← lintegral_add_left nf, ← lintegral_add_left ms.ereal_toENNReal,
    ← lintegral_add_left mf.ereal_toENNReal,
    ← lintegral_add_left (f := fun x => (f x).toENNReal + (g x).toENNReal) (mf.ereal_toENNReal.add mg.ereal_toENNReal)]
  exact lintegral_congr fun x => balance (hf.2.1 x) (hg.2.1 x)

theorem integral_shift : Spec.integral_shift := by
  intro X _ μ _ f b mf hb
  have hc : Admissible μ (fun _ => (b : EReal)) :=
    ⟨measurable_const, fun _ => EReal.coe_ne_bot b,
      (integrable_const (μ := μ) (-b)).lintegral_lt_top⟩
  let g := fun x => f x - (b : EReal)
  have hpos : ∀ x, 0 ≤ g x := fun x =>
    (EReal.sub_nonneg (.inr (EReal.coe_ne_top b)) (.inr (EReal.coe_ne_bot b))).mpr (hb x)
  have hg : Admissible μ g := by
    refine ⟨mf.add (measurable_const (a := -(b : EReal))), fun x =>
      ne_of_gt (lt_of_lt_of_le (by simp) (hpos x)), ?_⟩
    have hz : ∀ x, (-g x).toENNReal = 0 := fun x =>
      EReal.toENNReal_of_nonpos (by simpa using EReal.neg_le_neg_iff.mpr (hpos x))
    simp [hz]
  have eq : (fun x => g x + (b : EReal)) = f := funext fun _ => EReal.sub_add_cancel
  obtain ⟨ha, he⟩ := integral_add hg hc
  rw [eq] at ha he
  refine ⟨ha, ?_⟩
  rw [he, integral_nonneg_part (Eventually.of_forall hpos),
    integral_real (integrable_const (μ := μ) b), integral_const, smul_eq_mul]
end A056.OT
