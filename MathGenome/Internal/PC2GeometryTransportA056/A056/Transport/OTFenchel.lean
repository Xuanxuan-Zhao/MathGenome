import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFenchel
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
namespace A056.OTPotential

theorem potential_measurable {V : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {φ : V → EReal} (h : LowerSemicontinuous φ) : Measurable φ := h.measurable

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {φ : V → EReal} {x y : V}

theorem conjugate_lsc (φ : V → EReal) : LowerSemicontinuous (conjugate φ) := by
  apply lowerSemicontinuous_iSup (f := fun z y => (⟪y, z⟫ : EReal) - φ z)
  intro z
  cases φ z with
  | bot => simp only [EReal.coe_sub_bot]; exact continuous_const.lowerSemicontinuous
  | top => simp only [EReal.sub_top]; exact continuous_const.lowerSemicontinuous
  | coe r =>
    simp only [← EReal.coe_sub]
    exact (continuous_coe_real_ereal.comp
      ((continuous_id.inner continuous_const).sub continuous_const)).lowerSemicontinuous

private lemma eval_le (φ : V → EReal) (x y : V) :
    (⟪y, x⟫ : EReal) - φ x ≤ conjugate φ y :=
  le_iSup (fun z => (⟪y, z⟫ : EReal) - φ z) x

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
private lemma finite_value (hx : x ∈ finiteDomain φ) :
    (realPart φ x : EReal) = φ x := EReal.coe_toReal hx.2 hx.1

theorem affine_bounds {a b : V} (h : b ∈ subdifferential φ a) :
    (∀ x, ((realPart φ a + ⟪b, x - a⟫ : ℝ) : EReal) ≤ φ x) ∧
    (∀ y, ((⟪y, a⟫ - realPart φ a : ℝ) : EReal) ≤ conjugate φ y) := by
  constructor
  · intro x
    rw [EReal.coe_add, finite_value h.1]
    exact h.2 x
  · intro y
    rw [EReal.coe_sub, finite_value h.1]
    exact eval_le φ a y

lemma conjugate_ne_bot (h : ProperConvex φ) (y : V) : conjugate φ y ≠ ⊥ := by
  obtain ⟨a, ha⟩ := h.2.1
  have e := eval_le φ a y
  rw [← finite_value ha, ← EReal.coe_sub] at e
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) e

theorem fenchel (h : ProperConvex φ) (x y : V) :
    (⟪x, y⟫ : EReal) ≤ φ x + conjugate φ y := by
  rw [real_inner_comm, add_comm]
  exact (EReal.sub_le_iff_le_add (.inl (h.1 x)) (.inr (conjugate_ne_bot h y))).mp
    (eval_le φ x y)

private lemma conjugate_le_iff (h : ProperConvex φ) (y : V) (r : ℝ) :
    conjugate φ y ≤ (r : EReal) ↔
    ∀ z, z ∈ finiteDomain φ → ⟪y, z⟫ - realPart φ z ≤ r := by
  unfold conjugate
  rw [iSup_le_iff]
  constructor
  · intro H z hz
    have e := H z
    rwa [← finite_value hz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at e
  · intro H z
    by_cases ht : φ z = ⊤
    · rw [ht, EReal.sub_top]; exact bot_le
    have hz : z ∈ finiteDomain φ := ⟨h.1 z, ht⟩
    rw [← finite_value hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact H z hz

lemma conjugate_convex (h : ProperConvex φ) : Convex ℝ (epigraph (conjugate φ)) := by
  rintro ⟨x,r⟩ hx ⟨y,s⟩ hy a b ha hb hab
  change conjugate φ (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
  apply (conjugate_le_iff h _ _).mpr
  intro z hz
  have X := (conjugate_le_iff h x r).mp hx z hz
  have Y := (conjugate_le_iff h y s).mp hy z hz
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left X ha, mul_le_mul_of_nonneg_left Y hb,
    congrArg (fun t => t * realPart φ z) hab]

private lemma support_iff (h : ProperConvex φ) (hx : x ∈ finiteDomain φ) :
    y ∈ subdifferential φ x ↔
    conjugate φ y ≤ ((⟪y, x⟫ - realPart φ x : ℝ) : EReal) := by
  rw [conjugate_le_iff h]
  constructor
  · intro H z hz
    have e := (affine_bounds H).1 z
    rw [← finite_value hz, EReal.coe_le_coe_iff, inner_sub_right] at e
    linarith
  · intro H
    refine ⟨hx, fun z => ?_⟩
    by_cases ht : φ z = ⊤
    · rw [ht]; exact le_top
    have hz : z ∈ finiteDomain φ := ⟨h.1 z, ht⟩
    rw [← finite_value hx, ← finite_value hz, ← EReal.coe_add,
      EReal.coe_le_coe_iff, inner_sub_right]
    linarith [H z hz]

lemma conjugate_at_support (h : ProperConvex φ) (H : y ∈ subdifferential φ x) :
    conjugate φ y = ((⟪y, x⟫ - realPart φ x : ℝ) : EReal) :=
  le_antisymm ((support_iff h H.1).mp H) ((affine_bounds H).2 y)

theorem conjugate_proper {a b : V} (h : ProperConvex φ) (H : b ∈ subdifferential φ a) :
    ProperConvex (conjugate φ) := by
  refine ⟨conjugate_ne_bot h, ⟨b, conjugate_ne_bot h b, ?_⟩, conjugate_convex h⟩
  rw [conjugate_at_support h H]
  exact EReal.coe_ne_top _

theorem fenchel_eq_iff (h : ProperConvex φ) (x y : V) :
    φ x + conjugate φ y = (⟪x, y⟫ : EReal) ↔ y ∈ subdifferential φ x := by
  constructor
  · intro e
    have hx : x ∈ finiteDomain φ := by
      refine ⟨h.1 x, fun ht => ?_⟩
      rw [ht, EReal.top_add_of_ne_bot (conjugate_ne_bot h y)] at e
      exact EReal.coe_ne_top _ e.symm
    have hy : conjugate φ y ≠ ⊤ := by
      intro ht
      rw [ht, EReal.add_top_of_ne_bot (h.1 x)] at e
      exact EReal.coe_ne_top _ e.symm
    have fy : y ∈ finiteDomain (conjugate φ) := ⟨conjugate_ne_bot h y, hy⟩
    rw [← finite_value hx, ← finite_value fy, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, real_inner_comm] at e
    rw [support_iff h hx, ← finite_value fy, EReal.coe_le_coe_iff]
    linarith
  · intro H
    rw [conjugate_at_support h H, ← finite_value H.1, ← EReal.coe_add,
      add_sub_cancel, real_inner_comm]

theorem dual_contact (h : ProperConvex φ)
    (e : φ x + conjugate φ y = (⟪x, y⟫ : EReal)) :
    x ∈ subdifferential (conjugate φ) y := by
  have H := (fenchel_eq_iff h x y).mp e
  refine ⟨⟨conjugate_ne_bot h y, ?_⟩, fun z => ?_⟩
  · rw [conjugate_at_support h H]
    exact EReal.coe_ne_top _
  · rw [conjugate_at_support h H, ← EReal.coe_add, inner_sub_right,
      real_inner_comm z x, real_inner_comm y x]
    convert (affine_bounds H).2 z using 2
    ring

theorem contact_measurable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {φ : V → EReal}
    (h : ProperConvex φ) (hl : LowerSemicontinuous φ) :
    MeasurableSet {p : V × V | p.2 ∈ subdifferential φ p.1} := by
  simp_rw [← fenchel_eq_iff h]
  exact measurableSet_eq_fun ((hl.measurable.comp measurable_fst).add
    ((conjugate_lsc φ).measurable.comp measurable_snd))
    (continuous_coe_real_ereal.comp (continuous_fst.inner continuous_snd)).measurable

end A056.OTPotential
