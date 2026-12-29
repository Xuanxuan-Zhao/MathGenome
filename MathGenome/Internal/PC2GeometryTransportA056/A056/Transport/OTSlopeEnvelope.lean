import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSlopeEnvelope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
namespace A056.OTTransportData
theorem slopeEnvelope :
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ D : Set (E n)} {φ : E n → EReal} {T : E n → E n},
    Input μ ν f g Λ →
    (∀ᵐ x ∂(μ : Measure (E n)), x ∈ D) →
    (∀ x ∈ D, T x ∈ OTPotential.subdifferential φ x ∧ T x ∈ Λ) →
    ∃ u : E n → ℝ,
      (∀ z, IsLUB (Set.range fun x : D =>
        OTPotential.realPart φ x + ⟪T x, z - x.val⟫) (u z)) ∧
      ConvexOn ℝ Set.univ u ∧ (∃ K, LipschitzWith K u) ∧
      (∀ x ∈ D, (u x : EReal) = φ x ∧
        T x ∈ OTPotential.subdifferential (fun z => (u z : EReal)) x) ∧
      (∀ᵐ x ∂(μ : Measure (E n)), HasGradientAt u (T x) x) ∧
      ∀ z, OTPotential.subdifferential (fun w => (u w : EReal)) z ⊆ closure Λ := by
  intro n μ ν f g Λ D φ T h hD hT
  obtain ⟨_, _, hμ, _, _, hb, _, hc, _⟩ := h
  obtain ⟨x₀, hx₀⟩ := hD.exists
  letI : Nonempty D := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨K, hK⟩ := hb.exists_norm_le
  let A (z : E n) (x : D) := OTPotential.realPart φ x + ⟪T x, z - x.val⟫
  have fin (x : E n) (hx : x ∈ D) : (OTPotential.realPart φ x : EReal) = φ x :=
    EReal.coe_toReal (hT x hx).1.1.2 (hT x hx).1.1.1
  have support (z : E n) (hz : z ∈ D) (x : D) : A z x ≤ OTPotential.realPart φ z := by
    have hs := (hT x x.property).1.2 z
    rw [← fin x x.property, ← fin z hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
    exact hs
  have increment (z w : E n) (x : D) : A z x = A w x + ⟪T x, z - w⟫ := by
    simp only [A, inner_sub_right]
    ring
  have estimate (z w : E n) (x : D) : A z x ≤ A w x + K * dist z w := by
    rw [increment z w, dist_eq_norm]
    exact add_le_add_right ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hK _ (hT x x.property).2) (norm_nonneg _))) _
  let u (z : E n) := sSup (Set.range (A z))
  have lub (z : E n) : IsLUB (Set.range (A z)) (u z) := by
    refine isLUB_csSup (Set.range_nonempty _) ?_
    refine ⟨OTPotential.realPart φ x₀ + K * dist z x₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (estimate z x₀ x).trans (add_le_add_left (support x₀ hx₀ x) _)
  have below (z : E n) (x : D) : A z x ≤ u z := (lub z).1 (Set.mem_range_self x)
  have upper (z : E n) (r : ℝ) (hr : ∀ x, A z x ≤ r) : u z ≤ r := by
    apply (lub z).2
    rintro _ ⟨x, rfl⟩
    exact hr x
  have lip : LipschitzWith (Real.toNNReal K) u := by
    apply LipschitzWith.of_le_add_mul' K
    exact fun z w => upper z _ fun x =>
      (estimate z w x).trans (add_le_add_left (below w x) _)
  have eqn (z : E n) (hz : z ∈ D) : u z = OTPotential.realPart φ z := by
    refine le_antisymm (upper z _ (support z hz)) ?_
    simpa [A] using below z ⟨z, hz⟩
  refine ⟨u, lub, ⟨convex_univ, ?_⟩, ⟨_, lip⟩, ?_, ?_, ?_⟩
  · intro z _ w _ a b ha hb' hab
    apply upper
    intro x
    calc
      A (a • z + b • w) x = a * A z x + b * A w x := by
        simp only [A, inner_sub_right, inner_add_right, real_inner_smul_right]
        rw [eq_sub_of_add_eq hab]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (below z x) ha)
        (mul_le_mul_of_nonneg_left (below w x) hb')
  · intro z hz
    refine ⟨(congrArg (fun r : ℝ => (r : EReal)) (eqn z hz)).trans (fin z hz),
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun w => ?_⟩
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, eqn z hz]
    exact below w ⟨z, hz⟩
  · have ac : (μ : Measure (E n)) ≪ euclideanVolume n := by
      rw [hμ]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [hD, ac.ae_le (lip.ae_differentiableAt (μ := euclideanVolume n))]
      with z hz hd
    have hm : IsLocalMin (u - ⇑(toDual ℝ (E n) (T z))) z := by
      filter_upwards with w
      have hs := below w ⟨z, hz⟩
      simp only [A, inner_sub_right] at hs
      simp only [Pi.sub_apply, toDual_apply_apply, eqn z hz]
      linarith
    have he := hm.hasFDerivAt_eq_zero
      (hd.hasFDerivAt.sub (toDual ℝ (E n) (T z)).hasFDerivAt)
    change HasFDerivAt u (toDual ℝ (E n) (T z)) z
    rw [← sub_eq_zero.mp he]
    exact hd.hasFDerivAt
  · intro z p hp
    by_contra hout
    obtain ⟨L, c, hL, hpL⟩ :=
      geometric_hahn_banach_closed_point hc.closure isClosed_closure hout
    let v := (toDual ℝ (E n)).symm L
    have reprL (q : E n) : ⟪q, z + v - z⟫ = L q := by
      rw [add_sub_cancel_left, real_inner_comm]
      exact toDual_symm_apply
    have bound : u (z + v) ≤ u z + c := by
      apply upper
      intro x
      rw [increment (z + v) z, reprL]
      exact add_le_add (below z x) (hL _ (subset_closure (hT x x.property).2)).le
    have hs := hp.2 (z + v)
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, reprL] at hs
    exact hpL.not_ge (le_of_add_le_add_left (hs.trans bound))

end A056.OTTransportData
