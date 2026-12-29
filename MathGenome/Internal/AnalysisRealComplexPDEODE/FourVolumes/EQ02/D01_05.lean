import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Factor

open Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace FourVolumes.EQ02.Radial
universe u

private theorem radialBound {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ℝ → E} {w r : E} {l t d : ℝ}
    (hz : HasDerivAt z (w - r) t)
    (hd : HasDerivAt (fun u => ‖z u‖) d t)
    (hw : ⟪z t, w⟫ ≤ l * ‖z t‖ ^ 2) :
    d ≤ l * ‖z t‖ + ‖r‖ := by
  by_cases h : z t = 0
  · have hzero := ACRules.zeroAtMin (x := fun u => ‖z u‖)
      (Eventually.of_forall fun u => norm_nonneg _) (by simp [h]) hd
    simpa [hzero, h] using (norm_nonneg r)
  have hn := hasDerivWithinAt_univ.mp
    (ACRules.normRule (s := univ) hz.hasDerivWithinAt h)
  rw [hd.unique hn, div_le_iff₀ (norm_pos_iff.mpr h), inner_sub_right]
  linarith only [hw, (abs_le.mp (abs_real_inner_le_norm (z t) r)).1]

theorem forced :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {I : Set ℝ} {f : ℝ → E → E} {x y r : ℝ → E} {l : ℝ → ℝ},
    ACSolution U f I x → ACSolution U (fun u z => f u z + r u) I y →
    LocallyIntegrableOn l I → LocallyIntegrableOn r I →
    (∀ᵐ u ∂volume.restrict I, ∀ a b : E, (u, a) ∈ U → (u, b) ∈ U →
      ⟪a - b, f u a - f u b⟫ ≤ l u * ‖a - b‖ ^ 2) →
    ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      ‖x t - y t‖ ≤ Real.exp (∫ v in s..t, l v) * ‖x s - y s‖ +
        ∫ u in s..t, Real.exp (∫ v in u..t, l v) * ‖r u‖ := by
  intro E _ _ _ U I f x y r l hx hy hl hr hf s hs t ht hst
  have sub := hx.1.1.out hs ht
  have seg := hx.1.1.uIcc_subset hs ht
  have hd := ACRules.normAC ((hx.2.2.1 s t seg).sub (hy.2.2.1 s t seg))
  have hi := hl.integrableOn_compact_subset sub isCompact_Icc
  have ri := hr.integrableOn_compact_subset sub isCompact_Icc
  refine Factor.forward (c := fun u => ‖r u‖) hd hi (Integrable.norm ri) ?_ t ⟨hst, le_rfl⟩
  obtain ⟨v, hv, _⟩ := ACVector.ac_recovery hd
  rw [uIcc_of_le hst] at hv
  have ha := ae_restrict_of_ae_restrict_of_subset sub
    (hf.and (hx.2.2.2.and hy.2.2.2))
  filter_upwards [hv, ha, ae_restrict_mem measurableSet_Icc] with u du hu mem
  rw [du.deriv]
  have dz := hu.2.1.sub hu.2.2
  rw [← sub_sub] at dz
  exact radialBound dz du (hu.1 _ _ (hx.2.1 u (sub mem)) (hy.2.1 u (sub mem)))

theorem contraction :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {I : Set ℝ} {f : ℝ → E → E} {x y : ℝ → E} {l : ℝ → ℝ} {α : ℝ},
    ACSolution U f I x → ACSolution U f I y →
    LocallyIntegrableOn l I →
    (∀ᵐ u ∂volume.restrict I, ∀ a b : E, (u, a) ∈ U → (u, b) ∈ U →
      ⟪a - b, f u a - f u b⟫ ≤ l u * ‖a - b‖ ^ 2) →
    0 < α → (∀ᵐ u ∂volume.restrict I, l u ≤ -α) →
    ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      ‖x t - y t‖ ≤ Real.exp (-α * (t - s)) * ‖x s - y s‖ := by
  intro E _ _ _ U I f x y l α hx hy _hl hf _hα hα s hs t ht hst
  have bound : ∀ᵐ u ∂volume.restrict I, ∀ a b : E, (u, a) ∈ U → (u, b) ∈ U →
      ⟪a - b, f u a - f u b⟫ ≤ -α * ‖a - b‖ ^ 2 := by
    filter_upwards [hf, hα] with u hu hle
    intro a b ha hb
    exact (hu a b ha hb).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  have h := forced (r := fun _ => 0) hx (by simpa using hy)
    (locallyIntegrableOn_const (-α)) (locallyIntegrableOn_const 0) bound s hs t ht hst
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] using h

end FourVolumes.EQ02.Radial
