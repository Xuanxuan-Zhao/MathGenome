import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.FiniteSliceDensity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.LocalRepresentation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.SemifiniteOrder

open MeasureTheory
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.FiniteSliceDensity

theorem boundedIntegral :
    Specs.JointAnalysis.AN03.FiniteSliceDensity.boundedIntegral.{u} := by
  intro X _ μ ν C hC hd
  have ha := (Measure.absolutelyContinuous_of_le_smul hd).ae_le
  have hi (f : Lp ℝ 1 μ) : Integrable f ν :=
    (L1.integrable_coeFn f).of_measure_le_smul ENNReal.ofReal_ne_top hd
  have hb (f : Lp ℝ 1 μ) : (∫ x, ‖f x‖ ∂ν) ≤ C * ‖f‖ := by
    refine (integral_mono_measure hd (ae_of_all _ fun x => norm_nonneg (f x))
      ((L1.integrable_coeFn f).norm.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul, L1.norm_eq_integral_norm]
  let T : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂ν
      map_add' := by
        intro f g
        exact (integral_congr_ae ((Lp.coeFn_add f g).filter_mono ha)).trans
          (integral_add (hi f) (hi g))
      map_smul' := by
        intro c f
        exact (integral_congr_ae ((Lp.coeFn_smul c f).filter_mono ha)).trans
          (integral_smul c f) }
  have ht (f : Lp ℝ 1 μ) : ‖T f‖ ≤ C * ‖f‖ :=
    (norm_integral_le_integral_norm _).trans (hb f)
  exact ⟨T.mkContinuous C ht, T.mkContinuous_norm_le hC ht, fun f =>
    ⟨hi f, by simpa only [Real.norm_eq_abs] using hb f, rfl⟩⟩

theorem finiteSliceDensity :
    Specs.JointAnalysis.AN03.FiniteSliceDensity.finiteSliceDensity.{u} := by
  intro X _ μ ν C hμ hC hd
  obtain ⟨L, hL, htest⟩ := boundedIntegral μ ν C hC hd
  obtain ⟨u, hu, hbu, hrep⟩ := LocalRepresentation.representation μ hμ L
  have bu : ∃ M : ℝ, ∀ x, ‖u x‖ ≤ M :=
    ⟨‖L‖, fun x => by simpa only [Real.norm_eq_abs] using hbu x⟩
  have slice (E : Set X) (hm : MeasurableSet E) (hf : μ E < ∞) :
      (∫ x in E, u x ∂μ) = ν.real E := by
    let f := indicatorConstLp 1 hm hf.ne (1 : ℝ)
    have he : ⇑f =ᵐ[μ] E.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    calc
      _ = ∫ x, f x * u x ∂μ := by
        rw [← integral_indicator hm]
        apply integral_congr_ae
        filter_upwards [he] with x hx
        rw [hx]
        by_cases h : x ∈ E <;> simp [h]
      _ = L f := (hrep f).2.symm
      _ = ∫ x, f x ∂ν := (htest f).2.2
      _ = ν.real E := (integral_congr_ae
        (he.filter_mono (Measure.absolutelyContinuous_of_le_smul hd).ae_le)).trans
          (integral_indicator_one hm)
  have hpos : ∀ᵐ x ∂μ, 0 ≤ u x := by
    refine SemifiniteOrder.ae_le_of_setIntegral_le hμ.1
      (measurable_const (a := (0 : ℝ))) hu ⟨0, by simp⟩ bu ?_
    intro E hm hf
    rw [slice E hm hf, integral_zero]
    exact measureReal_nonneg
  let g := fun x => max (u x) 0
  have hg : Measurable g := hu.max measurable_const
  have bg (x : X) : 0 ≤ g x ∧ g x ≤ C :=
    ⟨le_max_right _ _, max_le (((le_abs_self _).trans (hbu x)).trans hL) hC⟩
  have eg : g =ᵐ[μ] u := hpos.mono fun _ hx => max_eq_left hx
  refine ⟨g, hg, bg, ?_, ?_⟩
  · intro E hm hf
    have hν : ν E < ∞ := (hd E).trans_lt (by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
    have ig : IntegrableOn g E μ := IntegrableOn.of_bound hf hg.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (bg x).1]; exact (bg x).2)
    rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun x => (bg x).1),
      integral_congr_ae (eg.filter_mono (ae_restrict_le)), slice E hm hf,
      ofReal_measureReal hν.ne]
  · intro h hh bh hs
    have bh' : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M :=
      ⟨C, fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (bh x).1]; exact (bh x).2⟩
    have eq (E : Set X) (hm : MeasurableSet E) (hf : μ E < ∞) :
        (∫ x in E, h x ∂μ) = ∫ x in E, u x ∂μ := by
      rw [slice E hm hf, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => (bh x).1) hh.aestronglyMeasurable, ← hs E hm hf]
      rfl
    have h₁ := SemifiniteOrder.ae_le_of_setIntegral_le hμ.1 hh hu bh' bu
      (fun E hm hf => (eq E hm hf).le)
    have h₂ := SemifiniteOrder.ae_le_of_setIntegral_le hμ.1 hu hh bu bh'
      (fun E hm hf => (eq E hm hf).ge)
    filter_upwards [h₁, h₂, eg] with x hx hy hz
    exact (le_antisymm hx hy).trans hz.symm

end JointAnalysis.AN03.FiniteSliceDensity
