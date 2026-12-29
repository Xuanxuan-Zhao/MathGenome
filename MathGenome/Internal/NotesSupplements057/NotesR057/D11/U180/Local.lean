import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U180.Local
import MathGenome.Internal.RealAnalysis.D11.Ch15.LebesgueRNSigmaFiniteSigned
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory D11.Ch14.ScalarInterfaces D11.Ch15.LebesgueRNSigmaFiniteSigned
open Specs.D11.Ch14.ExtendedSignedVariant
open Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned (Density)
open scoped ENNReal

namespace NotesR057.D11.U180

/-- R057-D11-180. Finite variation makes both sign integrals finite. -/
private theorem density_setIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : ExtendedSignedMeasure X} {f : X → ℝ}
    (hf : Density μ a f) {E : Set X} (hE : MeasurableSet E)
    (hfin : variation_value a E < ⊤) :
    ∫ x in E, f x ∂μ = (a.value ⟨E, hE⟩).toReal := by
  have hi := (integrable_indicator_iff hE).mp (density_local_integrable μ a f hf E hE hfin)
  rw [density_variation μ a f hf E hE] at hfin
  have hp : (∫⁻ x in E, ENNReal.ofReal (f x) ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self _)) hfin
  have hn : (∫⁻ x in E, ENNReal.ofReal (-f x) ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le_abs _)) hfin
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hf.2.2 E hE,
    EReal.toReal_sub (mt EReal.coe_ennreal_eq_top_iff.mp hp.ne) (EReal.coe_ennreal_ne_bot _)
      (mt EReal.coe_ennreal_eq_top_iff.mp hn.ne) (EReal.coe_ennreal_ne_bot _),
    EReal.toReal_coe_ennreal, EReal.toReal_coe_ennreal]

/-- R057-D11-180. Local uniqueness for any reference measure. -/
theorem density_indicator_ae_eq : Specs.NotesR057.D11.U180.density_indicator_ae_eq := by
  intro X _ μ a f g hf hg E hE hfin
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (density_local_integrable μ a f hf E hE hfin)
    (density_local_integrable μ a g hg E hE hfin) ?_
  intro s hs _
  have h := lt_of_le_of_lt (measure_mono (Set.inter_subset_right (s := s))) hfin
  rw [setIntegral_indicator hE, setIntegral_indicator hE,
    density_setIntegral hf (hs.inter hE) h, density_setIntegral hg (hs.inter hE) h]

end NotesR057.D11.U180
