import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U180.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U180.Local

open MeasureTheory Specs.D11.Ch14.ExtendedSignedVariant

namespace NotesR057.D11.U180

/-- R057-D11-180. Compare the densities simultaneously on all finite-variation
pieces, then at each point choose a piece containing it. -/
theorem density_unique : Specs.NotesR057.D11.U180.density_unique := by
  intro X _ μ a _ f g hf hg
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ,
      (spanningSets (variation_value a) n).indicator f x =
      (spanningSets (variation_value a) n).indicator g x :=
    ae_all_iff.mpr fun n => density_indicator_ae_eq μ a f g hf hg _
      (measurableSet_spanningSets _ n) (measure_spanningSets_lt_top _ n)
  filter_upwards [hall] with x hx
  have hmem := mem_spanningSetsIndex (variation_value a) x
  simpa only [Set.indicator_of_mem hmem] using hx (spanningSetsIndex (variation_value a) x)

end NotesR057.D11.U180
