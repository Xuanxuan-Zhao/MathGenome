import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ParabolicOrder
import MathGenome.Internal.LinearPDE.P201.Heat.WeakComparison

open MeasureTheory P201Specs.Heat.WeakComparison P201.Heat.WeakComparison
namespace FourVolumes.EQ01.ParabolicOrder

set_option maxHeartbeats 1000000 in
theorem comparison : Spec.comparison := by
  intro m Ω hΩ tr htr T A ν hA u v du dv f g U V hu hv hinit htrace heu hev hfg
  -- This invokes common_exceptional_set on the difference inequality.
  apply comparison_fixed_tests Ω hΩ tr htr T.val T.property A ν hA
    u v du dv U V hu hv hinit htrace
  intro η hη
  obtain ⟨M, _, hb⟩ := hA.2.2
  filter_upwards [heu η, hev η, hfg η hη, hA.2.1.prodMk_left,
    Measure.ae_ae_of_ae_prod hb] with t eu ev hle hm hbound
  have hform := form_sub_left Ω (A t) hm M (hbound.mono fun _ hx => hx.1)
    (u t) (v t) η.val
  change du t η - dv t η + form Ω (A t) (u t - v t) η.val ≤ 0
  rw [hform, sub_add_sub_comm, eu, ev]
  exact sub_nonpos.mpr hle

end FourVolumes.EQ01.ParabolicOrder
