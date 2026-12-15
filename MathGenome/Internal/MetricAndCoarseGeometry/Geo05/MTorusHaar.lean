import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorus
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusHaar
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Geo05

abbrev fundamentalCell := MTorusHaarSpec.fundamentalCell

instance haar_isProbabilityMeasure : IsProbabilityMeasure haar := by
  delta haar MTorusSpec.haar
  infer_instance

instance haar_isAddHaarMeasure : haar.IsAddHaarMeasure := by
  delta haar MTorusSpec.haar
  infer_instance

theorem haar_support : haar.support = univ :=
  Measure.support_eq_univ

private theorem measurableSet_fundamentalCell (a : E) :
    MeasurableSet (fundamentalCell a) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

-- The source measure of Mathlib's torus-to-cell equivalence is definitionally `haar`.
private theorem measurePreserving_cellEquiv (a : E) :
    MeasurePreserving (UnitAddTorus.measurableEquivPiIoc a).symm
      (Measure.comap (Subtype.val : fundamentalCell a → E) volume) haar :=
  (UnitAddTorus.measurePreserving_equivPiIoc a).symm

/-- Coordinatewise projection pushes forward Lebesgue measure on a fundamental cell. -/
theorem measurePreserving_proj (a : E) :
    MeasurePreserving proj (volume.restrict (fundamentalCell a)) haar := by
  have hproj : Measurable proj :=
    Measurable.of_eval fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  refine ⟨hproj, ?_⟩
  rw [← map_comap_subtype_coe (measurableSet_fundamentalCell a) volume,
    Measure.map_map hproj measurable_subtype_coe]
  exact (measurePreserving_cellEquiv a).map_eq

theorem integral_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : T → V) (a : E) :
    ∫ t, f t ∂haar = ∫ x in fundamentalCell a, f (proj x) :=
  UnitAddTorus.integral_preimage f a

theorem lintegral_proj (f : T → ℝ≥0∞) (a : E) :
    ∫⁻ t, f t ∂haar = ∫⁻ x in fundamentalCell a, f (proj x) :=
  UnitAddTorus.lintegral_preimage f a

/-- The equivalence transfers almost-everywhere statements about arbitrary predicates. -/
theorem ae_proj_iff (p : T → Prop) (a : E) :
    (∀ᵐ t ∂haar, p t) ↔ ∀ᵐ x ∂volume.restrict (fundamentalCell a), p (proj x) := by
  rw [ae_restrict_iff_subtype (measurableSet_fundamentalCell a)]
  rw [← (measurePreserving_cellEquiv a).map_eq]
  exact (UnitAddTorus.measurableEquivPiIoc a).symm.measurableEmbedding.ae_map_iff

theorem integral_haar_add_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : T → V) (s : T) :
    ∫ t, f (t + s) ∂haar = ∫ t, f t ∂haar := by
  simpa only [add_comm s] using integral_add_left_eq_self (μ := haar) f s

end Geo05
