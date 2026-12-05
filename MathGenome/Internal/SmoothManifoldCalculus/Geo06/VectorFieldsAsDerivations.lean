import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VectorFieldsAsDerivations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.VectorFieldDerivations

/-! The action of a smooth field on global scalar functions, including
the coefficient formula in the original charts of a mixed atlas. -/
namespace Geo06.VectorFieldsAsDerivations

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.ModelData SmoothManifolds.TangentData
open Specs.Geo06.VectorFieldsAsDerivations
open Specs.Geo06.TangentDerivations (CompatibleChartAt)
open Set Filter
open scoped Topology

universe u

theorem correspondence : correspondenceType.{u} :=
  SmoothManifolds.VectorFields.correspondence

theorem locality : localityType.{u} :=
  SmoothManifolds.VectorFields.locality

theorem local_action : local_actionType.{u} :=
  SmoothManifolds.VectorFields.local_action

theorem chart_coefficients : chart_coefficientsType.{u} :=
  SmoothManifolds.VectorFields.chart_coefficients

theorem related_iff : related_iffType.{u} :=
  SmoothManifolds.VectorFields.related_iff

theorem exists_global_extension : exists_global_extensionType.{u} := by
  intro n a M _ S p r hr
  obtain ⟨g, hg, heq⟩ := SmoothManifolds.exists_global_representative S p r hr
  exact ⟨⟨g, (SmoothManifolds.mem_globalSmoothAlgebra_iff S g).mpr hg⟩, heq⟩

/-- The two ambient extensions witnessing compatibility at a point continue
to witness compatibility on a sufficiently small neighborhood. -/
private theorem compatibleChart_eventually
    {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (e : ModelChart n b M) (p : M)
    (he : CompatibleChartAt S p e) :
    ∀ᶠ q in 𝓝 p, CompatibleChartAt S q e := by
  obtain ⟨hp, d, hd, hpd, ⟨F, ⟨U, hU, hpU, hF⟩, heqF⟩,
    ⟨G, ⟨V, hV, hpV, hG⟩, heqG⟩⟩ := he
  have heCont : ContinuousAt (fun q => (e q).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  have hdCont : ContinuousAt (fun q => (d q).val) p :=
    continuous_subtype_val.continuousAt.comp (d.continuousAt hpd)
  filter_upwards [e.open_source.mem_nhds hp, d.open_source.mem_nhds hpd,
    heCont.preimage_mem_nhds (hU.mem_nhds hpU),
    hdCont.preimage_mem_nhds (hV.mem_nhds hpV),
    heqF.eventually_nhds, heqG.eventually_nhds] with q hqe hqd hqU hqV hFq hGq
  exact ⟨hqe, d, hd, hqd, ⟨F, ⟨U, hU, hqU, hF⟩, hFq⟩,
    ⟨G, ⟨V, hV, hqV, hG⟩, hGq⟩⟩

theorem chart_coefficients_of_compatible_chart :
    chart_coefficients_of_compatible_chartType.{u} := by
  classical
  intro n a b M _ S B X D hXD e p he
  obtain ⟨coords, _, _, hcoords, _, _, _⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart S p e he
  choose g hg using fun i => SmoothManifolds.globalToGerm_surjective S p (coords i)
  have hnear (i : Fin n) : (g i).val =ᶠ[𝓝 p] (fun y => (e y).val i) := by
    apply Germ.coe_eq.mp
    exact (congrArg Subtype.val (hg i)).trans (hcoords i)
  obtain ⟨U, hU, hUopen, hpU⟩ := eventually_nhds_iff.mp
    ((compatibleChart_eventually S e p he).and (Filter.eventually_all.mpr hnear))
  refine ⟨U, hUopen, hpU, fun q hq => (hU q hq).1.1, g,
    fun i q hq => (hU q hq).2 i, ?_⟩
  intro q hq
  obtain ⟨ys, _, E, hys, hE, _, _⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart S q e (hU q hq).1
  refine ⟨ys, E, hys, hE, fun i => ?_⟩
  rw [hE]
  refine (hXD q (g i) (ys i) ?_).symm
  rw [hys]
  apply Germ.coe_eq.mpr
  filter_upwards [hUopen.mem_nhds hq] with y hy
  exact (hU y hy).2 i

theorem related_iff_canonical : related_iff_canonicalType.{u} := by
  intro n m a b M N _ _ S T B C f hf X Y D E hX hY
  exact related_iff S T B C f hf
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf)
    (Geo06.TangentDifferential.differential_spec S T f hf) X Y D E hX hY

end Geo06.VectorFieldsAsDerivations
