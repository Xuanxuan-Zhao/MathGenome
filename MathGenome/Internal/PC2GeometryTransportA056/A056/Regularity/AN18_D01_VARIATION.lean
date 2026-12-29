import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_VARIATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiablePush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CompactFieldFlow
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDerivative
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmoothMeanCurvature
import Mathlib.Analysis.ODE.ExistUnique

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace A056.Variation

theorem pushforward : VariationSpec.pushforward :=
  ⟨GrassmannPush.push_comp, RectifiablePush.push⟩

theorem stationary : VariationSpec.stationary := by intro N m U V; rfl

theorem curvature : VariationSpec.curvature := by
  intro N m U M T c V h hm hc hv hh cover
  exact SmoothMeanCurvature.curvature_all_charts hm hc hv hh cover

variable {N m : ℕ} {U : Set (E N)}

private theorem exterior (V : Varifold U m) (F : C1Diffeomorphism U U)
    (K : Set (E N)) (hc : IsCompact K) (hf : EqOn F.val.1 id (U \ K)) :
    ((V.push F).map Prod.fst).restrict (Subtype.val ⁻¹' K)ᶜ =
      V.weight.restrict (Subtype.val ⁻¹' K)ᶜ := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  let A : Set U := s ∩ (Subtype.val ⁻¹' K)ᶜ
  have ha : MeasurableSet A := hs.inter (measurable_subtype_coe hc.measurableSet).compl
  have hb : MeasurableSet ((Prod.fst : GrassmannBundle U m → U) ⁻¹' A) := measurable_fst ha
  have he : bundleMap (m := m) F ⁻¹' (Prod.fst ⁻¹' A) = Prod.fst ⁻¹' A := by
    ext z
    let y := (bundleMap F z).1
    change y ∈ A ↔ z.1 ∈ A
    constructor
    · intro h
      have e : y = z.1 := Subtype.ext (F.property.2.2.2.2.1.1.injOn
        y.property z.1.property (hf ⟨y.property,h.2⟩))
      rwa [← e]
    · intro h
      rwa [show y = z.1 from Subtype.ext (hf ⟨z.1.property,h.2⟩)]
  change ((V.push F).map Prod.fst) A = V.weight A
  rw [Varifold.weight, Measure.map_apply measurable_fst ha, Measure.map_apply measurable_fst ha,
    Varifold.push, Measure.map_apply (GrassmannPush.bundle_continuous F).1.measurable hb,
    he, withDensity_apply _ hb]
  trans ∫⁻ _ in Prod.fst ⁻¹' A, (1 : ℝ≥0∞) ∂V.val
  · apply setLIntegral_congr_fun hb
    intro z hz
    have eq : F.val.1 =ᶠ[𝓝 z.1.val] id :=
      Filter.mem_of_superset ((V.property.1.sdiff hc.isClosed).mem_nhds
        ⟨z.1.property,hz.2⟩) fun _ hy => hf hy
    have j : planeJacobian (fderiv ℝ F.val.1 z.1.val) z.2 = 1 := by
      rw [eq.fderiv_eq, fderiv_id, planeJacobian, GramVolumes.column_eq]
      exact LinearMap.normDet_subtype _
    exact (congrArg ENNReal.ofReal j).trans ENNReal.ofReal_one
  · simp

theorem flow_mass : VariationSpec.flow_mass := by
  intro N m U V X F h0 hode W hw hsub
  obtain ⟨a,G,ha,hg0,hg,hex⟩ := CompactFieldFlow.exists_flow V.property.1 X.val
    X.property.1.contDiffOn X.property.2.1 X.property.2.2
  obtain ⟨C,hC⟩ := (X.property.2.1.fderiv ℝ).exists_bound_of_continuous
    (X.property.1.continuous_fderiv one_ne_zero)
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC 0)⟩
  have hl : LipschitzWith L X.val :=
    lipschitzWith_of_nnnorm_fderiv_le (X.property.1.differentiable one_ne_zero) hC
  obtain ⟨b,hb,ho⟩ := Metric.eventually_nhds_iff.mp hode
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have hg' (t : ℝ) (ht : t ∈ Ioo (-r) r) := hg t
    ((abs_lt.mpr ht).trans_le (min_le_left a b))
  have eq : ∀ᶠ t in 𝓝 (0 : ℝ), EqOn (F t).val.1 (G t) U := by
    have hz : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    intro x hx
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => X.val) (s := fun _ => univ)
      (f := fun s => (F s).val.1 x) (g := fun s => G s x)
      (fun _ _ => hl.lipschitzOnWith) hz
      (fun s hs => ⟨ho (by rw [Real.dist_eq, sub_zero]; exact
        (abs_lt.mpr hs).trans_le (min_le_right a b)) x hx, trivial⟩)
      (fun s hs => ⟨(hg' s hs).2.2.2.2.1 x, trivial⟩)
      (by rw [hg0]; exact h0 hx) ht
  have fix : ∀ᶠ t in 𝓝 (0 : ℝ), EqOn (F t).val.1 id (U \ tsupport X.val) := by
    filter_upwards [eq, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-r) r from
      ⟨neg_lt_zero.mpr hr,hr⟩)] with t he ht
    exact fun x hx => (he hx.1).trans ((hg' t ht).2.2.2.1 x hx.2)
  let K := (Subtype.val : U → E N) ⁻¹' tsupport X.val
  have hk : IsCompact K := SmoothMeanCurvature.compact_subtype X.property.2.1 X.property.2.2
  have hd : HasDerivAt (fun t => ((V.push (F t)).map Prod.fst).real K)
      (V.firstVariation X) 0 := by
    refine VariationDerivative.mass_derivative V X _ X.property.2.1 X.property.2.2
      (Subset.rfl) K hk.measurableSet hk.closure (Subset.rfl) F h0 fix ?_
    intro ε hε
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds,
      (hex (ε / 2) (half_pos hε)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t he ht hn
    intro x hx
    have et : (F t).val.1 =ᶠ[𝓝 x] G t :=
      Filter.mem_of_superset (V.property.1.mem_nhds (X.property.2.2 hx)) fun _ hy => he hy
    have nt : t ≠ 0 := hn
    rw [et.fderiv_eq, ← inv_smul_smul₀ nt (fderiv ℝ X.val x), ← smul_sub (t⁻¹) (fderiv ℝ (G t) x - 1) (t • fderiv ℝ X.val x),
      norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_lt_iff₀ (abs_pos.mpr nt)]
    exact (ht x hx).trans_lt (by nlinarith [abs_pos.mpr nt])
  apply (hd.add_const (V.weight.real (W \ K))).congr_of_eventuallyEq
  filter_upwards [fix] with t ht
  let P : Varifold U m := ⟨V.push (F t), V.property.1, V.property.2.1,
    GrassmannPush.push_radon V (F t)⟩
  haveI := (GrassmannPush.weight_radon P).2.1
  have fin : P.weight W ≠ ∞ := measure_ne_top_of_subset subset_closure hw.measure_lt_top.ne
  have ee : P.weight (W \ K) = V.weight (W \ K) := by
    change P.weight (W ∩ Kᶜ) = V.weight (W ∩ Kᶜ)
    rw [← Measure.restrict_apply' hk.measurableSet.compl,
      ← Measure.restrict_apply' hk.measurableSet.compl]
    exact congrArg (fun μ : Measure U => μ W) (exterior V (F t) _ X.property.2.1 ht)
  change P.weight.real W = P.weight.real K + V.weight.real (W \ K)
  rw [← measureReal_inter_add_sdiff hk.measurableSet fin, inter_eq_self_of_subset_right hsub,
    Measure.real, Measure.real, Measure.real, ee]

end A056.Variation
