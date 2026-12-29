import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalGeodesic
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTClosedEmbedding
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuantileLaw
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

open MeasureTheory Set Filter AffineMap A056.OT
open scoped Topology
noncomputable section
namespace A056.Transport
open IntervalSpec
attribute [local instance] uniform01_probability
variable {a b : ℝ}

local instance probI (μ : Laws a b) : IsProbabilityMeasure (intervalLaw μ.law.toMeasure) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

private theorem canonical (μ : Laws a b) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Q μ u ∈ Icc a b ∧ Q μ u =
        sInf {x ∈ Icc a b | u ≤ μ.law.toMeasure.real {y | (y : ℝ) ≤ x}} := by
  have e (x : ℝ) : Q μ u ≤ x ↔ u ≤ μ.law.toMeasure.real {y | (y : ℝ) ≤ x} := by
    rw [Q, quantile_le_iff _ hu, cdf_intervalLaw]
  have h := (e _).mp le_rfl
  have hm : Q μ u ∈ Icc a b := by
    constructor
    · by_contra! ht
      rw [show {y : Icc a b | (y : ℝ) ≤ Q μ u} = ∅ from
        eq_empty_of_forall_notMem fun y hy => ht.not_ge (y.property.1.trans hy),
        measureReal_empty] at h
      exact hu.1.not_ge h
    · apply (e b).mpr
      rw [show {y : Icc a b | (y : ℝ) ≤ b} = univ from
        eq_univ_of_forall fun y => y.property.2, probReal_univ]
      exact hu.2.le
  refine ⟨hm, Eq.symm (IsLeast.csInf_eq ?_)⟩
  exact ⟨⟨hm,h⟩, fun x hx => (e x).mpr hx.2⟩

private theorem recover {f : ℝ → ℝ} (hf : Measurable f)
    (hm : MonotoneOn f (Ioo 0 1)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousWithinAt f (Iic u) u) :
    quantile (uniform01.map f) u = f u := by
  let _ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr uniform01_probability
  have e (x : ℝ) : quantile (uniform01.map f) u ≤ x ↔
      u ≤ volume.real ((f ⁻¹' Iic x) ∩ Ioo (0 : ℝ) 1) := by
    rw [quantile_le_iff _ hu, cdf, Measure.real, Measure.map_apply hf measurableSet_Iic,
      uniform01, Measure.restrict_apply (hf measurableSet_Iic)]
    rfl
  apply le_antisymm
  · apply (e _).mpr
    have sub : Ioo 0 u ⊆ (f ⁻¹' Iic (f u)) ∩ Ioo 0 1 := by
      intro v hv
      have h : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,hv.2.trans hu.2⟩
      exact ⟨hm h hu hv.2.le,h⟩
    have fin := ne_of_lt (lt_of_le_of_lt (measure_mono
      (inter_subset_right (s := f ⁻¹' Iic (f u)) (t := Ioo (0 : ℝ) 1)))
      (show volume (Ioo (0 : ℝ) 1) < ⊤ by simp))
    simpa [Measure.real, Real.volume_Ioo, hu.1.le] using measureReal_mono sub fin
  · by_contra! h
    set x := quantile (uniform01.map f) u
    have he := (e x).mp le_rfl
    have hn := (hc.mono Iio_subset_Iic_self).eventually (lt_mem_nhds h)
    obtain ⟨v,hv,hx⟩ := (hn.and (show ∀ᶠ v in 𝓝[<] u, v ∈ Ioo 0 u from
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds hu.1))).mono fun _ z => ⟨z.2,z.1⟩)).exists
    have sub : (f ⁻¹' Iic x) ∩ Ioo 0 1 ⊆ Ioo 0 v := by
      intro w hw
      exact ⟨hw.2.1, lt_of_not_ge fun hwv =>
        (not_lt_of_ge (le_trans (hm ⟨hx.1,hx.2.trans hu.2⟩ hw.2 hwv) hw.1)) hv⟩
    have bad := he.trans (measureReal_mono sub (by simp))
    simp [Measure.real, Real.volume_Ioo, hx.1.le] at bad
    exact hx.2.not_ge bad

private theorem real_sq (μ ν : Pp ℝ 2 (by norm_num)) :
    Wp μ ν ^ 2 = ∫ u, |quantile μ.law u - quantile ν.law u| ^ 2 ∂uniform01 := by
  obtain ⟨π,hπ,ho,_⟩ := monotoneRearrangement _ μ ν
  have h := (wp_rpow μ ν).trans ho.2.symm
  rw [planCost_power ho.1] at h
  have hh := EReal.coe_injective h
  rw [hπ, MeasureTheory.integral_map
    ((measurable_quantile μ.law).prodMk (measurable_quantile ν.law)).aemeasurable
    (by fun_prop)] at hh
  simpa [Real.rpow_two, Real.dist_eq] using hh

private theorem interval_sq (hab : a ≤ b) (μ ν : Laws a b) :
    Wp μ ν ^ 2 = ∫ u, |Q μ u - Q ν u| ^ 2 ∂uniform01 := by
  obtain ⟨F,hF,_,_,hd,_⟩ := (wpInterval a b hab).2.2
  rw [← hd, real_sq, hF, hF, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  rfl

private theorem qmem (μ : Laws a b) : MemLp (Q μ) 2 uniform01 := by
  apply MemLp.of_bound (measurable_quantile _).aestronglyMeasurable (max (-a) b)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
    with u hu
  rw [Real.norm_eq_abs, abs_le]
  have hm := (canonical μ u hu).1
  exact ⟨neg_le.mp ((neg_le_neg hm.1).trans (le_max_left _ _)), hm.2.trans (le_max_right _ _)⟩

private abbrev H := Lp ℝ 2 uniform01

private theorem identify (x y z : H) (t : ℝ)
    (h : dist x z = t * dist x y) (k : dist z y = (1-t) * dist x y) :
    z = lineMap x y t := by
  obtain ⟨r,hr,rfl⟩ := dist_add_dist_eq_iff.mp
    (show dist x z + dist z y = dist x y by rw [h,k]; ring)
  rw [dist_comm, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hr.1] at h
  by_cases he : x = y
  · subst y
    simp
  rw [mul_right_cancel₀ (dist_ne_zero.mpr he) h]

private theorem interp (hab : a ≤ b) (μ ν : Laws a b) (t : ↥(Icc (0 : ℝ) 1)) :
    ∃ ρ : Laws a b, let f := fun u => (1 - t.val) * Q μ u + t.val * Q ν u
                    intervalLaw ρ.law.toMeasure = uniform01.map f ∧
                    ∀ u ∈ Ioo (0 : ℝ) 1, Q ρ u = f u := by
  let f := fun u => (1 - t.val) * Q μ u + t.val * Q ν u
  have ht := sub_nonneg.mpr t.property.2
  have h0 := t.property.1
  have mf : Measurable f := (measurable_const.mul (measurable_quantile _)).add
    (measurable_const.mul (measurable_quantile _))
  have bound (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : f u ∈ Icc a b :=
    convex_Icc a b (canonical μ u hu).1 (canonical ν u hu).1 ht h0 (sub_add_cancel _ _)
  obtain ⟨_,_,_,_,_,g,mg,hg,_⟩ := (wpInterval a b hab).2.2
  let σ := ProbabilityMeasure.map (⟨uniform01, uniform01_probability⟩ : ProbabilityMeasure ℝ) (g ∘ f)
  let ρ : Laws a b := ⟨σ,(wpInterval a b hab).1 σ⟩
  have eq : intervalLaw ρ.law.toMeasure = uniform01.map f := by
    change (uniform01.map (g ∘ f)).map Subtype.val = _
    rw [Measure.map_map measurable_subtype_coe (mg.comp mf)]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with u hu
    exact congrArg Subtype.val (hg ⟨f u,bound u hu⟩)
  refine ⟨ρ,eq,?_⟩
  intro u hu
  rw [Q, eq]
  apply recover mf _ hu
  · exact (continuousWithinAt_const.mul (quantile_leftContinuous _ hu)).add
      (continuousWithinAt_const.mul (quantile_leftContinuous _ hu))
  · intro x hx y hy hxy
    exact add_le_add
      (mul_le_mul_of_nonneg_left (quantile_monotoneOn _ hx hy hxy) ht)
      (mul_le_mul_of_nonneg_left (quantile_monotoneOn _ hx hy hxy) h0)

theorem intervalGeodesic : IntervalSpec.intervalGeodesic := by
  intro a b hab
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  let J : Laws a b → H := fun μ => (qmem μ).toLp (Q μ)
  have rep (μ : Laws a b) : ⇑(J μ) =ᵐ[uniform01] Q μ := (qmem μ).coeFn_toLp
  have iso (μ ν : Laws a b) : dist (J μ) (J ν) = Wp μ ν := by
    apply (sq_eq_sq₀ dist_nonneg (wp_nonneg μ ν)).mp
    rw [interval_sq hab, dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_sub (J μ) (J ν), rep μ, rep ν] with u h hμ hν
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, h, Pi.sub_apply, hμ, hν]
  have inj : Function.Injective J := by
    intro μ ν he
    apply (wp_eq_zero_iff μ ν).mp
    rw [← iso, he, dist_self]
  refine ⟨(wpInterval a b hab).1, canonical,
    ⟨J,inj,rep,fun μ ν => ⟨iso μ ν, interval_sq hab μ ν⟩⟩,?_⟩
  intro μ ν
  choose γ hγ using interp hab μ ν
  have line (t : ↥(Icc (0 : ℝ) 1)) : J (γ t) = lineMap (J μ) (J ν) t.val := by
    rw [lineMap_apply_module]
    apply Lp.ext
    filter_upwards [rep (γ t), rep μ, rep ν,
      Lp.coeFn_add ((1-t.val) • J μ) (t.val • J ν),
      Lp.coeFn_smul (1-t.val) (J μ), Lp.coeFn_smul t.val (J ν),
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with u h hμ hν hadd h₁ h₂ hu
    rw [h, (hγ t).2 u hu, hadd, Pi.add_apply, h₁, h₂, Pi.smul_apply,
      Pi.smul_apply, hμ, hν, smul_eq_mul, smul_eq_mul]
  refine ⟨γ,⟨inj ?_,inj ?_,?_⟩,?_,?_,hγ⟩
  · simp [line]
  · simp [line]
  · intro s t
    rw [← iso, line, line, dist_lineMap_lineMap, Real.dist_eq, iso]
  · rintro δ ⟨h₀,h₁,hd⟩
    funext t
    apply inj
    rw [line]
    apply identify
    · have e := hd ⟨0,by simp⟩ t
      rw [h₀] at e
      simpa [iso, abs_of_nonneg t.property.1] using e
    · have e := hd t ⟨1,by simp⟩
      rw [h₁] at e
      simpa [iso, abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub] using e
  · rintro rfl t
    apply inj
    simp [line]

end A056.Transport
