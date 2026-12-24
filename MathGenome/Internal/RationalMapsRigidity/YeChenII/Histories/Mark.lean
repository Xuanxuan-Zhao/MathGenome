import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Density
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Metric Function
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

abbrev coefficientLebesgueValue : MarkSpec.coefficientLebesgueValue_type :=
  MarkSpec.coefficientLebesgueValue

open private areaNoAtoms areaWeight areaWeight_measurable density_pos from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change

private local instance : NullSingletonClass sphericalArea :=
  areaNoAtoms GermSpec.Model.sphere

private theorem finite_ae_iff {P : S → Prop} :
    (∀ᵐ p ∂sphericalArea, P p) ↔ ∀ᵐ z ∂planeArea, P (sphereFinite z) := by
  have hE : MeasurableEmbedding sphereFinite :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hmap : (∀ᵐ p ∂sphericalArea, P p) ↔
      ∀ᵐ z ∂planeArea.withDensity (areaWeight .sphere), P (sphereFinite z) := by
    simp only [ae_iff]
    change (Measure.map sphereFinite (planeArea.withDensity (areaWeight .sphere))) _ = 0 ↔ _
    rw [hE.map_apply]
    rfl
  rw [hmap, ae_withDensity_iff (areaWeight_measurable .sphere)]
  have hp (z : ℂ) : areaWeight .sphere z ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (density_pos .sphere z)))
  exact ⟨fun h => h.mono fun z hz => hz (hp z), fun h => h.mono fun _ hz _ => hz⟩

private theorem periodic_countable {d : ℕ} (hd : 2 ≤ d) (f : Rat d) :
    {p | IsPeriodic f p}.Countable := by
  have hfix (n : ℕ) : {p | ratIterate f (n + 1) p = p}.Finite := by
    obtain ⟨r, hr⟩ := rat_iterate f (n + 1)
    change {p | RatdefsSpec.ratIterate f (n + 1) p = p}.Finite
    rw [← hr]
    apply rat_fixedPoints_finite r
    intro hid
    have hb : Function.Bijective r.val := hid ▸ Function.bijective_id
    have hdeg := (rat_bijective_iff r).mp hb
    have hle : 2 ≤ d ^ (n + 1) := hd.trans (Nat.le_pow (by omega))
    omega
  apply (countable_iUnion (fun n => (hfix n).countable)).mono
  rintro p ⟨n, hn, hret, _⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mem_iUnion.mpr ⟨m, hret⟩

private theorem iterate_preimage_countable {d : ℕ} (f : Rat d) (n : ℕ)
    {E : Set S} (hE : E.Countable) : (ratIterate f n ⁻¹' E).Countable := by
  classical
  obtain ⟨r, hr⟩ := rat_iterate f n
  have hcover : ratIterate f n ⁻¹' E ⊆ ⋃ p : E, r.val ⁻¹' ({p.val} : Set S) := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨ratIterate f n q, hq⟩, by exact congrFun hr q⟩
  let : Countable E := hE.to_subtype
  exact (countable_iUnion (fun p : E => (rat_fibers_finite r p.val).countable)).mono hcover

theorem existsJuliaLebesgueMark : MarkSpec.existsJuliaLebesgueMark_type := by
  intro d hd f μ hμ hne
  have hnorm : ∀ᵐ p ∂sphericalArea, ‖μ p‖ = 0 ∨ ‖μ p‖ = 1 := by
    simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hμ.2
  have hu : ∃ᶠ p in ae sphericalArea, ‖μ p‖ = 1 := by
    have hnz : ∃ᶠ p in ae sphericalArea, μ p ≠ 0 := by
      change ¬ (∀ᵐ p ∂sphericalArea, ¬ μ p ≠ 0)
      rw [ae_iff]
      simpa only [not_not] using (sphereCoefficient_ne_zero_iff μ).mp hne |>.ne'
    exact (hnorm.and_frequently hnz).mono fun _ ⟨h, hn⟩ =>
      h.resolve_left (fun h0 => hn (norm_eq_zero.mp h0))
  have hj : ∀ᵐ p ∂sphericalArea, p ∈ juliaSet f ∨ μ p = 0 := by
    have ho : IsOpen (fatouSet f) := isOpen_sUnion fun _ h => h.1
    have hm := ho.measurableSet
    exact ((ae_restrict_iff' hm).mp hμ.1.2.2).mono fun p hp => by
      by_cases hp' : p ∈ fatouSet f
      · exact Or.inr (hp hp')
      · exact Or.inl hp'
  obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
  have hcrit : (DegreeDefsSpec.criticalSet univ f.val).Countable :=
    C.finite_toSet.countable.mono fun p hp => (hC p).mpr hp
  have hcount : (⋃ n : ℕ, ratIterate f n ⁻¹'
      (DegreeDefsSpec.criticalSet univ f.val ∪ {p | IsPeriodic f p})).Countable :=
    countable_iUnion fun n => iterate_preimage_countable f n (hcrit.union (periodic_countable hd f))
  have hAvoid : ∀ᵐ p ∂sphericalArea, ∀ n : ℕ,
      ratIterate f n p ∉ DegreeDefsSpec.criticalSet univ f.val ∧
        ¬ IsPeriodic f (ratIterate f n p) := by
    have hn : ∀ᵐ p ∂sphericalArea, p ∉ (⋃ n : ℕ, ratIterate f n ⁻¹'
        (DegreeDefsSpec.criticalSet univ f.val ∪ {p | IsPeriodic f p})) := by
      rw [ae_iff]
      change sphericalArea {p | ¬ p ∉ _} = 0
      simpa only [not_not, Set.ofPred_mem_eq] using hcount.measure_zero sphericalArea
    refine hn.mono fun p hp n => ?_
    have h := fun hq => hp (mem_iUnion.mpr ⟨n, hq⟩)
    exact not_or.mp h
  let v : ℂ → ℂ := μ ∘ sphereFinite
  have hv : Measurable v := μ.measurable.comp D12Complex.continuous_sphereFinite.measurable
  have hb : ∀ᵐ z ∂planeArea, ‖v z‖ ≤ 1 :=
    (finite_ae_iff.mp hnorm).mono fun z hz => by rcases hz with hz | hz <;> simp [v, hz]
  have hloc : LocallyIntegrable v planeArea :=
    (memLp_top_of_bound (μ := (volume : Measure ℂ)) hv.aestronglyMeasurable 1 hb).locallyIntegrable (by simp)
  have hL := Density.plane_lebesgue_points isOpen_univ (hloc.locallyIntegrableOn univ)
  rw [Measure.restrict_univ] at hL
  have hmark : ∀ᵐ p ∂sphericalArea, coefficientLebesgueValue .finite μ p (μ p) := by
    apply finite_ae_iff.mpr
    refine hL.mono fun z hz => ⟨OnePoint.coe_ne_infty z, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hz 0 le_rfl ε hε
    exact ⟨δ, hδ, fun r hr hrδ => by
      change (∫ w in DiskSpec.disk z r, ‖v w - v z‖ ∂planeArea) / _ < ε
      exact h z r hr hrδ (by simp)⟩
  obtain ⟨p, ⟨⟨⟨hpj, hpa⟩, hpl⟩, hpu⟩⟩ := (((hj.and hAvoid).and hmark).and_frequently hu).exists
  exact ⟨p, hpj.resolve_right (fun h => by simp [h] at hpu), hpu, hpl, hpa⟩


open D12Complex.Chordal (chordal chordal_finite reciprocal reciprocal_chordal chartRotation)
open D12Complex.Mobius (mobiusMap_finite)
open CoefficientSpec (beltramiPullValue sphereCoefficientIn planeSphereBeltramiPull
  planeSphereBeltramiFactor)
open private coordinate_continuousAt finiteCoordinate_infinityParametrization from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private physicalChart_injective complex_derivative_det sphericalDist_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private beltramiPullValue_mul from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws

private theorem reciprocal_finite_eq (z : ℂ) :
    reciprocal (sphereFinite z) = D12Complex.infinityParametrization z := by
  by_cases h : z = 0
  · subst z
    simp [reciprocal, D12Complex.Mobius.mobiusMap, D12Complex.infinityParametrization,
      D12Complex.Mobius.spherePair, D12Complex.sphereFinite, D12Complex.sphereInfty]
  · unfold reciprocal
    rw [mobiusMap_finite _ _ (by simpa using h)]
    simp [D12Complex.infinityParametrization, h, div_eq_mul_inv]

private theorem sphere_chordal_coordinate (c : SphereCoordinate) {x y : S}
    (hx : x ∈ (sphereCoordinate c).source) (hy : y ∈ (sphereCoordinate c).source) :
    chordal (sphereFinite (sphereCoordinate c x)) (sphereFinite (sphereCoordinate c y)) =
      chordal x y := by
  cases c
  · exact congrArg₂ chordal ((sphereCoordinate .finite).left_inv hx)
      ((sphereCoordinate .finite).left_inv hy)
  · rw [← reciprocal_chordal, reciprocal_finite_eq, reciprocal_finite_eq]
    exact congrArg₂ chordal ((sphereCoordinate .reciprocal).left_inv hx)
      ((sphereCoordinate .reciprocal).left_inv hy)

private def rotationDenom (a b z : ℂ) : ℂ := 1 - star a * (b * z)

private def rotationCoordinate (a b z : ℂ) : ℂ :=
  (a + b * z) / rotationDenom a b z

private theorem physicalChart_eq_coordinate (c : SphereCoordinate) (u : UnitPhase)
    (x : S) (t : ℝ) {z : ℂ}
    (hz : rotationDenom (sphereCoordinate c x) ((u : ℂ) * (t : ℂ)) z ≠ 0) :
    A c u x t z =
      (sphereCoordinate c).symm (rotationCoordinate (sphereCoordinate c x) ((u : ℂ) * t) z) := by
  have h (a : ℂ) (ha : rotationDenom a ((u : ℂ) * (t : ℂ)) z ≠ 0) :
      chartRotation (-a) (sphereFinite ((u : ℂ) * ((t : ℂ) * z))) =
        sphereFinite (rotationCoordinate a ((u : ℂ) * (t : ℂ)) z) := by
    unfold chartRotation
    rw [mobiusMap_finite _ _ (by simpa [rotationDenom, star_neg, mul_assoc, sub_eq_add_neg,
      add_comm] using ha)]
    congr 1
    simp [rotationCoordinate, rotationDenom, star_neg, mul_assoc, sub_eq_add_neg, add_comm]
  cases c
  · exact h _ hz
  · change reciprocal (chartRotation (-D12Complex.infinityCoordinate x)
      (sphereFinite ((u : ℂ) * ((t : ℂ) * z)))) = _
    rw [h (D12Complex.infinityCoordinate x) hz, reciprocal_finite_eq]
    rfl

private theorem rotationCoordinate_derivative {a b z : ℂ} (hz : rotationDenom a b z ≠ 0) :
    HasDerivAt (rotationCoordinate a b) (b * (1 + star a * a) / rotationDenom a b z ^ 2) z := by
  have hlin : HasDerivAt (fun w : ℂ => b * w) b z := by
    simpa using (hasDerivAt_id z).const_mul b
  have hnum := hlin.const_add a
  have hden : HasDerivAt (rotationDenom a b) (-(star a * b)) z :=
    by
      change HasDerivAt ((fun _ : ℂ => (1 : ℂ)) - fun w : ℂ => star a * (b * w)) _ z
      simpa only [zero_sub] using (hasDerivAt_const z (1 : ℂ)).sub (hlin.const_mul (star a))
  change HasDerivAt (fun w => (a + b * w) / rotationDenom a b w) _ z
  convert hnum.div hden hz using 1
  congr 1
  unfold rotationDenom
  ring

private theorem rotationCoordinate_derivative_norm {a : ℂ} (u : UnitPhase) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : rotationDenom a ((u : ℂ) * t) z ≠ 0) :
    ‖deriv (rotationCoordinate a ((u : ℂ) * t)) z‖ =
      t * (1 + ‖a‖ ^ 2) / ‖rotationDenom a ((u : ℂ) * t) z‖ ^ 2 := by
  rw [(rotationCoordinate_derivative hz).deriv, mul_comm (star a) a]
  change ‖(↑u * ↑t) * (1 + a * (starRingEnd ℂ) a) / _‖ = _
  rw [Complex.mul_conj', norm_div, norm_mul, norm_mul, u.property, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_pow,
    ← Complex.ofReal_pow]
  have he : (1 : ℂ) + ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem beltrami_norm_le (a v : ℂ) : ‖beltramiPullValue a v‖ ≤ ‖v‖ := by
  change ‖v * (star a / a)‖ ≤ ‖v‖
  by_cases h : a = 0
  · simp [h]
  · rw [norm_mul, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr h), mul_one]

private theorem coordinate_pullback_ae (c : SphereCoordinate) (u : UnitPhase)
    (x : S) {t : ℝ} (ht : 0 < t) (μ : SphereCoefficient univ) {K : Set ℂ}
    (hK : MeasurableSet K)
    (hD : ∀ z ∈ K, rotationDenom (sphereCoordinate c x) ((u : ℂ) * t) z ≠ 0) :
    planeSphereBeltramiPull (A c u x t) μ =ᵐ[planeArea.restrict K]
      fun z => beltramiPullValue (deriv (rotationCoordinate (sphereCoordinate c x) ((u : ℂ) * t)) z)
        (sphereCoefficientIn c μ (rotationCoordinate (sphereCoordinate c x) ((u : ℂ) * t) z)) := by
  let P := A c u x t
  let g := rotationCoordinate (sphereCoordinate c x) ((u : ℂ) * t)
  have hP : Function.Injective P := physicalChart_injective c u x t ht
  have hpole : ∀ᵐ z ∂planeArea.restrict K, P z ≠ sphereInfty :=
    ae_restrict_of_ae (by
      rw [ae_iff]
      simp only [not_not]
      change (volume : Measure ℂ) (P ⁻¹' {sphereInfty}) = 0
      exact ((countable_singleton sphereInfty).preimage hP).measure_zero _)
  filter_upwards [ae_restrict_mem hK, hpole] with z hz hp
  have he : P =ᶠ[𝓝 z] fun w => (sphereCoordinate c).symm (g w) := by
    have hc : Continuous (rotationDenom (sphereCoordinate c x) ((u : ℂ) * t)) := by
      unfold rotationDenom
      fun_prop
    exact (hc.continuousAt.eventually_ne (hD z hz)).mono fun w hw =>
      physicalChart_eq_coordinate c u x t hw
  have hez := he.eq_of_nhds
  have hg := rotationCoordinate_derivative (hD z hz)
  change μ (P z) * CoefficientSpec.planeSphereBeltramiFactor P z = _
  have hval (b : ℂ) : μ (P z) * beltramiPullValue b 1 = beltramiPullValue b (μ (P z)) := by
    simp [CoefficientSpec.beltramiPullValue]
  rw [CoefficientSpec.planeSphereBeltramiFactor, ite_eq_right hp, hval]
  cases c
  · have he' : finiteChart ∘ P =ᶠ[𝓝 z] g := he.mono fun w hw =>
      show finiteChart (P w) = g w by rw [hw]; rfl
    rw [he'.deriv_eq, hez]
    rfl
  · have hgz : g z ≠ 0 := by
      intro h
      apply hp
      rw [hez]
      change D12Complex.infinityParametrization (g z) = sphereInfty
      simp [h, D12Complex.infinityParametrization]
    have hi := hasDerivAt_inv hgz
    have he' : finiteChart ∘ P =ᶠ[𝓝 z] fun w => (g w)⁻¹ := he.mono fun w hw => by
      show finiteChart (P w) = (g w)⁻¹
      rw [hw]
      exact finiteCoordinate_infinityParametrization _
    have hd : deriv (fun w => (g w)⁻¹) z = -((g z) ^ 2)⁻¹ * deriv g z := by
      change HasDerivAt g _ z at hg
      rw [hg.deriv]
      exact (hi.comp z hg).deriv
    change beltramiPullValue (deriv (finiteChart ∘ P) z) (μ (P z)) =
      beltramiPullValue (deriv g z) (sphereCoefficientIn .reciprocal μ (g z))
    rw [he'.deriv_eq, hd, beltramiPullValue_mul]
    congr 1
    rw [hez]
    change beltramiPullValue (-((g z) ^ 2)⁻¹)
      (μ (D12Complex.infinityParametrization (g z))) = _
    rw [show D12Complex.infinityParametrization (g z) = sphereFinite (g z)⁻¹ from ite_eq_right hgz]
    rfl


open private chart_symm_embedding chart_lintegral from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change

private theorem sphere_chart_ae (c : SphereCoordinate) {Q : S → Prop}
    (hQ : ∀ᵐ y ∂sphericalArea, Q y) :
    ∀ᵐ w ∂planeArea, Q ((sphereCoordinate c).symm w) := by
  let g : ℂ → S := (sphereCoordinate c).symm
  have he : MeasurableEmbedding g := chart_symm_embedding (M := .sphere) c
  have hm : sphericalArea.restrict (g '' univ) =
      Measure.map g (planeArea.withDensity (areaWeight .sphere)) := by
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, he.lintegral_map]
    change (∫⁻ y in (GermSpec.chart (M := .sphere) c).symm '' univ, s.indicator 1 y
      ∂ChangeSpec.area .sphere) = _
    rw [chart_lintegral (M := .sphere) c univ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_withDensity_eq_lintegral_mul _ (areaWeight_measurable .sphere)
      ((measurable_const.indicator hs).comp he.measurable)).symm
  have h' : ∀ᵐ y ∂Measure.map g (planeArea.withDensity (areaWeight .sphere)), Q y :=
    hm ▸ ae_restrict_of_ae hQ
  exact ((ae_withDensity_iff (areaWeight_measurable .sphere)).mp
      (ae_of_ae_map he.measurable.aemeasurable h')).mono fun w hw =>
    hw (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (density_pos .sphere w))))

private theorem coordinate_coefficient_measurable (c : SphereCoordinate)
    (μ : SphereCoefficient univ) : Measurable (sphereCoefficientIn c μ) := by
  cases c
  · exact μ.measurable.comp D12Complex.continuous_sphereFinite.measurable
  · change Measurable fun w : ℂ => μ (sphereFinite w⁻¹) *
        (star (- (w ^ 2)⁻¹) / (- (w ^ 2)⁻¹))
    have hv := μ.measurable.comp (D12Complex.continuous_sphereFinite.measurable.comp
      (measurable_id.inv : Measurable fun w : ℂ => w⁻¹))
    have hw : Measurable fun w : ℂ => - (w ^ 2)⁻¹ := (measurable_id.pow_const 2).inv.neg
    exact hv.mul ((Complex.continuous_conj.measurable.comp hw).div hw)

private theorem coordinate_coefficient_bound (c : SphereCoordinate)
    (μ : SphereCoefficient univ) (hμ : ∀ᵐ p ∂sphericalArea, ‖μ p‖ ≤ 1) :
    ∀ᵐ w ∂planeArea, ‖sphereCoefficientIn c μ w‖ ≤ 1 := by
  filter_upwards [sphere_chart_ae c hμ] with w hw
  cases c
  · exact hw
  · by_cases h : w = 0
    · simp [h, CoefficientSpec.sphereCoefficientIn, CoefficientSpec.beltramiPullValue]
    · refine (beltrami_norm_le _ _).trans ?_
      change ‖μ (D12Complex.infinityParametrization w)‖ ≤ 1 at hw
      rwa [show D12Complex.infinityParametrization w = sphereFinite w⁻¹ from ite_eq_right h] at hw

private theorem physical_preimage_ae (c : SphereCoordinate) (u : UnitPhase) {x : S}
    (hx : x ∈ (sphereCoordinate c).source) {t : ℝ} (ht : 0 < t) {Q : S → Prop}
    (hQ : ∀ᵐ y ∂sphericalArea, Q y) :
    ∀ᵐ z ∂planeArea, Q (A c u x t z) := by
  rw [ae_iff] at hQ ⊢
  refine (physicalChart_null c u x hx t ht _).mp (measure_mono_null ?_ hQ)
  rintro _ ⟨z, hz, rfl⟩
  exact hz

private theorem coordinate_lebesgue_scale {c : SphereCoordinate} {μ : SphereCoefficient univ}
    {p : S} {a : ℂ} (h : coefficientLebesgueValue c μ p a)
    {l : Filter ℕ} {t : ℕ → ℝ} (ht : Tendsto t l (𝓝 0))
    (htp : ∀ᶠ i in l, 0 < t i) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun i => (∫ w in disk (sphereCoordinate c p) (C * t i),
        ‖sphereCoefficientIn c μ w - a‖ ∂planeArea) / (t i) ^ 2) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hsmall⟩ := h.2 (ε / (Real.pi * C ^ 2)) (by positivity)
  have hCt : Tendsto (fun i => C * t i) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht (a := C)
  filter_upwards [htp, hCt.eventually (gt_mem_nhds hδ)] with i hi hiδ
  have h' := hsmall (C * t i) (mul_pos hC hi) hiδ
  have hI : 0 ≤ ∫ w in disk (sphereCoordinate c p) (C * t i),
      ‖sphereCoefficientIn c μ w - a‖ ∂planeArea :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hI (sq_nonneg _))]
  apply (div_lt_iff₀ (sq_pos_of_pos hi)).mpr
  have h' := (div_lt_iff₀ (show 0 < Real.pi * (C * t i) ^ 2 by positivity)).mp h'
  convert h' using 1
  field_simp [hC.ne', Real.pi_ne_zero]



private theorem coordinate_dist_le (c : SphereCoordinate) {x p : S}
    (hx : x ∈ (sphereCoordinate c).source) (hp : p ∈ (sphereCoordinate c).source)
    {B : ℝ} (_hB : 0 ≤ B) (hBx : ‖sphereCoordinate c x‖ ≤ B)
    (hBp : ‖sphereCoordinate c p‖ ≤ B) :
    dist (sphereCoordinate c x) (sphereCoordinate c p) ≤ (1 + B ^ 2) * sphericalDist x p := by
  let a := sphereCoordinate c x
  let b := sphereCoordinate c p
  let J := Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖b‖ ^ 2)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJs : J ≤ 1 + B ^ 2 := by
    have ha : 1 + ‖a‖ ^ 2 ≤ 1 + B ^ 2 := by gcongr
    have hb : 1 + ‖b‖ ^ 2 ≤ 1 + B ^ 2 := by gcongr
    calc
      J ≤ Real.sqrt (1 + B ^ 2) * Real.sqrt (1 + B ^ 2) := by
        exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  have h := (sphericalChordalBounds x p).2.2
  rw [← sphere_chordal_coordinate c hx hp, chordal_finite] at h
  change ‖a - b‖ / J ≤ sphericalDist x p at h
  rw [dist_eq_norm]
  exact ((div_le_iff₀ hJ).mp h).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hJs (sphericalDist_nonneg x p))

private def derivativePhase (u : UnitPhase) (D : ℂ) : ℂ :=
  star ((u : ℂ) / D ^ 2) / ((u : ℂ) / D ^ 2)

private theorem phase_nonzero (u : UnitPhase) : (u : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (u.property.trans_ne one_ne_zero)

private theorem derivativePhase_continuousAt (u : UnitPhase) : ContinuousAt (derivativePhase u) 1 := by
  have h : ContinuousAt (fun D : ℂ => (u : ℂ) / D ^ 2) 1 :=
    continuousAt_const.div (continuousAt_id.pow 2) (by simp)
  exact (Complex.continuous_conj.continuousAt.comp h).div h (by simpa using phase_nonzero u)

private theorem rotation_derivative_phase {a : ℂ} (u : UnitPhase) {t : ℝ} (ht : 0 < t)
    {z v : ℂ} (hz : rotationDenom a ((u : ℂ) * t) z ≠ 0) :
    beltramiPullValue (deriv (rotationCoordinate a ((u : ℂ) * t)) z) v =
      v * derivativePhase u (rotationDenom a ((u : ℂ) * t) z) := by
  rw [(rotationCoordinate_derivative hz).deriv, mul_comm (star a) a]
  change CoefficientSpec.beltramiPullValue ((↑u * ↑t) * (1 + a * (starRingEnd ℂ) a) / _) v = _
  rw [Complex.mul_conj']
  let L := t * (1 + ‖a‖ ^ 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hfac :
      ((u : ℂ) * (t : ℂ)) * (1 + (‖a‖ : ℂ) ^ 2) / rotationDenom a ((u : ℂ) * t) z ^ 2 =
        (L : ℂ) * ((u : ℂ) / rotationDenom a ((u : ℂ) * t) z ^ 2) := by
    push_cast [L]
    ring
  rw [hfac]
  change beltramiPullValue _ v = _
  rw [beltramiPullValue_mul]
  change CoefficientSpec.beltramiPullValue _ (v * (star (L : ℂ) / (L : ℂ))) = _
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  change CoefficientSpec.beltramiPullValue _ (v * ((starRingEnd ℂ) (L : ℂ) / (L : ℂ))) = _
  rw [Complex.conj_ofReal, div_self hLc, mul_one]
  rfl

private theorem rotation_image_estimate {a : ℂ} (u : UnitPhase) {t R B : ℝ}
    (ht : 0 < t) (_hB : 0 ≤ B) (hR : 0 ≤ R) (ha : ‖a‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ R)
    (hden : (1 / 2 : ℝ) ≤ ‖rotationDenom a ((u : ℂ) * t) z‖) :
    dist (rotationCoordinate a ((u : ℂ) * t) z) a ≤ 2 * (1 + B ^ 2) * R * t := by
  let b := (u : ℂ) * t
  have hn : rotationDenom a b z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hdiff : rotationCoordinate a b z - a =
      (1 + a * star a) * (b * z) / rotationDenom a b z := by
    unfold rotationCoordinate
    rw [div_sub' hn]
    congr 1
    unfold rotationDenom
    ring
  rw [dist_eq_norm, hdiff]
  change ‖(1 + a * (starRingEnd ℂ) a) * (b * z) / rotationDenom a b z‖ ≤ _
  rw [Complex.mul_conj', norm_div, norm_mul, norm_mul, show ‖b‖ = t by
    simp [b, u.property, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]]
  have hnrm : ‖(1 : ℂ) + (‖a‖ : ℂ)^2‖ = 1 + ‖a‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [hnrm]
  apply (div_le_iff₀ (show 0 < ‖rotationDenom a b z‖ by linarith)).mpr
  calc
    (1 + ‖a‖ ^ 2) * (t * ‖z‖) ≤ (1 + B ^ 2) * (t * R) := by gcongr
    _ = (2 * (1 + B ^ 2) * R * t) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private theorem plane_integral_rescaled {g : ℂ → ℂ} (hg : Measurable g)
    {f : ℂ → ℝ} (hf : Measurable f) (hpos : ∀ w, 0 ≤ f w)
    {K W : Set ℂ} (hK : MeasurableSet K) (hinj : InjOn g K) (him : g '' K ⊆ W)
    (hD : ∀ z ∈ K, DifferentiableAt ℂ g z)
    {s : ℝ} (hs : 0 < s) (hjac : ∀ z ∈ K, s ≤ ‖deriv g z‖ ^ 2)
    (hiK : IntegrableOn (f ∘ g) K planeArea) (hiW : IntegrableOn f W planeArea) :
    s * (∫ z in K, f (g z) ∂planeArea) ≤ ∫ w in W, f w ∂planeArea := by
  let D : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have hder (z : ℂ) (hz : z ∈ K) : HasFDerivWithinAt g (D z) K z :=
    ((hD z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hchange := (Change.plane_change g K D hK hinj hder).2.1 (fun w => ENNReal.ofReal (f w))
  have hJ (z : ℂ) (hz : z ∈ K) : ENNReal.ofReal s ≤ ENNReal.ofReal |(D z).det| := by
    rw [show (D z).det = ‖deriv g z‖ ^ 2 from complex_derivative_det _, abs_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hjac z hz)
  have hle :
      (∫⁻ z in K, ENNReal.ofReal s * ENNReal.ofReal (f (g z)) ∂planeArea) ≤
        ∫⁻ w in W, ENNReal.ofReal (f w) ∂planeArea := calc
    _ ≤ ∫⁻ z in K, ENNReal.ofReal |(D z).det| * ENNReal.ofReal (f (g z)) ∂planeArea :=
      lintegral_mono_ae ((ae_restrict_mem hK).mono fun z hz => mul_le_mul_of_nonneg_right (hJ z hz) (zero_le))
    _ = ∫⁻ w in g '' K, ENNReal.ofReal (f w) ∂planeArea := hchange.symm
    _ ≤ _ := lintegral_mono_set him
  have hiK' : IntegrableOn (fun z => f (g z)) K planeArea := hiK
  rw [lintegral_const_mul _ (f := fun z => ENNReal.ofReal (f (g z))) (hf.comp hg).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hiK' (Eventually.of_forall fun z => hpos (g z)),
    ← ofReal_integral_eq_lintegral_ofReal hiW (Eventually.of_forall hpos),
    ← ENNReal.ofReal_mul hs.le] at hle
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hs.le (integral_nonneg fun z => hpos (g z))),
    ENNReal.toReal_ofReal (integral_nonneg hpos)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle


private theorem coordinate_coefficient_le (c : SphereCoordinate) (μ : SphereCoefficient univ)
    (w : ℂ) : ‖sphereCoefficientIn c μ w‖ ≤ ‖μ ((sphereCoordinate c).symm w)‖ := by
  cases c
  · rfl
  · by_cases h : w = 0
    · simp [h, CoefficientSpec.sphereCoefficientIn, CoefficientSpec.beltramiPullValue]
    · refine (beltrami_norm_le _ _).trans_eq ?_
      change ‖μ (sphereFinite w⁻¹)‖ = ‖μ (D12Complex.infinityParametrization w)‖
      rw [show D12Complex.infinityParametrization w = sphereFinite w⁻¹ from ite_eq_right h]

theorem lebesgueMark_blowup : MarkSpec.lebesgueMark_blowup_type := by
  intro l c u μ p a hμ hL ha x t hx ht hscale
  rcases hscale with ⟨htpos, hbig⟩
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hbig
  have hnear : ∀ᶠ i in l, sphericalDist (x i) p ≤ |C₀| * t i := by
    filter_upwards [htpos, hC₀] with i hi h
    rw [Real.norm_eq_abs, abs_of_nonneg (sphericalDist_nonneg _ _), Real.norm_eq_abs, abs_of_pos hi] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hi.le)
  have hdist : Tendsto (fun i => sphericalDist (x i) p) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul ht (a := |C₀|))
    · exact Eventually.of_forall fun _ => sphericalDist_nonneg _ _
    · exact hnear
  have hxlim : Tendsto x l (𝓝 p) := by
    obtain ⟨m, hm, hd, _⟩ := sphericalMetric
    have h := (@tendsto_iff_dist_tendsto_zero S ℕ m.toPseudoMetricSpace x l p).mpr (by
      simpa only [hd] using hdist)
    change Tendsto x l (@nhds S m.toUniformSpace.toTopologicalSpace p) at h
    rwa [hm] at h
  let a₀ := sphereCoordinate c p
  let aᵢ : ℕ → ℂ := fun i => sphereCoordinate c (x i)
  have halim : Tendsto aᵢ l (𝓝 a₀) := (coordinate_continuousAt c p hL.1).tendsto.comp hxlim
  let B := ‖a₀‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : ∀ᶠ i in l, ‖aᵢ i‖ ≤ B :=
    (halim.norm.eventually (gt_mem_nhds (show ‖a₀‖ < B by dsimp [B]; linarith))).mono fun _ h => h.le
  have hbounded : ∀ᵐ y ∂sphericalArea, ‖μ y‖ ≤ 1 := by
    have hN : ∀ᵐ y ∂sphericalArea, ‖μ y‖ = 0 ∨ ‖μ y‖ = 1 := by
      simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hμ
    filter_upwards [hN] with y hy
    rcases hy with hy | hy <;> simp [hy]
  let v : ℂ → ℂ := sphereCoefficientIn c μ
  have hv : Measurable v := coordinate_coefficient_measurable c μ
  have hvloc : LocallyIntegrable v volume :=
    (memLp_top_of_bound (μ := (volume : Measure ℂ)) hv.aestronglyMeasurable 1
      (coordinate_coefficient_bound c μ hbounded)).locallyIntegrable (by simp)
  let P (i : ℕ) := A c u (x i) (t i)
  let b (i : ℕ) : ℂ := (u : ℂ) * (t i : ℂ)
  let g (i : ℕ) := rotationCoordinate (aᵢ i) (b i)
  let D (i : ℕ) := rotationDenom (aᵢ i) (b i)
  let f : ℂ → ℝ := fun w => ‖v w - a‖
  have hf : Measurable f := (hv.sub measurable_const).norm
  have hfn (w : ℂ) : 0 ≤ f w := norm_nonneg _
  refine ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, ?_⟩
  intro K hK _
  have hKm := hK.measurableSet
  have hKfin : (volume : Measure ℂ) K ≠ ∞ := hK.measure_lt_top.ne
  let M := (volume : Measure ℂ).real K
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨R, hR, hRsub⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hRnorm (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ R := by
    have := mem_ball.mp (hRsub hz)
    simpa only [dist_zero_right] using this.le
  let C := (1 + B ^ 2) * (|C₀| + 2 * R) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let W (i : ℕ) := disk a₀ (C * t i)
  have hWint (i : ℕ) : IntegrableOn f (W i) planeArea :=
    by
      have hk := isCompact_closedBall a₀ (C * t i)
      have hfK : IntegrableOn f (closedBall a₀ (C * t i)) volume :=
        ((hvloc.integrableOn_isCompact hk).sub
          (integrableOn_const (C := a) hk.measure_lt_top.ne)).norm
      exact hfK.mono_set ball_subset_closedBall
  let U := star (u : ℂ) / (u : ℂ)
  have hU : derivativePhase u 1 = U := by simp [derivativePhase, U]
  have hDnear {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ z ∈ K, ‖D i z - 1‖ < 1 / 2 ∧
        ‖derivativePhase u (D i z) - U‖ < ε := by
    let H : (ℂ × ℝ) × ℂ → ℂ :=
      fun q => rotationDenom q.1.1 ((u : ℂ) * (q.1.2 : ℂ)) q.2
    have hH : Continuous H := by unfold H rotationDenom; fun_prop
    have hH₀ (z : ℂ) : H ((a₀, 0), z) = 1 := by simp [H, rotationDenom]
    refine (halim.prodMk_nhds ht).eventually (p := fun q : ℂ × ℝ => ∀ z ∈ K,
      ‖H (q, z) - 1‖ < 1 / 2 ∧ ‖derivativePhase u (H (q, z)) - U‖ < ε) ?_
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    have hT : Tendsto H (𝓝 ((a₀, (0 : ℝ)), z)) (𝓝 1) :=
      by simpa only [hH₀] using (hH.continuousAt (x := ((a₀, (0 : ℝ)), z))).tendsto
    have hT' := (derivativePhase_continuousAt u).tendsto.comp hT
    rw [hU] at hT'
    exact ((Metric.tendsto_nhds.mp hT (1 / 2) (by norm_num)).and
      (Metric.tendsto_nhds.mp hT' _ hε)).mono fun q hq => by
        rcases q with ⟨q, w⟩
        simpa only [dist_eq_norm, Function.comp_apply] using hq
  have hDen (i : ℕ) {z : ℂ} (hz : ‖D i z - 1‖ < 1 / 2) :
      (1 / 2 : ℝ) ≤ ‖D i z‖ ∧ ‖D i z‖ ≤ 2 := by
    have h₁ := norm_sub_norm_le (D i z) (1 : ℂ)
    have h₂ := norm_sub_norm_le (1 : ℂ) (D i z)
    rw [norm_sub_rev (1 : ℂ) (D i z), norm_one] at h₂
    rw [norm_one] at h₁
    constructor <;> linarith
  have hpull {i : ℕ} (hi : 0 < t i) (hD : ∀ z ∈ K, D i z ≠ 0) :
      planeSphereBeltramiPull (P i) μ =ᵐ[planeArea.restrict K] fun z =>
        v (g i z) * derivativePhase u (D i z) :=
    (coordinate_pullback_ae c u (x i) hi μ hKm hD).trans <|
      (ae_restrict_mem hKm).mono fun z hz => rotation_derivative_phase u hi (hD z hz)
  have hintG {i : ℕ} (hi : 0 < t i) (hxi : x i ∈ (sphereCoordinate c).source)
      (hD : ∀ z ∈ K, D i z ≠ 0) : IntegrableOn (v ∘ g i) K planeArea := by
    apply Measure.integrableOn_of_bounded hKfin
    · exact (hv.comp (by unfold g rotationCoordinate rotationDenom; fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hKm,
        ae_restrict_of_ae (physical_preimage_ae c u hxi hi hbounded)] with z hz hbound
      exact (coordinate_coefficient_le c μ (g i z)).trans
        ((congrArg (fun q => ‖μ q‖) (physicalChart_eq_coordinate c u (x i) (t i) (hD z hz))).ge.trans
          hbound)
  have hPhaseBound (d : ℂ) : ‖derivativePhase u d‖ ≤ 1 := by
    simpa only [derivativePhase, CoefficientSpec.beltramiPullValue, one_mul, norm_one] using
      beltrami_norm_le ((u : ℂ) / d ^ 2) (1 : ℂ)
  have hintP {i : ℕ} (hi : 0 < t i) (hxi : x i ∈ (sphereCoordinate c).source)
      (hD : ∀ z ∈ K, D i z ≠ 0) :
      IntegrableOn (planeSphereBeltramiPull (P i) μ) K planeArea := by
    apply Integrable.congr _ (hpull hi hD).symm
    have hm : Measurable fun z => derivativePhase u (D i z) := by
      have hd : Measurable fun z => (u : ℂ) / (D i z) ^ 2 :=
        measurable_const.div (by unfold D rotationDenom; fun_prop)
      exact (Complex.continuous_conj.measurable.comp hd).div hd
    refine Integrable.mono (hintG hi hxi hD) ((hintG hi hxi hD).1.mul hm.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hPhaseBound _)
  have hconst : IntegrableOn (fun _ : ℂ => a * U) K planeArea := integrableOn_const hKfin
  refine ⟨hconst, ?_, ?_⟩
  · filter_upwards [htpos, hx, hDnear zero_lt_one] with i hi hxi hden
    exact hintP hi hxi fun z hz => norm_ne_zero_iff.mp (by linarith [(hDen i (hden z hz).1).1])
  have hosc : Tendsto (fun i => 16 * ((∫ w in W i, f w ∂planeArea) / (t i) ^ 2)) l (𝓝 0) := by
    have h := coordinate_lebesgue_scale hL ht htpos hC
    simpa only [mul_zero] using tendsto_const_nhds.mul h (a := (16 : ℝ))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [htpos, hx, hnear, hAB, hDnear hη,
    hosc.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with i hi hxi hclose hab hden hosc'
  have hDn (z : ℂ) (hz : z ∈ K) : D i z ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [(hDen i (hden z hz).1).1])
  have hgeom : g i '' K ⊆ W i := by
    rintro _ ⟨z, hz, rfl⟩
    have hmove := rotation_image_estimate u hi hB.le hR.le hab (hRnorm z hz) (hDen i (hden z hz).1).1
    have hcen := coordinate_dist_le c hxi hL.1 hB.le hab (by dsimp [B, a₀]; linarith)
    have hcen' := hcen.trans (mul_le_mul_of_nonneg_left hclose (by positivity : 0 ≤ 1 + B ^ 2))
    change dist (g i z) a₀ < C * t i
    exact (dist_triangle (g i z) (aᵢ i) a₀).trans_lt
      (lt_of_le_of_lt (add_le_add hmove hcen') (by dsimp [C]; nlinarith))
  have hfg : IntegrableOn (f ∘ g i) K planeArea := ((hintG hi hxi hDn).sub
    (integrableOn_const (C := a) hKfin)).norm
  have hg : Measurable (g i) := by unfold g rotationCoordinate rotationDenom; fun_prop
  have hdiff (z : ℂ) (hz : z ∈ K) : DifferentiableAt ℂ (g i) z :=
    (rotationCoordinate_derivative (hDn z hz)).differentiableAt
  have hinj : InjOn (g i) K := by
    intro z hz w hw hzw
    apply physicalChart_injective c u (x i) (t i) hi
    change A c u (x i) (t i) z = A c u (x i) (t i) w
    rw [physicalChart_eq_coordinate c u (x i) (t i) (hDn z hz),
      physicalChart_eq_coordinate c u (x i) (t i) (hDn w hw)]
    exact congrArg (sphereCoordinate c).symm hzw
  have hjac (z : ℂ) (hz : z ∈ K) : (t i / 4) ^ 2 ≤ ‖deriv (g i) z‖ ^ 2 := by
    change (t i / 4)^2 ≤ ‖deriv (rotationCoordinate (aᵢ i) ((u : ℂ) * (t i : ℂ))) z‖ ^ 2
    rw [rotationCoordinate_derivative_norm u hi (hDn z hz)]
    have hnorm := (hDen i (hden z hz).1).2
    have hdenpos : 0 < ‖D i z‖ := norm_pos_iff.mpr (hDn z hz)
    have hj : t i / 4 ≤ t i * (1 + ‖aᵢ i‖ ^ 2) / ‖D i z‖ ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hdenpos)).mpr
      calc
        (t i / 4) * ‖D i z‖ ^ 2 ≤ t i / 4 * 2 ^ 2 := by gcongr
        _ = t i := by ring
        _ ≤ _ := le_mul_of_one_le_right hi.le (le_add_of_nonneg_right (sq_nonneg _))
    gcongr
  have hmass := plane_integral_rescaled hg hf hfn hKm hinj hgeom hdiff
    (sq_pos_of_pos (show 0 < t i / 4 by positivity)) hjac hfg (hWint i)
  have hmass' : (∫ z in K, f (g i z) ∂planeArea) ≤
      16 * ((∫ w in W i, f w ∂planeArea) / (t i) ^ 2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hi)).mpr
    nlinarith [hmass]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have herr : ∀ᵐ z ∂planeArea.restrict K,
      ‖planeSphereBeltramiPull (P i) μ z - a * U‖ ≤ f (g i z) + η := by
    filter_upwards [hpull hi hDn, ae_restrict_mem hKm] with z hz hzk
    rw [hz]
    have heq : v (g i z) * derivativePhase u (D i z) - a * U =
        (v (g i z) - a) * derivativePhase u (D i z) +
        a * (derivativePhase u (D i z) - U) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hPhaseBound _)
    · rw [norm_mul, ha, one_mul]
      exact (hden z hzk).2.le
  have hpI := ((hintP hi hxi hDn).sub hconst).norm
  have hηI : IntegrableOn (fun _ : ℂ => η) K planeArea := integrableOn_const hKfin
  calc
    (∫ z in K, ‖planeSphereBeltramiPull (P i) μ z - a * U‖ ∂planeArea)
        ≤ ∫ z in K, f (g i z) + η ∂planeArea :=
      integral_mono_ae hpI (hfg.add hηI) herr
    _ = (∫ z in K, f (g i z) ∂planeArea) + M * η := by
      have hfg' : IntegrableOn (fun z => f (g i z)) K planeArea := hfg
      rw [integral_add hfg' hηI, setIntegral_const, smul_eq_mul]
      rfl
    _ < ε := by
      have hm : M * η ≤ ε / 2 := by
        dsimp [η]
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity : 0 < 2 * (M + 1))).mpr (by nlinarith)
      linarith [hmass'.trans_lt hosc']

end YeChenII
