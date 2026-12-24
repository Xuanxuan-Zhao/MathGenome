import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClNojump
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import Mathlib.MeasureTheory.Measure.OpenPos

open Set Filter MeasureTheory Function
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology ENNReal

noncomputable section

namespace YeChenII

open ClNojumpSpec (invariantQuadraticMeasure_type annulusSubband_entry_null_type
  annulusQuadratic_noJump_type)
open ClRotationSpec (roundAnnulus)
open private cyclePhase cyclePhase_norm cycle_forward cycle_fatou sphere_subset_annulus
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
open private fatouComponent_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
open private rat_continuous stored_coefficient rat_nonconstant_component
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
open private sphere_coordinate_target from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
open private chart_continuous chart_open_preimage chart_open
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

abbrev annulusCurveUnion : ClNojumpSpec.annulusCurveUnion_type := ClNojumpSpec.annulusCurveUnion
abbrev annulusSubband : ClNojumpSpec.annulusSubband_type := ClNojumpSpec.annulusSubband

theorem invariantQuadraticMeasure : invariantQuadraticMeasure_type := by
  intro d f q ff hq hfin hinv
  let μ := sphereQuadraticMeasure q
  have hμ : IsFiniteMeasure μ := ⟨hfin⟩
  have he : ClQuadSpec.sphereQuadraticMeasure (ClQuadSpec.sphereQuadraticPush f.val q ff) = μ := by
    dsimp only [μ, sphereQuadraticMeasure, ClQuadSpec.sphereQuadraticMeasure,
      ClQuadSpec.quadraticMeasure, ClQuadSpec.sphereDifferentialDomain, preimage_univ]
    congr 1
    apply withDensity_congr_ae
    rw [Measure.restrict_univ]
    exact hinv.mono fun _ hz => congrArg (fun v : ℂ => (‖v‖₊ : ℝ≥0∞)) hz
  have hle := sphereQuadraticPush_measure_le f q ff hq hfin
  rw [he] at hle
  exact (Measure.eq_of_le_of_measure_univ_eq hle
    (by rw [Measure.map_apply (rat_continuous f).measurable MeasurableSet.univ, preimage_univ])).symm

private theorem spherePlane_continuousOn {V : Set S} {g : S → ℂ}
    (hg : DiskSpec.SpherePlaneHolomorphicOn V g) : ContinuousOn g V :=
  OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr
    (fun x hx => (hg.2 x hx).1.continuousWithinAt)

private theorem roundAnnulus_open (a b : ℝ) : IsOpen (roundAnnulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem chart_image_open {A : Set ℂ} {V : Set S} {F : ℂ → S} {H : S → ℂ}
    (hV : IsOpen V) (hH : ContinuousOn H V) (hF : MapsTo F A V)
    (hi : InvOn H F A V) {B : Set ℂ} (hB : IsOpen B) (hBA : B ⊆ A) :
    IsOpen (F '' B) := by
  have he : F '' B = V ∩ H ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hF (hBA hz), show H (F z) ∈ B by rwa [hi.1 (hBA hz)]⟩
    · rintro ⟨hx, hxB⟩
      exact ⟨H x, hxB, hi.2 hx⟩
  rw [he]
  exact hH.isOpen_inter_preimage hV hB

private theorem subband_open {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ rotation)
    {a b : ℝ} (ha : r < a) (hb : b < R) :
    IsOpen (annulusSubband m f φ a b) := by
  obtain ⟨x, hx, hU⟩ := h.1.1
  have hxU : x ∈ U := hU ▸ mem_connectedComponentIn hx
  apply isOpen_iUnion
  intro j
  obtain ⟨hV, _, hH, hF, _, hi, _⟩ := (annulusCycle_conformal h).2 j
  exact chart_image_open (hV x hxU ▸ fatouComponent_open f _) (spherePlane_continuousOn hH) hF hi
    (roundAnnulus_open a b)
    (fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩)

private theorem subband_mapsTo {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ rotation)
    {a b : ℝ} (ha : r < a) (hb : b < R) :
    MapsTo f.val (annulusSubband m f φ a b) (annulusSubband m f φ a b) := by
  intro p hp
  obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hp
  rw [cycle_forward h j (show z ∈ roundAnnulus r R from ⟨ha.trans hz.1, hz.2.trans hb⟩)]
  refine mem_iUnion.mpr ⟨annulusCycleNext j, cyclePhase j rotation * z, ?_, rfl⟩
  change a < ‖cyclePhase j rotation * z‖ ∧ ‖cyclePhase j rotation * z‖ < b
  rwa [norm_mul, cyclePhase_norm j h.2.2.2.2.2.2.2.2.1, one_mul]

theorem annulusSubband_entry_null : annulusSubband_entry_null_type := by
  intro d m f U r R φ ψ rotation h a b ha _ hb μ hfin hμ
  let W := annulusSubband m f φ a b
  have hW : MeasurableSet W := (subband_open h ha hb).measurableSet
  have hmaps := subband_mapsTo h ha hb
  have hf : Measurable f.val := (rat_continuous f).measurable
  have hn : ∀ n : ℕ, μ (ratIterate f n ⁻¹' W) = μ W := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change μ ((f.val^[n + 1]) ⁻¹' W) = μ W
      rw [iterate_succ, preimage_comp, ← Measure.map_apply hf (hf.iterate n hW), hμ]
      exact ih
  change μ ((⋃ n : ℕ, ratIterate f n ⁻¹' W) \ W) = 0
  rw [iUnion_sdiff]
  apply measure_iUnion_null
  intro n
  have hsub : W ⊆ ratIterate f n ⁻¹' W := hmaps.iterate n
  rw [measure_sdiff hsub hW.nullMeasurableSet
    ((measure_mono (subset_univ W)).trans_lt hfin).ne, hn, tsub_self]

private theorem coordinate_inv_continuous (c : SphereCoordinate) :
    Continuous (sphereCoordinate c).symm := by
  cases c
  · exact D12Complex.continuous_sphereFinite
  · exact D12Complex.continuous_infinityParametrization

private theorem chart_coefficient_zero_iff (q : SphereQuadraticDifferential (univ : Set S))
    (c : SphereCoordinate) (z : ℂ) :
    sphereDifferentialIn c q z = 0 ↔
      q.coefficient ⟨(sphereCoordinate c).symm z, mem_univ _⟩ = 0 := by
  classical
  cases c
  · simp [sphereDifferentialIn, ClQuadSpec.sphereDifferentialIn]
  · by_cases hz : z = 0 <;>
      simp [sphereDifferentialIn, ClQuadSpec.sphereDifferentialIn, hz, mul_eq_zero]

private theorem chart_restrict_eq {D : Set S} (q : SphereQuadraticDifferential (univ : Set S))
    (c : SphereCoordinate) :
    EqOn (sphereDifferentialIn c (sphereDifferentialRestrict q (subset_univ D)))
      (sphereDifferentialIn c q) (sphereDifferentialDomain c D) := by
  classical
  intro z hz
  change (sphereCoordinate c).symm z ∈ D at hz
  cases c <;>
    first | change sphereFinite z ∈ D at hz | change D12Complex.infinityParametrization z ∈ D at hz
  all_goals simp [sphereDifferentialIn, ClQuadSpec.sphereDifferentialIn, hz,
    sphereDifferentialRestrict, ClQuadSpec.sphereDifferentialRestrict]

private theorem chart_analytic {D : Set S} (q : SphereQuadraticDifferential (univ : Set S))
    (hq : sphereQuadraticHolomorphic (sphereDifferentialRestrict q (subset_univ D)))
    (c : SphereCoordinate) :
    AnalyticOnNhd ℂ (sphereDifferentialIn c q) (sphereDifferentialDomain c D) := by
  have ho := (hq c).1
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ho.mem_nhds hz] with w hw
  exact ((hq c).2 w hw).congr_of_eventuallyEq
    (Filter.mem_of_superset (ho.mem_nhds hw) (chart_restrict_eq (D := D) q c).symm)

private theorem stored_chart_source (p : S) :
    p ∈ (sphereCoordinate (sphereDifferentialChart p)).source := by
  classical
  rcases D12Complex.sphere_eq_infty_or_finite p with hp | ⟨z, hp⟩
  · subst p
    simp [sphereDifferentialChart, ClQuadSpec.sphereDifferentialChart, sphereCoordinate,
      D12Complex.infinityChart, D12Complex.sphereInfty, D12Complex.sphereFinite]
  · subst p
    change sphereFinite z ∈ (sphereCoordinate (sphereDifferentialChart (sphereFinite z))).source
    rw [show sphereDifferentialChart (sphereFinite z) = .finite by
      have hn : sphereFinite z ≠ DiskSpec.sphereInfty := OnePoint.coe_ne_infty z
      simp [sphereDifferentialChart, ClQuadSpec.sphereDifferentialChart, hn]]
    exact OnePoint.coe_ne_infty z

private theorem quadratic_zero_on_open {D B : Set S}
    (q : SphereQuadraticDifferential (univ : Set S))
    (hq : sphereQuadraticHolomorphic (sphereDifferentialRestrict q (subset_univ D)))
    (hB : IsOpen B) (hBD : B ⊆ D) (hzero : sphereQuadraticMeasure q B = 0) :
    EqOn (fun p : S => q.coefficient ⟨p, mem_univ p⟩) 0 B := by
  intro p hp
  let c := sphereDifferentialChart p
  let g := sphereDifferentialIn c q
  let E := sphereDifferentialDomain c B
  have hc := stored_chart_source p
  have hE : IsOpen E := hB.preimage (coordinate_inv_continuous c)
  have hgc : ContinuousOn g E := (chart_analytic q hq c).continuousOn.mono
    (fun _ hz => hBD hz)
  have hvol : (planeArea.withDensity fun z => (‖g z‖₊ : ℝ≥0∞)) E = 0 := by
    have he := congrArg (fun ν : Measure S => ν B)
      (sphereQuadraticMeasure_in_chart q c MeasurableSet.univ)
    rw [Measure.map_apply (coordinate_inv_continuous c).measurable hB.measurableSet,
      Measure.restrict_apply hB.measurableSet] at he
    simp only [ClQuadSpec.quadraticMeasure, ClQuadSpec.sphereDifferentialDomain,
      preimage_univ, Measure.restrict_univ] at he
    change (planeArea.withDensity fun z => (‖g z‖₊ : ℝ≥0∞)) E =
      sphereQuadraticMeasure q (B ∩ (sphereCoordinate c).source) at he
    rw [he]
    exact measure_mono_null inter_subset_left hzero
  have hae : g =ᵐ[planeArea.restrict E] 0 := by
    rw [withDensity_apply _ hE.measurableSet,
      lintegral_eq_zero_iff' (hgc.aemeasurable hE.measurableSet).nnnorm.coe_nnreal_ennreal] at hvol
    filter_upwards [hvol] with z hz
    simpa using hz
  let : Measure.IsOpenPosMeasure planeArea :=
    inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure ℂ))
  have he := Measure.eqOn_open_of_ae_eq hae hE hgc continuous_const.continuousOn
  have hpp : sphereCoordinate c p ∈ E := by
    change (sphereCoordinate c).symm (sphereCoordinate c p) ∈ B
    rwa [(sphereCoordinate c).left_inv hc]
  exact (stored_coefficient q ⟨p, mem_univ p⟩).symm.trans (he hpp)

private theorem quadratic_identity {D B T : Set S}
    (q : SphereQuadraticDifferential (univ : Set S))
    (hq : sphereQuadraticHolomorphic (sphereDifferentialRestrict q (subset_univ D)))
    (hB : IsOpen B) (hBD : B ⊆ D) (hconn : IsPreconnected B)
    (hT : IsOpen T) (hTB : T ⊆ B) (hne : T.Nonempty)
    (hz : EqOn (fun p : S => q.coefficient ⟨p, mem_univ p⟩) 0 T) :
    EqOn (fun p : S => q.coefficient ⟨p, mem_univ p⟩) 0 B := by
  let a := fun p : S => q.coefficient ⟨p, mem_univ p⟩
  let G := {p | ∀ᶠ y in 𝓝 p, a y = 0}
  have hGo : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hGcl : B ∩ closure G ⊆ G := by
    rintro p ⟨hp, hpG⟩
    let c := sphereDifferentialChart p
    let z := sphereCoordinate c p
    let g := sphereDifferentialIn c q
    have hc := stored_chart_source p
    have hpinv : (sphereCoordinate c).symm z = p := (sphereCoordinate c).left_inv hc
    have ho : IsOpen (sphereDifferentialDomain c B) := hB.preimage (coordinate_inv_continuous c)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho z (by
      change (sphereCoordinate c).symm z ∈ B
      rwa [hpinv])
    let O := (sphereCoordinate c).source ∩ sphereCoordinate c ⁻¹' Metric.ball z ε
    have hO : IsOpen O := chart_open_preimage (M := .sphere) c Metric.isOpen_ball
    have hpO : p ∈ O := ⟨hc, Metric.mem_ball_self hε⟩
    obtain ⟨y, hyO, hyG⟩ := mem_closure_iff.mp hpG O hO hpO
    have hyn : ∀ᶠ w in 𝓝 (sphereCoordinate c y), a ((sphereCoordinate c).symm w) = 0 := by
      have h := (coordinate_inv_continuous c).continuousAt (x := sphereCoordinate c y)
      have ht := h.tendsto
      rw [(sphereCoordinate c).left_inv hyO.1] at ht
      exact ht.eventually hyG
    have hgz : ∀ᶠ w in 𝓝 (sphereCoordinate c y), g w = 0 :=
      hyn.mono fun w hw => (chart_coefficient_zero_iff q c w).mpr hw
    have hgA : AnalyticOnNhd ℂ g (Metric.ball z ε) :=
      (chart_analytic q hq c).mono (fun w hw => hBD (hball hw))
    have hg0 := hgA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z ε).isPreconnected hyO.2 hgz
    filter_upwards [hO.mem_nhds hpO] with y hy
    have he := (chart_coefficient_zero_iff q c (sphereCoordinate c y)).mp (hg0 hy.2)
    change a ((sphereCoordinate c).symm (sphereCoordinate c y)) = 0 at he
    rwa [(sphereCoordinate c).left_inv hy.1] at he
  have hTG : T ⊆ G := fun p hp => Filter.mem_of_superset (hT.mem_nhds hp) hz
  obtain ⟨p, hp⟩ := hne
  have hBG := hconn.subset_of_closure_inter_subset hGo ⟨p, hTB hp, hTG hp⟩
    (fun _ h => hGcl ⟨h.2, h.1⟩)
  intro x hx
  have he : ∀ᶠ y in 𝓝 x, a y = 0 := hBG hx
  change a x = 0
  exact mem_of_mem_nhds (s := {y | a y = 0}) he

private theorem subband_closure_subset_fatou {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ rotation)
    {a b : ℝ} (ha : r < a) (hb : b < R) :
    closure (annulusSubband m f φ a b) ⊆ DynSpec.fatouSet f := by
  let F := annulusCycleChart (m := m) f φ
  let V := annulusCycleDomain (m := m) f φ r R
  let K := Metric.closedBall (0 : ℂ) b ∩ (Metric.ball 0 a)ᶜ
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
  have hKA : K ⊆ roundAnnulus r R := by
    rintro z ⟨hz, hz'⟩
    exact ⟨ha.trans_le (le_of_not_gt (fun he => hz' (by simpa [Metric.mem_ball, dist_zero_right] using he))),
      (show ‖z‖ ≤ b by simpa [Metric.mem_closedBall, dist_zero_right] using hz).trans_lt hb⟩
  have hsub : roundAnnulus a b ⊆ K := by
    intro z hz
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.le,
      fun hy => hz.1.not_gt (by simpa [Metric.mem_ball, dist_zero_right] using hy)⟩
  obtain ⟨p, hp, hU⟩ := h.1.1
  have hpU : p ∈ U := hU ▸ mem_connectedComponentIn hp
  have hclosed : IsClosed (⋃ j, F j '' K) :=
    isClosed_iUnion_of_finite fun j =>
      (hK.image_of_continuousOn (fun z hz =>
        (((annulusCycle_conformal h).2 j).2.1.2 z (hKA hz)).1.continuousWithinAt)).isClosed
  refine (closure_minimal (iUnion_mono fun j => image_mono hsub) hclosed).trans ?_
  refine iUnion_subset fun j => (image_mono hKA).trans ?_
  change ClAnnulusdefsSpec.annulusCycleDomain f φ r R j ⊆ _
  rw [(cycle_fatou h hpU j).2]
  exact connectedComponentIn_subset _ _

private theorem subband_nonempty {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ rotation)
    {a b : ℝ} (ha : r < a) (hab : a < b) : (annulusSubband m f φ a b).Nonempty := by
  let j : Fin m := ⟨0, h.1.2.1⟩
  let t := (a + b) / 2
  have ht : 0 ≤ t := by have := h.2.1; dsimp [t]; linarith
  refine ⟨annulusCycleChart f φ j (t : ℂ), mem_iUnion.mpr ⟨j, t, ?_, rfl⟩⟩
  change a < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < b
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  dsimp [t]
  constructor <;> linarith

private theorem curve_union_closed_null {d m : ℕ} {f : Rat d} {U : Set S}
    {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ rotation)
    (hs : IsAnnulusContourRadius f m φ r R s) :
    IsClosed (annulusCurveUnion m f φ s) ∧
      planeArea (sphereFinite ⁻¹' annulusCurveUnion m f φ s) = 0 := by
  let Γ := annulusCurveUnion m f φ s
  let F := annulusCycleChart (m := m) f φ
  let C := fun j => annulusCircle (F j) s
  have hgeom := (annulusContours_geometry h hs).2
  have hclosed : IsClosed Γ := isClosed_iUnion_of_finite fun j =>
    ((isCompact_sphere (0 : ℂ) s).image_of_continuousOn (hgeom j).1).isClosed
  have hnull : sphericalArea Γ =
      0 := measure_iUnion_null fun j => (hgeom j).2.2.2.1
  let g := fun z : ℂ => ENNReal.ofReal ((DiskSpec.sphericalDensity z) ^ 2)
  have hg : Measurable g := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    unfold DiskSpec.sphericalDensity
    exact ((continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun z : ℂ => ne_of_gt (show (0 : ℝ) < 1 + ‖z‖ ^ 2 by positivity))).pow 2
  have hm := D12Complex.continuous_sphereFinite.measurable
  change Measure.map sphereFinite (planeArea.withDensity g) Γ = 0 at hnull
  rw [Measure.map_apply hm hclosed.measurableSet, withDensity_apply_eq_zero hg] at hnull
  refine ⟨hclosed, measure_mono_null ?_ hnull⟩
  intro z hz
  exact ⟨show g z ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr (by
    dsimp [g, DiskSpec.sphericalDensity]
    positivity)), hz⟩

theorem annulusQuadratic_aeInvariant : ClNojumpSpec.annulusQuadratic_aeInvariant_type := by
  intro d m f U r R s φ ψ rotation h hs q ff hpoint
  let C := f.val '' DegreeDefsSpec.criticalSet univ f.val
  have hC : C.Countable := by
    have he : DegreeDefsSpec.criticalSet univ f.val =
        GermSpec.criticalPoints (M := .sphere) (N := .sphere) univ f.val := by
      ext x
      simp only [DegreeDefsSpec.criticalSet, GermSpec.criticalPoints, mem_ofPred_eq,
        Germs.sphere_degree, show DegreeDefsSpec.localDegree = localDegree from rfl]
    change (f.val '' DegreeDefsSpec.criticalSet univ f.val).Countable
    rw [he]
    exact (Germs.discrete_critical (M := .sphere) (N := .sphere)
      (rat_holomorphic f) (rat_nonconstant_component f)).2.image _
  have h₁ : ∀ᵐ z ∂planeArea, sphereFinite z ∉ annulusCurveUnion m f φ s := by
    rw [ae_iff]
    simp only [not_not]
    change planeArea (sphereFinite ⁻¹' annulusCurveUnion m f φ s) = 0
    exact (curve_union_closed_null h hs).2
  have h₂ : ∀ᵐ z ∂planeArea, sphereFinite z ∉ C :=
    (hC.preimage D12Complex.sphereFinite_injective).ae_notMem (volume : Measure ℂ)
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  simpa [ClQuadSpec.sphereDifferentialIn] using
    hpoint ⟨sphereFinite z, mem_univ _⟩ hz₁ hz₂

private theorem coefficient_aemeasurable {D : Set S}
    (q : SphereQuadraticDifferential (univ : Set S))
    (hq : sphereQuadraticHolomorphic (sphereDifferentialRestrict q (subset_univ D)))
    (hD : IsOpen D) (hnull : planeArea (sphereFinite ⁻¹' Dᶜ) = 0) :
    AEMeasurable (sphereDifferentialIn .finite q) planeArea := by
  let E := sphereDifferentialDomain .finite D
  have hE : IsOpen E := hD.preimage (coordinate_inv_continuous .finite)
  have he : planeArea.restrict E = planeArea := Measure.restrict_eq_self_of_ae_mem
    (by rwa [ae_iff])
  rw [← he]
  exact (chart_analytic q hq .finite).continuousOn.aemeasurable hE.measurableSet

private theorem quadratic_zero_on_julia_component {d m : ℕ} {f : Rat d} {U : Set S}
    {r R : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ}
    (hd : 2 ≤ d) (h : IsRotationAnnulusChart f U m r R φ ψ rotation)
    {D : Set S} (hD : IsOpen D)
    (q : SphereQuadraticDifferential (univ : Set S))
    (hq : sphereQuadraticHolomorphic (sphereDifferentialRestrict q (subset_univ D)))
    (hfin : sphereQuadraticMeasure q univ < ⊤)
    (hinv : Measure.map f.val (sphereQuadraticMeasure q) = sphereQuadraticMeasure q)
    (p : S) (hpJ : (connectedComponentIn D p ∩ DynSpec.juliaSet f).Nonempty) :
    EqOn (fun x : S => q.coefficient ⟨x, mem_univ x⟩) 0 (connectedComponentIn D p) := by
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  let B := connectedComponentIn D p
  let a := (2 * r + R) / 3
  let b := (r + 2 * R) / 3
  let W := annulusSubband m f φ a b
  have hrr := h.2.2.1
  have ha : r < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : b < R := by dsimp [b]; linarith
  have hW := subband_open h ha hb
  have hBW : IsOpen (B \ closure W) := hD.connectedComponentIn.sdiff isClosed_closure
  have hBJ : ((B \ closure W) ∩ DynSpec.juliaSet f).Nonempty := by
    obtain ⟨x, hx, hxJ⟩ := hpJ
    exact ⟨x, ⟨hx, fun hxW => hxJ (subband_closure_subset_fatou h ha hb hxW)⟩, hxJ⟩
  obtain ⟨n, y, ⟨x, hx, rfl⟩, hy⟩ :=
    juliaSet_iterate_hits f hd hBW hBJ hW (subband_nonempty h ha hab)
  let T := (B \ closure W) ∩ ratIterate f n ⁻¹' W
  have hT : IsOpen T := hBW.inter (hW.preimage ((rat_continuous f).iterate n))
  have hnull : sphereQuadraticMeasure q T = 0 := by
    apply measure_mono_null _ (annulusSubband_entry_null h ha hab hb _ hfin hinv)
    exact fun z hz => ⟨mem_iUnion.mpr ⟨n, hz.2⟩, fun hzW => hz.1.2 (subset_closure hzW)⟩
  have hBD : B ⊆ D := connectedComponentIn_subset D p
  have hTB : T ⊆ B := fun _ hz => hz.1.1
  exact quadratic_identity q hq hD.connectedComponentIn hBD
    isPreconnected_connectedComponentIn hT hTB ⟨x, hx, hy⟩
    (quadratic_zero_on_open q hq hT (hTB.trans hBD) hnull)

private theorem radial_norm (u : ℂ) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]

private theorem radial_direction {z : ℂ} (hz : 0 < ‖z‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z‖ • u = z := by
  refine ⟨‖z‖⁻¹ • z, ?_, smul_inv_smul₀ hz.ne' z⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hz.le),
    inv_mul_cancel₀ hz.ne']

/-- The radial arc has a cluster point on the Fatou boundary even when its
inner endpoint in the parameter plane is zero. -/
private theorem radial_component_hits_julia {d m : ℕ} {f : Rat d} {U : Set S}
    {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {rotation : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ rotation)
    (hs : IsAnnulusContourRadius f m φ r R s) (j : Fin m)
    {a b e : ℝ} (ha : r ≤ a) (hb : b ≤ R)
    (hn : e = a ∨ e = b) (he : ¬ (r < e ∧ e < R))
    (havoid : s ≤ a ∨ b ≤ s) {z : ℂ} (hz : z ∈ roundAnnulus a b) :
    let F := annulusCycleChart (m := m) f φ j
    let Γ := annulusCurveUnion m f φ s
    F z ∈ Γᶜ ∧ (connectedComponentIn Γᶜ (F z) ∩ DynSpec.juliaSet f).Nonempty := by
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  let F := annulusCycleChart (m := m) f φ
  let V := annulusCycleDomain (m := m) f φ r R
  let H := annulusCycleInverse (m := m) f φ r R
  let Γ := annulusCurveUnion m f φ s
  obtain ⟨p, hp, hU⟩ := h.1.1
  have hpU : p ∈ U := hU ▸ mem_connectedComponentIn hp
  obtain ⟨hdis, hconf⟩ := annulusCycle_conformal h
  obtain ⟨_, hF, hH, hmap, hmapH, hi, _⟩ := hconf j
  have hC (k : Fin m) : annulusCircle (F k) s ⊆ V k :=
    image_mono (sphere_subset_annulus hs.1 hs.2.1)
  have hvfat (k : Fin m) : V k ⊆ DynSpec.fatouSet f := by
    change ClAnnulusdefsSpec.annulusCycleDomain f φ r R k ⊆ _
    rw [(hconf k).1 p hpU]
    exact connectedComponentIn_subset _ _
  have hΓfat : Γ ⊆ DynSpec.fatouSet f :=
    iUnion_subset (fun k => (hC k).trans (hvfat k))
  have ha0 := h.2.1.trans ha
  have hz0 := ha0.trans_lt hz.1
  obtain ⟨u, hu, huz⟩ := radial_direction hz0
  let I := Ioo a b
  let P : ℝ → ℂ := fun t => t • u
  let K := (F j ∘ P) '' I
  have hP : Continuous P := continuous_id.smul continuous_const
  have hPA : MapsTo P I (roundAnnulus r R) := by
    intro t ht
    change r < ‖t • u‖ ∧ ‖t • u‖ < R
    rw [radial_norm u hu (ha0.trans ht.1.le)]
    exact ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  have hFcont : ContinuousOn (F j) (roundAnnulus r R) :=
    fun w hw => (hF.2 w hw).1.continuousWithinAt
  have hKcont : ContinuousOn (F j ∘ P) I := hFcont.comp hP.continuousOn hPA
  have hzK : F j z ∈ K := ⟨‖z‖, hz, congrArg (F j) huz⟩
  have hKV : K ⊆ V j := by
    rintro y ⟨t, ht, rfl⟩
    exact hmap (hPA ht)
  have hKg : K ⊆ Γᶜ := by
    rintro y ⟨t, ht, rfl⟩ hy
    obtain ⟨k, w, hw, heq⟩ := mem_iUnion.mp hy
    have hwA := sphere_subset_annulus hs.1 hs.2.1 hw
    have hk : k = j := by
      by_contra hne
      apply Set.disjoint_left.mp (hdis hne) (hC k ⟨w, hw, rfl⟩)
      change ClAnnulusdefsSpec.annulusCycleChart f φ k w ∈ _
      rw [heq]
      exact hmap (hPA ht)
    subst k
    have hwp := hi.1.injOn hwA (hPA ht) heq
    have ht_eq : t = s := by
      have hw' : ‖w‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      rw [hwp, show ‖P t‖ = t from radial_norm u hu (ha0.trans ht.1.le)] at hw'
      exact hw'
    rcases havoid with hleft | hright
    · exact (hleft.trans_lt ht.1).ne ht_eq.symm
    · exact (ht.2.trans_le hright).ne ht_eq
  have hKconn : IsPreconnected K := (convex_Ioo a b).isPreconnected.image _ hKcont
  have hKv : ∃ y ∈ closure K, y ∉ V j := by
    by_contra! hall
    have hcomp : IsCompact (H j '' closure K) :=
      isClosed_closure.isCompact.image_of_continuousOn ((spherePlane_continuousOn hH).mono hall)
    have hHincl : P '' I ⊆ H j '' closure K := by
      rintro w ⟨t, ht, rfl⟩
      exact ⟨F j (P t), subset_closure ⟨t, ht, rfl⟩, hi.1 (hPA ht)⟩
    have heI : e ∈ closure I := by
      rw [show I = Ioo a b from rfl, closure_Ioo (hz.1.trans hz.2).ne]
      rcases hn with rfl | rfl
      · exact ⟨le_rfl, (hz.1.trans hz.2).le⟩
      · exact ⟨(hz.1.trans hz.2).le, le_rfl⟩
    have heP := closure_minimal hHincl hcomp.isClosed
      (image_closure_subset_closure_image hP ⟨e, heI, rfl⟩)
    obtain ⟨y, hy, hyP⟩ := heP
    have heA : H j y ∈ roundAnnulus r R := hmapH (hall y hy)
    rw [hyP] at heA
    have he0 : 0 ≤ e := hn.elim (fun hh => hh ▸ ha0)
      (fun hh => hh ▸ ha0.trans (hz.1.trans hz.2).le)
    change r < ‖e • u‖ ∧ ‖e • u‖ < R at heA
    rw [radial_norm u hu he0] at heA
    exact he heA
  obtain ⟨y, hyK, hyV⟩ := hKv
  have hyJ : y ∈ DynSpec.juliaSet f := by
    intro hyF
    have hYo : IsOpen (DynSpec.fatouComponent f y) := fatouComponent_open f y
    obtain ⟨v, hvY, hvK⟩ := mem_closure_iff.mp hyK _ hYo (mem_connectedComponentIn hyF)
    have he₀ := connectedComponentIn_eq hvY
    have he₁ := connectedComponentIn_eq (show v ∈ DynSpec.fatouComponent f (ratIterate f j.val p)
      from (hconf j).1 p hpU ▸ hKV hvK)
    apply hyV
    change y ∈ ClAnnulusdefsSpec.annulusCycleDomain f φ r R j
    rw [(hconf j).1 p hpU]
    change y ∈ connectedComponentIn (DynSpec.fatouSet f) (ratIterate f j.val p)
    rw [he₁, ← he₀]
    exact mem_connectedComponentIn hyF
  have hyΓ : y ∈ Γᶜ := fun hy => hyJ (hΓfat hy)
  have hIns : IsPreconnected (insert y K) :=
    hKconn.subset_closure (subset_insert _ _) (insert_subset hyK subset_closure)
  exact ⟨hKg hzK, y, hIns.subset_connectedComponentIn (mem_insert_of_mem _ hzK)
    (insert_subset hyΓ hKg) (mem_insert _ _), hyJ⟩

private theorem radial_mem_closure_side {r R a b s : ℝ} {F : ℂ → S}
    (hF : PlaneSphereHolomorphicOn (roundAnnulus r R) F)
    (ha : r ≤ a) (hb : b ≤ R) (hr : 0 ≤ r) (hab : a < b)
    (hs : r < s ∧ s < R) (he : s = a ∨ s = b)
    {p : S} (hp : p ∈ annulusCircle F s) :
    p ∈ closure (F '' roundAnnulus a b) := by
  obtain ⟨w, hw, rfl⟩ := hp
  have hw' : ‖w‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  obtain ⟨u, hu, huw⟩ := radial_direction (show 0 < ‖w‖ by rw [hw']; exact hr.trans_lt hs.1)
  let P : ℝ → ℂ := fun t => t • u
  have hPs : P s = w := hw' ▸ huw
  have hPA : MapsTo P (Ioo a b) (roundAnnulus a b) := by
    intro t ht
    change a < ‖t • u‖ ∧ ‖t • u‖ < b
    rwa [radial_norm u hu (hr.trans (ha.trans ht.1.le))]
  have hwA : w ∈ roundAnnulus r R := sphere_subset_annulus hs.1 hs.2 hw
  have hcont : ContinuousAt (F ∘ P) s :=
    (hF.2 w hwA).1.comp_of_eq (continuous_id.smul continuous_const).continuousAt hPs
  have heI : s ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    rcases he with rfl | rfl
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
  rw [← hPs]
  exact closure_mono (by
    rintro y ⟨t, ht, rfl⟩
    exact ⟨P t, hPA ht, rfl⟩)
    (hcont.continuousWithinAt.mem_closure_image heI)

private theorem trace_zero {B : Set S} (q : SphereQuadraticDifferential (univ : Set S))
    (hq : EqOn (fun p : S => q.coefficient ⟨p, mem_univ p⟩) 0 B)
    (c : SphereCoordinate) (z : ℂ) (hz : (sphereCoordinate c).symm z ∈ closure B)
    (l : ℂ)
    (hl : Tendsto (sphereDifferentialIn c q) (𝓝[sphereDifferentialDomain c B] z) (𝓝 l)) :
    l = 0 := by
  let p := (sphereCoordinate c).symm z
  have hp : p ∈ (sphereCoordinate c).source :=
    (sphereCoordinate c).map_target (sphere_coordinate_target c z)
  have hpz : sphereCoordinate c p = z :=
    (sphereCoordinate c).right_inv (sphere_coordinate_target c z)
  have ht : Tendsto (sphereCoordinate c) (𝓝[B] p) (𝓝 z) :=
    hpz ▸ (chart_continuous (M := .sphere) c hp).continuousWithinAt
  have hmap : Tendsto (sphereCoordinate c) (𝓝[B] p) (𝓝[sphereDifferentialDomain c B] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((chart_open (M := .sphere) c).mem_nhds hp)] with x hx hxc
    change (sphereCoordinate c).symm (sphereCoordinate c x) ∈ B
    rwa [(sphereCoordinate c).left_inv hxc]
  have hne : NeBot (𝓝[sphereDifferentialDomain c B] z) :=
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hz
    hmap.neBot
  have ht0 : Tendsto (sphereDifferentialIn c q) (𝓝[sphereDifferentialDomain c B] z) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ((chart_coefficient_zero_iff q c w).mpr (hq hw)).symm
  exact tendsto_nhds_unique hl ht0

theorem annulusQuadratic_noJump : annulusQuadratic_noJump_type := by
  intro d m f U r R s φ ψ rotation hd h hs q ff
  dsimp only
  intro hq hfin hinv
  let Γ := annulusCurveUnion m f φ s
  have hg := curve_union_closed_null h hs
  have haq := coefficient_aemeasurable q hq hg.1.isOpen_compl
    (by simpa only [compl_compl] using hg.2)
  have hm := invariantQuadraticMeasure f q ff haq hfin hinv
  have hzero := quadratic_zero_on_julia_component hd h hg.1.isOpen_compl q hq hfin hm
  refine ⟨fun p _ hp => hzero p hp, fun j => ?_⟩
  let F := annulusCycleChart (m := m) f φ j
  let L := annulusCircleLeft F r s
  let H := annulusCircleRight F s R
  have hL : EqOn (fun p : S => q.coefficient ⟨p, mem_univ p⟩) 0 L := by
    rintro p ⟨z, hz, rfl⟩
    obtain ⟨hp, hpJ⟩ := radial_component_hits_julia h hs j le_rfl hs.2.1.le
      (Or.inl rfl : r = r ∨ r = s) (fun hr => lt_irrefl _ hr.1) (Or.inr le_rfl) hz
    exact hzero (F z) hpJ (mem_connectedComponentIn hp)
  have hH : EqOn (fun p : S => q.coefficient ⟨p, mem_univ p⟩) 0 H := by
    rintro p ⟨z, hz, rfl⟩
    obtain ⟨hp, hpJ⟩ := radial_component_hits_julia h hs j hs.1.le le_rfl
      (Or.inr rfl : R = s ∨ R = R) (fun hr => lt_irrefl _ hr.2) (Or.inl le_rfl) hz
    exact hzero (F z) hpJ (mem_connectedComponentIn hp)
  refine ⟨hL, hH, fun c z hz l k hl hk => ?_⟩
  have hF := (annulusCycle_conformal h).2 j |>.2.1
  have hzL : (sphereCoordinate c).symm z ∈ closure L :=
    radial_mem_closure_side hF le_rfl hs.2.1.le h.2.1 hs.1 ⟨hs.1, hs.2.1⟩ (Or.inr rfl) hz
  have hzH : (sphereCoordinate c).symm z ∈ closure H :=
    radial_mem_closure_side hF hs.1.le le_rfl h.2.1 hs.2.1 ⟨hs.1, hs.2.1⟩ (Or.inl rfl) hz
  exact (trace_zero q hL c z hzL l hl).trans (trace_zero q hH c z hzH k hk).symm

end YeChenII
